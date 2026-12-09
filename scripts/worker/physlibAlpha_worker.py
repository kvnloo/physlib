#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
r"""
# physlibAlpha-worker

This script allows the automation of tasks in PhyslibAlpha, making it easy for people
to donate tokens in a useful and responsible way. This script can be used independently,
or as the backend of a more sophisticated engine.

## The tasks

-- Each task is a skill in Physlib, `.agents/skills/<task>/SKILL.md`: the text after its
   frontmatter is the prompt given to the agent. Only the skills listed in
   `scripts/worker/physlibAlpha_worker.toml` are tasks of the worker. That file also gives each
   task's PR title, and which task is the default, for example:

       default = "physlibalpha-next-step"

       [tasks.physlibalpha-next-step]
       title = "feat(PhyslibAlpha): add a definition expanding PhyslibAlpha"

       [tasks.physlibalpha-align-with-handbook]
       title = "refactor(PhyslibAlpha): tidy a PhyslibAlpha file"

       [tasks.physlibalpha-add]
       title = "feat(PhyslibAlpha): add a given result to PhyslibAlpha"
       input = true

   A task with `input = true` must be given an input, `<task> "<input>"`, which is put before
   the skill's text in the prompt, as the input `X`; other tasks take none. The tasks are read
   from upstream master (step 7), or, with `--tasks-from <path>`, from the Physlib checkout at
   <path>, to test changes to them.
-- custom "<input>": This runs the a custom task on PhyslibAlpha.

## How it works

The file is in numbered sections, which the worker runs one after the other (sections 4 and 6
only define the agents and tasks that the later steps use). Everything that can be checked
before the run (the agent, the task and its input) is checked before step 8, the first step
that changes anything in the clone:

1. Determine the save location.
2. Determine if a fork exists and if not create one.
3. Determine if a clone already exists, and if not make one.
4. Infrastructure for Agents.
5. Finding the model to run the code on.
6. Infrastructure for Tasks.
7. Reading the task.
8. Create a new branch based on upstream/master.
9. Running the task.
10. Safety checks.
11. Creating the PR.
12. Handbook alignment report.
13. Clean up.

## Locally testing

From the root of a Physlib checkout, run the file directly with Python (3.11 or later; the script
uses only Python's standard library):

    python3 scripts/worker/physlibAlpha_worker.py physlibalpha-align-with-handbook

To test changes to the tasks or the config before they reach master, read them from your
checkout instead:

    python3 scripts/worker/physlibAlpha_worker.py physlibalpha-align-with-handbook --tasks-from .

Before anything leaves your machine (step 11), the worker shows the task, the commits, the
`git status`, the `git diff --stat` and a vouch sheet of the change (its new and changed
declarations, the references it adds, its size and the agent's hand-back), and asks: `y` pushes the branch to your
fork, opens the PR on `leanprover-community/physlib` and posts the handbook alignment report;
`d` shows the whole diff; `n` (the default) stops, keeping the branch in the clone until the next
run. Physlib's AI-POLICY.md §1.7 makes you responsible for every line of the PR, so read the
diff. `--yes` skips the question; without it and without a terminal, nothing is pushed.
`--draft` opens the PR as a draft.

"""

from __future__ import annotations

import argparse
import json
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from collections.abc import Callable
from dataclasses import dataclass, replace
from datetime import datetime, timezone
from pathlib import Path

UPSTREAM = "leanprover-community/physlib"
BASE_BRANCH = "master"
LIBRARY = "PhyslibAlpha"
NAME = "physlibAlpha-worker"
CONFIG = "scripts/worker/physlibAlpha_worker.toml"
WINDOWS = os.name == "nt"


###################
# 0. Running commands, and reporting progress
###################
# Each step below is a section of this file. It opens with the step's specification, as
# comments, followed by the code that carries it out.


class WorkerError(Exception):
    """A failure the worker reports and stops on."""


# Whether to color the output: only on a terminal, and not when NO_COLOR is set.
_COLOR = sys.stdout.isatty() and not os.environ.get("NO_COLOR")


def _paint(code: str, text: str) -> str:
    """`text` in the terminal style `code` (e.g. "2" for dim), when coloring is on."""
    return f"\033[{code}m{text}\033[0m" if _COLOR else text


def step(title: str) -> None:
    """Print the heading of a step of the run, e.g. `==> 1. Determine the save location`."""
    print("\n" + _paint("1;36", f"==> {title}"), flush=True)


def info(text: str) -> None:
    """Print `text` under the current step, each line indented."""
    for line in text.splitlines() or [""]:
        print(f"    {line}", flush=True)

def run(
    cmd: list[str],
    cwd: Path | None = None,
    capture: bool = False,
    check: bool = True,
    stdin_text: str | None = None,
    quiet: bool = False,
) -> subprocess.CompletedProcess[str]:
    """Run `cmd`, echoing it; raise WorkerError when it fails and `check` is set."""
    if not quiet:
        print(_paint("2", "    $ " + " ".join(cmd)), flush=True)
    try:
        result = subprocess.run(cmd, cwd=cwd, text=True, input=stdin_text, capture_output=capture)
    except FileNotFoundError:
        raise WorkerError(f"`{cmd[0]}` is not installed") from None
    if check and result.returncode != 0:
        detail = (result.stderr or result.stdout or "").strip() if capture else ""
        raise WorkerError(f"`{' '.join(cmd)}` failed (exit {result.returncode})" + (f":\n{detail}" if detail else ""))
    return result


def output(cmd: list[str], cwd: Path | None = None) -> str:
    """Run `cmd` and return its standard output."""
    return run(cmd, cwd=cwd, capture=True).stdout.strip()


def fenced(text: str) -> str:
    """`text` in a Markdown code block, fenced with more backticks than any run of them inside it."""
    fence = "```"
    while fence in text:
        fence += "`"
    return f"{fence}\n{text}\n{fence}"

###################
# 1. Determine the save location
###################
# First we need the location where we will save the clone of Physlib,
# and where the task will end up running. In the below we call this
# <save-location>.
def save_location() -> Path:
    # - If the environment variable `PHYSLIBALPHA_WORKER_HOME` is set, we use that.
    if home := os.environ.get("PHYSLIBALPHA_WORKER_HOME"):
        return Path(home).expanduser()
    # - If working on windows, `%LOCALAPPDATA%\physlibAlpha-worker`
    if WINDOWS:
        local = os.environ.get("LOCALAPPDATA") or str(Path.home() / "AppData" / "Local")
        return Path(local) / NAME
    # - If working on mac or Linux, `$XDG_STATE_HOME/physlibAlpha-worker`, defaulting to
    #   `~/.local/state/physlibAlpha-worker`
    state = os.environ.get("XDG_STATE_HOME") or str(Path.home() / ".local" / "state")
    return Path(state) / NAME

###################
# 2. Determine if a fork exists and if not create one
###################
# Determine the user's GitHub login, and if there exists a fork of Physlib for that login.
# If there is not create such a fork.
# This outputs `<login>/<name>`.
def ensure_fork() -> str:
    """The user's fork of Physlib, `<login>/<name>`, made if there is none."""
    login = output(["gh", "api", "user", "--jq", ".login"])
    # Look for the fork among the user's forks by its parent, so a renamed fork is found too.
    repos = output(["gh", "repo", "list", login, "--fork", "--limit", "1000", "--json", "nameWithOwner,parent"])
    for repo in json.loads(repos):
        parent = repo.get("parent") or {}
        if f"{parent.get('owner', {}).get('login')}/{parent.get('name')}" == UPSTREAM:
            info(f"fork: {repo['nameWithOwner']}")
            return repo["nameWithOwner"]
    # There is none: ask GitHub for one, then wait until GitHub has built it.
    info(f"no fork of {UPSTREAM} found; creating one")
    fork = output(
        ["gh", "api", "-X", "POST", f"repos/{UPSTREAM}/forks", "-F", "default_branch_only=true", "--jq", ".full_name"]
    )
    info(f"waiting for GitHub to build {fork}")
    for _ in range(60):
        if run(["gh", "api", f"repos/{fork}", "--jq", ".full_name"], capture=True, check=False, quiet=True).returncode == 0:
            info(f"fork: {fork}")
            return fork
        time.sleep(5)
    raise WorkerError(f"GitHub did not finish building the fork {fork} within 5 minutes; try again later")

###################
# 3. Determine if a clone already exists, and if not make one
###################
# Determines if a clone of the fork exists at `<save-location>/physlib`.
# If it does not it creates one.
def ensure_clone(save: Path, fork: str) -> Path:
    """The clone of the fork in <save-location>, made if there is none."""
    clone = save / "physlib"
    if clone.exists():
        result = run(["git", "-C", str(clone), "remote", "get-url", "origin"], capture=True, check=False)
        if result.returncode != 0 or result.stdout.strip() not in (
            f"https://github.com/{fork}.git", f"git@github.com:{fork}.git"
        ):
            raise WorkerError(f"{clone} exists but is not a clone of {fork}; it has been left alone")
    else:
        save.mkdir(parents=True, exist_ok=True)
        run(["gh", "repo", "clone", fork, str(clone)])
    # Bring upstream/master up to date. This only updates the remote branch: the clone's own
    # branches and files are left alone until step 8.
    run(["git", "-C", str(clone), "fetch", "upstream", BASE_BRANCH])
    return clone


def read_from(clone: Path, tasks_from: Path | None, path: str) -> str | None:
    """`path` from upstream master, or from the checkout `tasks_from`; None if it does not exist.

    Reading upstream/master with `git show` sees neither the clone's working tree nor its branch,
    so nothing an agent changed in the clone is read back as a task or a skill."""
    if tasks_from is not None:
        local = tasks_from / path
        return local.read_text() if local.is_file() else None
    result = run(["git", "-C", str(clone), "show", f"upstream/{BASE_BRANCH}:{path}"], capture=True, check=False)
    return result.stdout if result.returncode == 0 else None


###################
# 4. Infrastructure for Agents
###################
# We define the general data class for agents, which are agent agnostic.

@dataclass
class AgentRun:
    """How the agent's run ended: whether it succeeded, its final message, and its cost."""

    ok: bool
    message: str  # the agent's final message
    cost_usd: float | None


@dataclass
class Agent:
    """The agent that runs the task: everything later steps need to know about it."""

    name: str  # `claude` or `codex`
    model: str
    effort: str
    command: list[str]  # <agent-command>, with the task's permissions
    review_command: Callable[[Path], list[str]]  # <agent-command> for a review, writing only in a folder
                                                 # and run in it, with no shell, git, gh or network
    co_author: str  # <co-author>

    def narrate(self, event: dict) -> None:
        """Show one event of the agent's output as a line of progress."""
        if self.name == "claude" and event.get("type") == "assistant":
            for block in event.get("message", {}).get("content", []):
                if block.get("type") == "text" and block.get("text", "").strip():
                    info(block["text"].strip())
                elif block.get("type") == "tool_use":
                    arg = block.get("input", {})
                    detail = str(arg.get("command") or arg.get("file_path") or arg.get("pattern") or "")
                    info(_paint("2", f"-> {block.get('name')} {detail.splitlines()[0][:100] if detail else ''}"))
        elif self.name == "codex" and event.get("type") == "item.completed":
            item = event.get("item", {})
            if item.get("type") == "agent_message":
                info(item.get("text", "").strip())
            elif item.get("type") == "command_execution":
                info(_paint("2", f"-> {str(item.get('command', ''))[:100]}"))

    def outcome(self, events: list[dict]) -> tuple[bool, str, float | None]:
        """Whether the last event reports success, the final message, and the cost if reported."""
        last = events[-1] if events else {}
        if self.name == "claude":
            ok = last.get("type") == "result" and last.get("is_error") is False
            return ok, (last.get("result") or "").strip(), last.get("total_cost_usd")
        messages = [
            e["item"].get("text", "") for e in events
            if e.get("type") == "item.completed" and e.get("item", {}).get("type") == "agent_message"
        ]
        return last.get("type") == "turn.completed", (messages[-1] if messages else "").strip(), None

    def run(self, cwd: Path, prompt: str, log: Path) -> AgentRun:
        """Run the agent in the folder `cwd`, prompt on standard input, showing progress and
        saving every line it prints to `log`."""
        print(_paint("2", "    $ " + " ".join(self.command) + " < prompt"), flush=True)
        info(f"log: {log}")
        log.parent.mkdir(parents=True, exist_ok=True)
        events: list[dict] = []
        with log.open("w") as saved, subprocess.Popen(
            self.command, cwd=cwd, text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE
        ) as proc:
            assert proc.stdin and proc.stdout
            proc.stdin.write(prompt)
            proc.stdin.close()
            for line in proc.stdout:
                saved.write(line)
                try:
                    event = json.loads(line)
                except json.JSONDecodeError:
                    continue
                events.append(event)
                self.narrate(event)
        ok, message, cost = self.outcome(events)
        return AgentRun(proc.returncode == 0 and ok, message, cost)



###################
# 5. Finding the model to run the code on
###################
# Input data and models
AGENTS = ("claude", "codex")
DEFAULT_MODELS = {"claude": "claude-opus-5-5", "codex": "gpt-6.1-sol"}
EFFORTS = ("low", "medium", "high", "xhigh", "max")
DEFAULT_EFFORT = "high"
# Claude

CLAUDE_PERMISSIONS = [
    "--permission-mode", "acceptEdits",
    "--allowedTools", "Read", "Edit", "Write", "Glob", "Grep",
    "Bash(lake build:*)",
    "Bash(lake env lean:*)",
    # The checks AGENTS.md lists under "Before you finish".
    "Bash(lake exe cache get:*)",
    "Bash(lake exe lint_all:*)",
    "Bash(lake exe theorem_lint:*)",
    "Bash(lake exe pseudo_lint:*)",
    "Bash(lake exe forMathlib_lint:*)",
    "Bash(./scripts/lint/required/lint-style.sh:*)",
    "Bash(lake exe module_doc_lint:*)",
    "Bash(lake exe auxillary_script_test:*)",
    "Bash(lake exe runPhyslibAlphaLinters:*)",
    "Bash(lake exe noAlphaImports:*)",
    "Bash(lake exe alphaFileImports:*)",
    "Bash(./scripts/lint/required/alpha/alphaPythonLinters.sh:*)",
    # CI also lints the API maps, which cite PhyslibAlpha declarations.
    "Bash(lake exe api_map_lint:*)",
    # Read-only git, and committing.
    "Bash(git diff:*)",
    "Bash(git status:*)",
    "Bash(git log:*)",
    "Bash(git show:*)",
    "Bash(git add:*)",
    "Bash(git commit:*)",
]


def claude_review_permissions(work: Path) -> list[str]:
    """For running the skill handbook-alignment (step 12): reading, subagents, and writing only
    in `work`. The worker does the skill's git and gh steps itself, so the reviewer has no shell,
    no web and no MCP servers: `--tools` leaves out every other built-in tool, and `dontAsk`
    denies whatever the rules do not allow, overriding a `defaultMode` in the user's settings.
    The user's own allow rules still apply, which is why step 12 also checks that the clone did
    not change."""
    # A rule's absolute path starts `//`, and is in POSIX form: on Windows, `C:\x` is `/c/x`. An
    # `Edit` rule covers every tool that writes files.
    path = work.as_posix()
    if re.match(r"[A-Za-z]:/", path):
        path = f"/{path[0].lower()}{path[2:]}"
    return [
        "--tools", "Read,Glob,Grep,Agent,Edit,Write",
        "--permission-mode", "dontAsk",
        "--strict-mcp-config",
        "--allowedTools", "Read", "Glob", "Grep", "Agent", f"Edit(/{path}/**)",
    ]

def claude_agent(model: str | None, effort: str) -> Agent:
    """Claude Code as the agent, once it is checked to be installed and logged in."""
    run(["claude", "--version"], capture=True)
    result = run(["claude", "auth", "status"], capture=True, check=False)
    try:
        status = json.loads(result.stdout)
    except json.JSONDecodeError:
        status = {}
    if not status.get("loggedIn"):
        raise WorkerError("Claude Code is not logged in; run `claude auth login`")
    pays = "a subscription" if status.get("authMethod") == "claude.ai" else "an API key"
    info(f"tokens will be spent by {status.get('email') or 'this account'}, through {pays}")

    model = model or DEFAULT_MODELS["claude"]
    base = ["claude", "-p", "--model", model, "--effort", effort, "--output-format", "stream-json", "--verbose"]
    # <co-author>: `claude-opus-5-5` gives
    # `Co-authored-by: Claude Opus 5.5 <no-reply+claude-opus-5-5@anthropic.com>`.
    match = re.fullmatch(r"claude-([a-z]+)-(\d+)(?:-(\d+))?", model)
    if match:
        version = match[2] + (f".{match[3]}" if match[3] else "")
        co_author = f"Co-authored-by: Claude {match[1].title()} {version} <no-reply+{model}@anthropic.com>"
    else:
        co_author = f"Co-authored-by: {model}"
    return Agent(
        "claude", model, effort, [*base, *CLAUDE_PERMISSIONS],
        lambda work: [*base, *claude_review_permissions(work)], co_author,
    )

# Codex

CODEX_PERMISSIONS = ["--sandbox", "workspace-write"]


def codex_review_permissions(work: Path) -> list[str]:
    """For running the skill handbook-alignment (step 12): run in `work` and write only there,
    without the network (overriding the user's config). `work` is not in a git repository."""
    return [
        "--sandbox", "workspace-write", "--cd", str(work), "--skip-git-repo-check",
        "-c", "sandbox_workspace_write.network_access=false",
    ]


def codex_agent(model: str | None, effort: str) -> Agent:
    """Codex as the agent, once it is checked to be installed and logged in."""
    run(["codex", "--version"], capture=True)
    info(output(["codex", "login", "status"]))

    model = model or DEFAULT_MODELS["codex"]
    base = ["codex", "exec", "--json", "--model", model, "-c", f'model_reasoning_effort="{effort}"']
    # <co-author>: the email address for models other than Claude is still to be decided.
    return Agent(
        "codex", model, effort, [*base, *CODEX_PERMISSIONS, "-"],
        lambda work: [*base, *codex_review_permissions(work), "-"],
        f"Co-authored-by: {model}",
    )

# Choosing the model
def choose_agent(requested: str | None, model: str | None, effort: str) -> Agent:
    """The first agent, of the one requested or of claude then codex, whose checks pass."""
    makers = {"claude": claude_agent, "codex": codex_agent}
    failures = []
    for name in [requested] if requested else list(AGENTS):
        try:
            agent = makers[name](model, effort)
        except WorkerError as error:
            failures.append(f"{name}: {error}")
            continue
        info(f"agent: {agent.name}, model: {agent.model}, effort: {agent.effort}")
        return agent
    raise WorkerError("no agent passed its checks:\n" + "\n".join(failures))



###################
# 6. Infrastructure for Tasks
###################
# We give the underlying infrastructure for tasks

@dataclass
class Task:
    """The task to run: its name, <prompt>, and the PR's <title>. The agent is given <prompt>
    followed by `context`, the open PRs it should not duplicate (see `open_prs_context`)."""
    name: str
    prompt: str  # <prompt>
    title: str  # <title>
    context: str = ""


###################
# 7. Reading the task
###################
# Returns `Task` using physlibAlpha_worker.toml within the clone, in the
# upstream/master branch, unless otherwise specified.

# Added to the end of every prompt: what step 10 will refuse, so the agent does not find out only
# when its work is thrown away.
WORKER_RULES = f"""\
Rules of the worker that runs you (its checks refuse a change that breaks them):
- Change only files in `{LIBRARY}/` and `{LIBRARY}.lean`; delete or rename nothing.
- Write `lemma`, not `theorem`: a new `theorem` must be listed in \
`scripts/lint/exemptions/Theorems.txt`, which you may not change, so `theorem_lint` fails.
- No `sorry`, `admit`, `axiom` or `native_decide`, and no use of a result marked `@[pseudo]`: \
every declaration in a changed file may depend only on `propext`, `Classical.choice` and \
`Quot.sound`. No `unsafe`, `partial`, `implemented_by`, `extern`, `nolint` or \
`set_option linter.<name> false` either.
- Stay on the current branch. Anything you leave uncommitted is committed for you.
- Do not weaken a statement to prove it: no extra hypotheses that make it easy, and no `True` \
or other stand-in for what it should say. If you cannot formalize it faithfully, or it appears \
false, leave it out and say so: that is a good result.
- Every new `Prop`-valued `def` or `structure` needs a non-trivial `example` of it, or a lemma \
that uses it, so that it is not vacuous.
- End with at most 10 lines for the person who will vouch for the change: what each new or \
changed declaration states, the references you added (with page numbers, or `[TODO]` where you \
could not check one; AI-POLICY.md §2.1), what you did not check, and what you assumed."""


# The open PRs on upstream that change PhyslibAlpha, so the agent does not redo work a person has
# already done. They are listed at the end of the prompt, and step 11 shows any file the change
# shares with one of them before it asks (with --yes it refuses, unless --allow-overlap).
# `PhyslibAlpha.lean`, the list of imports that every new file is added to, is left out: two PRs
# both adding a line to it is not duplicated work. Only files are compared; the titles are for the
# agent to read. If gh cannot list the PRs, the worker says so and carries on without the check.
PR_LIMIT = 500
FILES_LISTED = 8  # a PR that changes more files is listed by folder, to keep the prompt short


@dataclass
class OpenPR:
    """An open PR on upstream: its number, title, author, and the PhyslibAlpha files it changes."""
    number: int
    title: str
    author: str
    draft: bool
    files: list[str]


def open_prs() -> list[OpenPR] | None:
    """The open PRs on upstream that change a file in PhyslibAlpha/, or None if gh cannot list them."""
    cmd = ["gh", "pr", "list", "--repo", UPSTREAM, "--state", "open", "--limit", str(PR_LIMIT),
           "--json", "number,title,author,isDraft,changedFiles,files"]
    try:
        result = run(cmd, capture=True, check=False)
        listed = json.loads(result.stdout) if result.returncode == 0 else None
    except (WorkerError, json.JSONDecodeError):
        listed = None
    if not isinstance(listed, list):
        info(f"could not list the open PRs on {UPSTREAM}; the change is not checked against them")
        return None
    if len(listed) >= PR_LIMIT:
        info(f"there are {PR_LIMIT} or more open PRs; only the {PR_LIMIT} newest are checked")
    prs = []
    for pr in listed:
        paths = [f["path"] for f in pr.get("files") or []]
        # gh lists at most 100 files of a PR.
        if pr.get("changedFiles", 0) > len(paths):
            info(f"#{pr['number']} changes {pr['changedFiles']} files, and gh lists only {len(paths)}; "
                 "the change is not checked against the others")
        files = [path for path in paths if path.startswith(f"{LIBRARY}/")]
        if files:
            prs.append(OpenPR(pr["number"], pr["title"], (pr.get("author") or {}).get("login", "?"),
                              bool(pr.get("isDraft")), files))
    info(f"{len(prs)} open PRs on {UPSTREAM} change {LIBRARY}")
    return prs


def open_prs_context(prs: list[OpenPR] | None) -> str:
    """The section of the prompt that lists `prs`; empty if there are none."""
    if not prs:
        return ""
    lines = [
        f"Open PRs on {UPSTREAM} that change {LIBRARY}. Do not duplicate their work, and change none "
        f"of their files (other than `{LIBRARY}.lean`): the worker shows the user any file you share "
        "with one of them, and will not push such a change unattended."
    ]
    for pr in prs:
        draft = ", draft" if pr.draft else ""
        lines.append(f"- #{pr.number} {pr.title} (by {pr.author}{draft}): {', '.join(listed_files(pr.files))}")
    return "\n".join(lines)


def listed_files(files: list[str]) -> list[str]:
    """`files`, or, if there are more than FILES_LISTED, their folders with how many files each."""
    if len(files) <= FILES_LISTED:
        return files
    folders: dict[str, int] = {}
    for path in files:
        folder = path.rsplit("/", 1)[0]
        folders[folder] = folders.get(folder, 0) + 1
    return [f"{folder}/ ({count} files)" if count > 1 else f"{folder}/ (1 file)" for folder, count in folders.items()]


def overlapping(clone: Path, checked: str, prs: list[OpenPR]) -> list[tuple[OpenPR, list[str]]]:
    """Each PR in `prs` that changes a file the checked commit changes, with those files
    (`PhyslibAlpha.lean` aside)."""
    diff = output(["git", "diff", "--name-only", "--no-renames", f"upstream/{BASE_BRANCH}", checked], cwd=clone)
    changed = set(diff.splitlines()) - {f"{LIBRARY}.lean"}
    found = []
    for pr in prs:
        if shared := sorted(changed.intersection(pr.files)):
            found.append((pr, shared))
    return found


def determine_task(clone: Path, tasks_from: Path | None, requested: str | None, user_input: str | None) -> Task:
    """The task the user names, or the config's default; `custom`, or one listed with a skill."""
    def read(path: str) -> str | None:
        return read_from(clone, tasks_from, path)
    # A custom task: the prompt is the input, the title `PhyslibAlpha: ` and its first line, cut to 72.
    if requested == "custom":
        if not user_input:
            raise WorkerError('the custom task needs its input: custom "<input>"')
        first_line = (user_input.strip().splitlines() or [""])[0]
        return Task("custom", f"{user_input}\n\n{WORKER_RULES}", f"{LIBRARY}: {first_line[:72]}")
    # A listed task: the config gives the default task and the PR title of each task.
    config_text = read(CONFIG)
    if config_text is None:
        raise WorkerError(f"there is no {CONFIG} in {tasks_from or 'upstream master'}")
    try:
        config = tomllib.loads(config_text)
    except tomllib.TOMLDecodeError as error:
        raise WorkerError(f"{CONFIG} is not valid TOML: {error}") from None
    name = requested or str(config.get("default", ""))
    listed = config.get("tasks", {})
    titles = {n: task["title"] for n, task in listed.items() if "title" in task}
    skills = {n: read(f".agents/skills/{n}/SKILL.md") for n in titles}
    skill = skills.get(name)
    if skill is None:
        available = ["custom", *sorted(n for n, s in skills.items() if s is not None)]
        raise WorkerError(f"there is no task {name!r}; the tasks are: {', '.join(available)}")
    # A task takes an input exactly when the config says `input = true` for it.
    takes_input = listed[name].get("input") is True
    if takes_input and not user_input:
        raise WorkerError(f'the task {name} needs its input: {name} "<input>"')
    if user_input and not takes_input:
        raise WorkerError(f"the task {name} takes no input")
    # The prompt is the input, if any, then the skill after its frontmatter, which sits between
    # the first two `---`.
    if skill.startswith("---"):
        skill = skill.split("---", 2)[-1]
    prompt = skill.strip()
    if user_input:
        prompt = f"The input `X`:\n\n{fenced(user_input)}\n\n{prompt}"
    return Task(name, f"{prompt}\n\n{WORKER_RULES}", titles[name])


###################
# 8. Create a new branch based on upstream/master
###################
# This creates a branch based on upstream/master called `physlibAlpha-worker/<time>`.
# It also deletes other local branches of that name, to prevent unused works building up.
# It is the first step that changes the clone, so it runs only once the agent and the task
# (steps 5 and 7) have been checked: a mistyped task name or a missing input stops the worker
# before anything in the clone is reset or deleted.
def create_branch(save: Path, started: str) -> str:
    """Reset the clone to upstream master, delete earlier runs' branches, and create <branch>."""
    clone = save / "physlib"
    run(["git", "-C", str(clone), "reset", "--hard"])
    run(["git", "-C", str(clone), "clean", "-fd"])
    run(["git", "-C", str(clone), "switch", "--detach", f"upstream/{BASE_BRANCH}"])
    old = output(["git", "-C", str(clone), "branch", "--list", f"{NAME}/*", "--format", "%(refname:short)"])
    for old_branch in old.splitlines():
        run(["git", "-C", str(clone), "branch", "-D", old_branch])
    branch = f"{NAME}/{started}"
    run(["git", "-C", str(clone), "switch", "--create", branch, f"upstream/{BASE_BRANCH}"])
    return branch


###################
# 9. Running the task
###################
# Running the task

def run_task(save: Path, task: Task, agent: Agent, started: str) -> tuple[AgentRun, Path, bool]:
    """Run the agent on the task; the bool says whether anything changed."""
    clone = save / "physlib"
    run(["lake", "exe", "get_cache"], cwd=clone)
    log = save / "logs" / f"{started}-{task.name}.jsonl"
    prompt = f"{task.prompt}\n\n{task.context}" if task.context else task.prompt
    result = agent.run(clone, prompt, log)
    if not result.ok:
        raise WorkerError(f"the agent did not finish successfully; see {log}. The clone {clone} is left as it is")
    changed = bool(
        output(["git", "rev-list", f"upstream/{BASE_BRANCH}..HEAD"], cwd=clone)
        or output(["git", "status", "--porcelain"], cwd=clone)
    )
    if not changed:
        info("nothing changed; the agent's final message was:")
        info(result.message)
    return result, log, changed


###################
# 10. Safety checks
###################
# This does safety checks on a PR to make sure it is valid.

# The Lean program that finds the axioms of every declaration in the given modules. It is run with
# `lake env lean --run`, after the modules are built, as
#     lean --run AxiomCheck.lean <marker> <module> ...
# and prints one line, `<marker> <json>`, where the JSON object lists each declaration that depends
# on an axiom other than the three standard ones, `propext`, `Classical.choice` and `Quot.sound`.
# A `sorry` or `admit` shows up as the axiom `sorryAx`, `native_decide` as an axiom it adds for its
# compiled check (`<theorem>._native.native_decide.ax_1_1`), and a new `axiom` as
# itself, so all of them are caught. It checks what Lean elaborated, not the text, so a `sorry` in
# a comment or docstring is not counted, and a `sorry` produced by a macro or hidden in a helper
# lemma is. The program lives here rather than in the clone, so the agent cannot edit it, and it
# is parsed before the modules are loaded, so nothing they define can change how it runs.
# The declarations of the checked modules are walked directly: the axiom tables in their .olean
# files were made from the agent's code, so they are not used. Imported declarations (upstream
# Physlib, Mathlib, Lean) use `collectAxioms`. An argument that is not a plain module name makes it
# exit with an error, as does a module that is not built: the check never passes by checking less.
AXIOM_CHECK_LEAN = r"""
import Lean
open Lean

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => .anonymous

/-- The constants an elaborated declaration refers to, proofs included. -/
def usedExprs (env : Environment) : ConstantInfo → Array Expr
  | .defnInfo v => #[v.type, v.value]
  | .thmInfo v => #[v.type, v.value]
  | .opaqueInfo v => #[v.type, v.value]
  | .inductInfo v => #[v.type] ++ v.ctors.toArray.filterMap fun c => (env.find? c).map (·.type)
  | ci => #[ci.type]

/-- The axioms `n` depends on. `imported` caches the axioms of declarations outside `mods`. -/
def axiomsOf (env : Environment) (mods : NameSet) (n : Name)
    (imported : IO.Ref (Std.HashMap Name (Array Name))) : IO NameSet := do
  let ctx : Core.Context := { fileName := "<axiom-check>", fileMap := default }
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[n]
  let mut axs : NameSet := {}
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    unless mods.contains (moduleOf env c) do
      let as ← match (← imported.get)[c]? with
        | some as => pure as
        | none => do
          let (as, _) ← (collectAxioms c : CoreM _).toIO ctx { env }
          imported.modify (·.insert c as)
          pure as
      for a in as do axs := axs.insert a
      continue
    let some ci := env.find? c | throw <| IO.userError s!"unknown constant {c}"
    if let .axiomInfo _ := ci then axs := axs.insert c
    for e in usedExprs env ci do
      for d in e.getUsedConstants do
        unless seen.contains d do todo := todo.push d
  return axs

unsafe def main (args : List String) : IO UInt32 := do
  let marker :: modules := args | throw <| IO.userError "usage: AxiomCheck.lean <marker> <module> ..."
  let modules := modules.toArray
  -- Each argument must be a plain module name: `String.toName` accepts any string, so a name that
  -- does not print back as the argument (a space, an empty part, a keyword) is refused here
  -- rather than looked up.
  for m in modules do
    if m.toName.isAnonymous || toString m.toName != m then
      IO.eprintln s!"not a module name: {repr m}"
      return 1
  let modules := modules.map String.toName
  let standard : NameSet := [``propext, ``Classical.choice, ``Quot.sound].foldl (·.insert ·) {}
  initSearchPath (← findSysroot)
  -- `initialize` blocks of the modules are not run (no `enableInitializersExecution`).
  let env ← importModules (modules.map ({ module := · })) {} (level := .private)
  let mods : NameSet := modules.foldl (·.insert ·) {}
  let imported ← IO.mkRef {}
  let mut checked : Nat := 0
  let mut bad : Array Json := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | throw <| IO.userError s!"module {m} not found"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      checked := checked + 1
      let extra := (← axiomsOf env mods n imported).toArray.filter (!standard.contains ·)
      unless extra.isEmpty do
        bad := bad.push <| Json.mkObj [("name", toString n),
          ("axioms", toJson ((extra.qsort Name.lt).map toString))]
  IO.println s!"{marker} {Json.compress (Json.mkObj [("checked", toJson checked), ("bad", Json.arr bad)])}"
  return 0
"""


# A part of a module name the worker accepts: an ASCII letter or `_`, then ASCII letters, digits,
# `_`, `'`, `!` or `?`. Lean allows more (Greek letters, `«a b»`), but no file in Physlib needs it,
# and anything else is refused before it reaches `lake build` or the axiom check.
MODULE_PART = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*")


def check_module(module: str) -> str:
    """`module`, if it is a module name the worker accepts; otherwise raise WorkerError."""
    if not all(MODULE_PART.fullmatch(part) for part in module.split(".")):
        raise WorkerError(f"not a module name the worker accepts: {module!r}")
    return module


def module_name(path: str) -> str:
    """The Lean module of a file, e.g. `PhyslibAlpha.Foo.Bar` for `PhyslibAlpha/Foo/Bar.lean`;
    raise WorkerError for a path that is not one (e.g. `PhyslibAlpha/a-b.lean`, or
    `PhyslibAlpha/a.b.lean`, whose module would be the file `PhyslibAlpha/a/b.lean`)."""
    if not path.endswith(".lean"):
        raise WorkerError(f"not a Lean file: {path!r}")
    parts = path.removesuffix(".lean").split("/")
    if not all(MODULE_PART.fullmatch(part) for part in parts):
        raise WorkerError(f"the file {path!r} has no valid Lean module name")
    return ".".join(parts)


def axiom_check(clone: Path, modules: list[str]) -> list[tuple[str, list[str]]]:
    """The declarations in the built `modules` that depend on sorry or a non-standard axiom, each
    with those axioms. Compiler-generated helpers (e.g. `foo._proof_1`) are listed only when no
    declaration of the user's own does."""
    if not modules:
        return []
    for module in modules:
        check_module(module)
    marker = f"axiom-check-{secrets.token_hex(8)}"
    with tempfile.TemporaryDirectory() as folder:
        program = Path(folder) / "AxiomCheck.lean"
        program.write_text(AXIOM_CHECK_LEAN)
        result = run(["lake", "env", "lean", "--run", str(program), marker, *modules],
                     cwd=clone, capture=True, check=False)
    report = next((line.removeprefix(marker + " ") for line in result.stdout.splitlines()
                   if line.startswith(marker + " ")), None)
    if result.returncode != 0 or report is None:
        detail = (result.stderr or result.stdout or "").strip()[-2000:]
        raise WorkerError(f"the axiom check did not run (exit {result.returncode}):\n{detail}")
    bad = [(d["name"], d["axioms"]) for d in json.loads(report)["bad"]]
    own = [(name, axioms) for name, axioms in bad if not _internal(name)]
    return own or bad


def _internal(name: str) -> bool:
    """Whether a declaration name is one Lean made (a part starting with `_`, e.g. `_proof_1`);
    a `private` declaration, `_private.<module>.0.<name>`, is not one."""
    return any(part.startswith("_") for part in name.removeprefix("_private.").split("."))


def commit_leftovers(clone: Path, task: Task, agent: Agent) -> None:
    """Commit whatever the agent left uncommitted, new files included, as one commit.

    The checks below then see exactly what would be pushed: `lint-style.py` (run by
    `alphaPythonLinters.sh`) lists the files to check with `git ls-files`, so a new file that was
    never added would otherwise not be checked at all."""
    if output(["git", "status", "--porcelain", "--untracked-files=all"], cwd=clone):
        run(["git", "add", "--all"], cwd=clone)
        run(["git", "commit", "--file", "-"], cwd=clone, stdin_text=f"{task.title}\n\n{agent.co_author}\n")


# The linters CI runs on PhyslibAlpha. `theorem_lint` fails on a new `theorem`, since a theorem must
# be listed in `scripts/lint/exemptions/Theorems.txt`, outside PhyslibAlpha; `pseudo_lint` checks
# the `@[pseudo]` attribute against `Lean.ofReduceBool`. `api_map_lint` checks that every
# declaration an `API-map.md` cites is still in its file; the maps in Physlib cite PhyslibAlpha
# files, so renaming or removing a PhyslibAlpha declaration can break them.
LINTERS = [
    ["lake", "exe", "runPhyslibAlphaLinters"],
    ["lake", "exe", "theorem_lint", LIBRARY],
    ["lake", "exe", "pseudo_lint", LIBRARY],
    ["lake", "exe", "noAlphaImports"],
    ["lake", "exe", "alphaFileImports"],
    ["lake", "exe", "module_doc_lint"],
    ["lake", "exe", "api_map_lint"],
    ["./scripts/lint/required/alpha/alphaPythonLinters.sh"],
]


def bash() -> str:
    """The bash that runs CI's shell linters (`.sh` above), which are bash scripts.

    Running them through bash, rather than as programs, works on Windows, which cannot run a
    script by its `#!` line, and does not depend on the file's executable bit. On Windows this is
    the bash of Git for Windows, found next to `git`: `bash.exe` in `System32` or `WindowsApps` is
    the WSL launcher, which runs the script in Linux, without the clone's Windows tools.
    """
    if not WINDOWS:
        if found := shutil.which("bash"):
            return found
        raise WorkerError("`bash` is not installed; CI's linter scripts need it")
    if git := shutil.which("git"):
        # `<Git>/cmd/git.exe` (the one on PATH), or `<Git>/mingw64/bin/git.exe`.
        for root in Path(git).parents[:3]:
            for candidate in (root / "bin" / "bash.exe", root / "usr" / "bin" / "bash.exe"):
                if candidate.is_file():
                    return str(candidate)
    found = shutil.which("bash")
    if found and Path(found).parent.name.lower() not in ("system32", "windowsapps"):
        return found
    raise WorkerError(
        "no bash found for CI's linter scripts: install Git for Windows "
        "(https://git-scm.com/download/win), which comes with one, and run the worker again"
        + (f" (`{found}` is the WSL launcher, which cannot run them on the clone)" if found else "")
    )


HUNK = re.compile(r"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


def lean_diff(clone: Path, base: str, commit: str) -> list[tuple[str, str, int, str]]:
    """The lines of `.lean` files that differ between `base` and `commit`, as (path, `+` or `-`,
    line number in `commit` or in `base`, text)."""
    diff = run(["git", "diff", "-U0", "--no-renames", "--no-prefix", "--no-color", "--no-ext-diff",
                base, commit, "--", "*.lean"], cwd=clone, capture=True, quiet=True).stdout
    rows, path, number, left = [], "", {"+": 0, "-": 0}, 0
    for line in diff.splitlines():
        if left == 0:  # Between hunks: file headers and hunk headers.
            if line.startswith("+++ "):
                path = line[4:]
            elif hunk := HUNK.match(line):
                number = {"-": int(hunk[1]), "+": int(hunk[3])}
                left = int(hunk[2] or 1) + int(hunk[4] or 1)
        elif line[:1] in number:
            rows.append((path, line[0], number[line[0]], line[1:]))
            number[line[0]] += 1
            left -= 1
    return rows


def code_lines(text: str) -> list[str]:
    """The lines of Lean source `text`, with comments (`--`, nested `/- -/`, docstrings) and string
    literals blanked out, so a word in them is not mistaken for code."""
    out, depth, in_string, i = [], 0, False, 0
    while i < len(text):
        two, n, blank = text[i:i + 2], 1, True
        if in_string:
            n = 2 if text[i] == "\\" else 1
            in_string = text[i] != '"'
        elif depth or two == "/-":
            if two in ("/-", "-/"):
                n, depth = 2, depth + (1 if two == "/-" else -1)
        elif two == "--":
            end = text.find("\n", i)
            n = (len(text) if end < 0 else end) - i
        elif text.startswith("'\"'", i):  # The character literal '"' starts no string.
            n = 3
        else:
            blank = in_string = text[i] == '"'
        out.append("".join(c if c == "\n" or not blank else " " for c in text[i:i + n]))
        i += n
    return "".join(out).split("\n")


# Ways for a file to opt out of checking that the axiom check (`collectAxioms`) does not see, and
# that the linters do not ban: `lint-style.py` bans only `set_option pp|profiler|trace`, and
# `runPhyslibAlphaLinters` honours `@[nolint]`. `implemented_by` and `@[extern]` swap in code the
# kernel never checks, `unsafe` and `partial` leave the logic, and the rest silence the linters.
ESCAPE_HATCHES = re.compile(
    r"(@\[|\battribute\s*\[)[^\]]*\b(extern|nolint)\b|\bimplemented_by\b|\bunsafe\b"
    r"|\bpartial\s+(def|instance|abbrev|noncomputable)\b|\bset_option\s+linter\.\S+\s+false\b"
)


def code_of(clone: Path, commit: str, path: str, cache: dict) -> list[str]:
    """`code_lines` of `path` at `commit`, kept in `cache`."""
    if (commit, path) not in cache:
        text = run(["git", "show", f"{commit}:{path}"], cwd=clone, capture=True, quiet=True).stdout
        cache[commit, path] = code_lines(text)
    return cache[commit, path]


def escape_hatches(clone: Path, base: str, commit: str) -> list[str]:
    """The lines the change adds that use an escape hatch, as `path:line: text`."""
    found, cache = [], {}
    for path, sign, number, line in lean_diff(clone, base, commit):
        if sign == "+" and ESCAPE_HATCHES.search(code_of(clone, commit, path, cache)[number - 1]):
            found.append(f"{path}:{number}: {line.strip()[:110]}")
    return found


def safety_checks(clone: Path, branch: str, task: Task, agent: Agent) -> str:
    """Check the agent's change without relying on what it reports; raise WorkerError if it fails.
    Return the commit that was checked, which is the one step 11 may push.

    The change is everything that differs from upstream/master. It is committed first, so the
    checks, the commit pushed, and the PR are all the same.
    """
    upstream = f"upstream/{BASE_BRANCH}"
    commit_leftovers(clone, task, agent)
    problems = []
    # The agent stayed on <branch>, and only added commits to it.
    current = output(["git", "branch", "--show-current"], cwd=clone)
    if current != branch:
        problems.append(f"the agent left the branch {branch} (now on {current or 'a detached HEAD'})")
    if run(["git", "merge-base", "--is-ancestor", upstream, "HEAD"], cwd=clone, check=False).returncode != 0:
        problems.append(f"{upstream} is no longer an ancestor of the branch")
    # The changed files, as (status, path). Each line of the diff is git's status letter (`A`
    # added, `M` modified, `D` deleted; a rename is a `D` and an `A`), a tab and the path.
    checked = output(["git", "rev-parse", "HEAD"], cwd=clone)
    diff = output(["git", "diff", "--name-status", "--no-renames", upstream, checked], cwd=clone)
    changed = [line.split("\t", 1) for line in diff.splitlines()]
    lean_files = []
    for status, path in changed:
        # Only files in PhyslibAlpha/ and PhyslibAlpha.lean changed, and none was deleted.
        if status == "D":
            problems.append(f"deleted or renamed: {path}")
            continue
        if not (path.startswith(f"{LIBRARY}/") or path == f"{LIBRARY}.lean"):
            problems.append(f"changed a file outside {LIBRARY}: {path}")
        elif path.endswith(".lean"):
            lean_files.append(path)
    if problems:
        raise WorkerError("the change failed its checks:\n" + "\n".join(problems))
    # PhyslibAlpha builds, and so does every changed file, even one PhyslibAlpha.lean does not
    # import yet (`alphaFileImports` below catches that).
    modules = [module_name(path) for path in lean_files]
    # No added line opts out of the checks below in a way they cannot see.
    if hatches := escape_hatches(clone, upstream, checked):
        raise WorkerError("the change failed its checks (an escape hatch the axiom check and the "
                          "linters cannot see):\n" + "\n".join(hatches))
    run(["lake", "build", LIBRARY, *modules], cwd=clone)
    # No declaration in a changed file depends on sorry, or on an axiom other than the three
    # standard ones (this catches sorry, admit, a new axiom and native_decide).
    if bad := axiom_check(clone, modules):
        raise WorkerError(
            "the change failed its checks:\n"
            + "\n".join(f"{name} depends on {', '.join(axioms)}" for name, axioms in bad)
        )
    # The PhyslibAlpha linters that CI (`.github/workflows/build.yml`) runs pass
    # (`alphaFileImports` also checks that PhyslibAlpha.lean imports any new file).
    for linter in LINTERS:
        run([bash(), *linter] if linter[0].endswith(".sh") else linter, cwd=clone)
    # The checks changed nothing: the commit checked is the commit to push, with nothing beside it.
    after = output(["git", "rev-parse", "HEAD"], cwd=clone)
    dirty = output(["git", "status", "--porcelain", "--untracked-files=all"], cwd=clone)
    if after != checked or dirty:
        raise WorkerError(f"the clone changed during the checks; the clone {clone} is left as it is:\n{dirty}")
    return checked


###################
# 11. Creating the PR
###################
# Nothing leaves the machine until the user has seen the change and said yes: the push, the PR
# and the handbook alignment report (step 12) are all public. Physlib's AI-POLICY.md §1.7 makes
# the human who opens the PR responsible for every line of it, so the worker shows the change and
# asks first. `--yes` skips the question, for a user who reviews the PR after it is opened.
# Without `--yes` and without a terminal to ask on, the worker stops and pushes nothing.

POLICY_NOTE = (
    "Physlib's AI-POLICY.md §1.7: you are fully responsible for every line of this PR, however it "
    "was produced. Read the diff before you say yes."
)

DECLARATION = re.compile(
    r"\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*"
    r"(def|lemma|theorem|abbrev|structure|class|inductive|instance|axiom|opaque)\b\s*([^\s:({\[]*)"
)
REFERENCE = re.compile(r"\[ref:\s*([^\]]+)\]|arXiv|\bdoi:|\bDOI\b|https?://|\bISBN\b|\bp\.\s*\d")
BIBS = ("docs/references-physlibAlpha.bib", "docs/references.bib")


def vouch_sheet(clone: Path, checked: str, task: Task, message: str, draft: bool) -> list[str]:
    """What to check before vouching for the change (AI-POLICY.md §1.7). It is read from the text
    of the diff, so it is a summary only: `[d]` at the prompt shows the whole diff."""
    upstream = f"upstream/{BASE_BRANCH}"
    rows, cache = lean_diff(clone, upstream, checked), {}
    keys = {key for bib in BIBS for key in re.findall(r"@\w+\{([^,\s]+),", run(
        ["git", "show", f"{checked}:{bib}"], cwd=clone, capture=True, check=False, quiet=True).stdout)}
    heads: dict[str, dict[str, tuple[str, str]]] = {"+": {}, "-": {}}  # name: (header, line)
    lines, refs, run_start, previous = [], [], None, None
    size = len(rows)
    band = ("small, easy to review" if size < 50 else "medium" if size < 100
            else "large" if size <= 200 else "very large: consider splitting it")
    lines.append(f"{size} changed Lean lines: {band} (docs/ReviewGuidelines.md)")
    for path, sign, number, text in [*rows, ("", "+", 0, "")]:
        code = code_of(clone, checked if sign == "+" else upstream, path, cache)[number - 1] if path else ""
        declaration = DECLARATION.match(code) if code.strip() else None
        consecutive = sign == "+" and previous == (path, number - 1)
        if run_start and (declaration or not consecutive):  # The end of an added declaration.
            start_path, start, name = run_start
            if previous[1] - start + 1 > 50:
                lines.append(_paint("33", f"{start_path}:{start}: `{name}` is {previous[1] - start + 1} "
                                          "lines; AGENTS.md asks for proofs under 50"))
            run_start = None
        previous = (path, number) if sign == "+" else None
        if declaration:
            header = " ".join(code.split(":=")[0].split())  # A new proof is not a change.
            heads[sign].setdefault(declaration[2] or header, (header, text.strip()[:110]))
            if sign == "+":
                run_start = (path, number, f"{declaration[1]} {declaration[2]}".strip())
        if sign == "+" and (found := REFERENCE.search(text)):
            missing = [k for k in (found[1] or "").replace(" ", "").split(",") if k and k not in keys]
            refs.append(f"{path}:{number}: {text.strip()[:110]}"
                        + (f" (not in {' or '.join(BIBS)}: {', '.join(missing)})" if missing else ""))
    new = [f"+ {line}" for name, (_, line) in heads["+"].items() if name not in heads["-"]]
    changed = [(heads["-"][name][1], line) for name, (header, line) in heads["+"].items()
               if heads["-"].get(name, (header,))[0] != header]
    if new:
        lines += ["New declarations:", *new[:12]] + ([f"+{len(new) - 12} more"] if len(new) > 12 else [])
    if changed:
        lines.append("Changed declarations" + (": the change must not alter their meaning"
                                               if task.name == "physlibalpha-align-with-handbook" else ":"))
        lines += [_paint("33", f"{sign} {head}") for pair in changed for sign, head in zip("-+", pair)]
    if refs:
        lines += ["References added; verify each yourself (AI-POLICY.md §2.1):", *refs]
    if said := [line for line in message.splitlines() if line.strip()]:
        lines += ["The agent's hand-back (check it against the diff):", *said[:10]]
        lines += [f"(+{len(said) - 10} more lines)"] if len(said) > 10 else []
    if draft:
        lines.append("--draft: a draft PR is not reviewed until you mark it ready (docs/ReviewGuidelines.md).")
    return lines


def confirm_push(
    clone: Path, branch: str, checked: str, task: Task, agent: Agent, yes: bool,
    overlap: list[tuple[OpenPR, list[str]]] | None = None, allow_overlap: bool = False,
    message: str = "", draft: bool = False,
) -> bool:
    """Show the change, with its vouch sheet (from the agent's final `message`, and `draft`), and
    ask whether to push it, open the PR and post the report.
    Return True to go ahead; raise WorkerError if there is no terminal to ask on, or if the change
    `overlap`s an open PR under `yes` without `allow_overlap`."""
    upstream = f"upstream/{BASE_BRANCH}"
    info(f"task: {task.name}; agent: {agent.name}, model: {agent.model}, effort {agent.effort}")
    info(f"PR: {task.title}")
    info(f"branch: {branch}, at {checked}")
    info("commits:\n" + output(["git", "log", "--oneline", f"{upstream}..{checked}"], cwd=clone))
    info("git status:\n" + (output(["git", "status", "--short"], cwd=clone) or "(clean)"))
    info("git diff --stat:\n" + output(["git", "diff", "--stat", upstream, checked], cwd=clone))
    if overlap:
        print(_paint("33", "    The change touches files that open PRs on upstream also change; check it "
                           "does not duplicate them:"))
        for pr, files in overlap:
            print(_paint("33", f"      #{pr.number} {pr.title} (by {pr.author}): {', '.join(files)}"))
    info("Vouch sheet (a summary of the text of the diff; [d] shows the whole diff):")
    for line in vouch_sheet(clone, checked, task, message, draft):
        info(f"  {line}")
    info(POLICY_NOTE)
    if yes and overlap and not allow_overlap:
        raise WorkerError(
            f"nothing was pushed: the change touches files that open PRs change (above). The checked "
            f"branch {branch} is in {clone}; run again without --yes to see it and decide, or with "
            "--allow-overlap to push it anyway."
        )
    if yes:
        info("--yes: pushing without asking")
        return True
    if not sys.stdin.isatty():
        raise WorkerError(
            f"nothing was pushed: there is no terminal to ask on. The checked branch {branch} is in "
            f"{clone}; run again with --yes to push without asking."
        )
    while True:
        try:
            answer = input(
                f"    Push {branch} to your fork, open the PR on {UPSTREAM} and post the handbook "
                "alignment report? [y]es, [n]o, or [d]iff to see the whole change (default: no): "
            )
        except EOFError:
            return False
        answer = answer.strip().lower()
        if answer in ("y", "yes"):
            return True
        if answer in ("", "n", "no"):
            return False
        if answer in ("d", "diff"):
            run(["git", "--no-pager", "diff", upstream, checked], cwd=clone)


def open_pr(save: Path, fork: str, branch: str, checked: str, task: Task, agent: Agent, draft: bool = False) -> str:
    """Push <branch>, which must still be at the commit the safety checks passed, and open the
    PR (as a draft with `draft`); return <pr-url>."""
    clone = save / "physlib"
    login = fork.split("/")[0]  # the fork is <login>/<name>
    if output(["git", "rev-parse", "HEAD"], cwd=clone) != checked or output(
        ["git", "status", "--porcelain", "--untracked-files=all"], cwd=clone
    ):
        raise WorkerError(f"{branch} is no longer the commit the safety checks passed; nothing was pushed")
    run(["git", "push", "origin", f"{checked}:refs/heads/{branch}"], cwd=clone)
    body = (
        f"Made by {NAME}.\n\n"
        f"Model: {agent.model} ({agent.name}, effort {agent.effort})\n\n"
        f"Prompt:\n\n{fenced(task.prompt)}\n"
        + ("\nThe prompt also listed the open PRs that change PhyslibAlpha, so as not to duplicate them.\n"
           if task.context else "")
    )
    result = run(
        ["gh", "pr", "create", "--repo", UPSTREAM, "--base", BASE_BRANCH, "--head", f"{login}:{branch}",
         "--title", task.title, "--body-file", "-", *(["--draft"] if draft else [])],
        cwd=clone, capture=True, stdin_text=body,
    )
    return result.stdout.strip().splitlines()[-1]


###################
# 12. Handbook alignment report
###################
# Runs the skill `.agents/skills/handbook-alignment` on the PR, in its non-interactive mode, and
# posts the report it makes as a comment on the PR.
#
# The reviewer only reads, and writes only its results: it runs in `<folder>/raw-Outputs`, the one
# place it may write, with no shell, git, gh or network. The worker does the rest of the skill
# itself. For step 1, the PR's head is the commit the safety checks passed, which the clone is
# still at, so the clone is the checkout of the changes (with Mathlib in `.lake/packages`), and
# the worker writes the PR's description and diff into the folder. For step 3, it makes the
# report from the results with the skill's `report.py`, after checking their format, which
# `report.py` relies on; step 4 has nothing to clean up. It posts nothing if the clone changed
# while the reviewer ran, or if no handbook file has a good result.

def clone_state(clone: Path) -> list[str]:
    """What must not change while the reviewer runs: the commit, the files, the refs and the
    worktrees of the clone."""
    return [
        run(cmd, cwd=clone, capture=True, quiet=True).stdout
        for cmd in (
            ["git", "rev-parse", "HEAD"],
            ["git", "status", "--porcelain", "--untracked-files=all", "--ignored=no"],
            ["git", "for-each-ref"],
            ["git", "worktree", "list", "--porcelain"],
        )
    ]


def result_problem(result: object) -> str | None:
    """What is wrong with a review's result, against the format in the skill's `protocol.md`,
    or None if nothing is. `report.py` assumes the format, and fails on anything else."""
    if not isinstance(result, dict):
        return "the result is not a JSON object"
    if result.get("error"):
        return str(result["error"])
    score = result.get("score")
    if not (score is None or (type(score) is int and 0 <= score <= 5)):
        return "the score is not a whole number from 0 to 5, or null"
    if not isinstance(result.get("summary", ""), str):
        return "the summary is not text"
    improvements = result.get("improvements", [])
    if not (isinstance(improvements, list) and all(isinstance(i, dict) for i in improvements)):
        return "the improvements are not a list of JSON objects"
    for improvement in improvements:
        if missing := {"file", "line", "handbook-line", "suggestion"} - improvement.keys():
            return f"an improvement has no {', '.join(sorted(missing))}"
        if not (isinstance(improvement["suggestion"], str) and improvement["suggestion"].strip()):
            return "an improvement has no suggestion"
    return None


def collect_results(results: Path, report_from: Path) -> list[str]:
    """Copy each review's result in `results` to `report_from`, a result in the wrong format as
    an error (as `report.py` shows one); return the handbook files with a good result."""
    report_from.mkdir()
    reviewed = []
    for path in sorted(results.glob("*.json")):
        try:
            result = json.loads(path.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, UnicodeDecodeError) as error:
            result, problem = None, f"the result is not valid JSON ({error})"
        else:
            problem = result_problem(result)
        if problem is None:
            reviewed.append(path.stem)
        else:
            result = {"error": problem}
        (report_from / path.name).write_text(json.dumps(result, ensure_ascii=False), encoding="utf-8")
    return reviewed


def handbook_alignment(
    save: Path, tasks_from: Path | None, pr_url: str, checked: str, agent: Agent, started: str,
) -> str | None:
    """Run the skill handbook-alignment on the PR, and post its report there; return the
    comment's URL, or None if no report was posted."""
    clone = save / "physlib"
    folder = save / "reviews" / started
    results = folder / "raw-Outputs"
    number = pr_url.rstrip("/").split("/")[-1]
    skill_dir = ".agents/skills/handbook-alignment"
    try:
        # Read from upstream master (or `--tasks-from`), like the tasks, not from the agent's branch.
        skill = read_from(clone, tasks_from, f"{skill_dir}/SKILL.md")
        report_py = read_from(clone, tasks_from, f"{skill_dir}/report.py")
        if skill is None or report_py is None:
            raise WorkerError("there is no skill handbook-alignment")
        if skill.startswith("---"):
            skill = skill.split("---", 2)[-1]  # the text after the frontmatter
        if output(["git", "rev-parse", "HEAD"], cwd=clone) != checked:
            raise WorkerError(f"the clone is no longer at {checked}")
        results.mkdir(parents=True)
        # Step 1 of the skill, done here.
        description = folder / f"pr-{number}.json"
        description.write_text(output(
            ["gh", "pr", "view", number, "--repo", UPSTREAM,
             "--json", "number,title,body,author,baseRefName,headRefOid,files"], cwd=clone,
        ) + "\n")
        diff = folder / f"pr-{number}.diff"
        diff.write_text(run(
            ["git", "diff", "--no-color", "--no-ext-diff", f"upstream/{BASE_BRANCH}...{checked}"],
            cwd=clone, capture=True, quiet=True,
        ).stdout)
        skill_files = tasks_from or clone
        request = (
            f"#{number} non-interactive {folder}\n\n"
            f"The worker that runs you has done step 1, and does steps 3 and 4 itself: do step 2 only, "
            f"saving each result as `{results}/<name>.json`, and end with a final message saying "
            f"which handbook files you reviewed.\n"
            f"- The checkout of the changes is {clone}, at the PR's head {checked}. Use it in place of "
            f"`$WORK/pr-{number}`. Mathlib is in {clone / '.lake' / 'packages' / 'mathlib'}.\n"
            f"- The PR's description is {description}, and its diff is {diff}.\n"
            f"- The skill's files (`{skill_dir}/protocol.md`, `docs/ContributionHandbook/`) are in "
            f"{skill_files}.\n"
            f"- You have no shell: do not try to run git, gh, lake or a script. Only read, and only "
            f"write in {results}. Never change the checkout.\n"
        )
        reviewer = replace(agent, command=agent.review_command(results))
        before = clone_state(clone)
        result = reviewer.run(results, f"{skill.strip()}\n\nThe request: {request}", folder / "review.jsonl")
        if clone_state(clone) != before:
            raise WorkerError(f"the clone {clone} changed while the reviewer ran, so nothing is posted")
        if not result.ok:
            raise WorkerError(f"the reviewer did not finish; its final message was:\n{result.message}")
        report_from = folder / "results"
        if not (names := collect_results(results, report_from)):
            raise WorkerError(
                f"the reviewer left no result for any handbook file in {results}; its final "
                f"message was:\n{result.message}"
            )
        info(f"reviewed against: {', '.join(names)}")
        # Step 3 of the skill, done here.
        script = folder / "report.py"
        script.write_text(report_py)
        report = run([sys.executable, "-I", str(script), str(report_from)], capture=True, quiet=True).stdout.rstrip()
        (folder / "report.md").write_text(report + "\n")
        report += f"\n\n<sub>Made by {NAME}, with {agent.model} ({agent.name}, effort {agent.effort}).</sub>\n"
        posted = run(["gh", "pr", "comment", pr_url, "--body-file", "-"], capture=True, stdin_text=report)
    except (WorkerError, OSError) as error:
        info(f"no handbook alignment report was posted: {error}")
        return None
    url = posted.stdout.strip().splitlines()[-1]
    info(f"report: {url}" + (f" (cost: ${result.cost_usd:.2f})" if result.cost_usd is not None else ""))
    return url


###################
# 13. Clean up
###################
# Cleaning up the code

def clean_up(
    save: Path, branch: str, task: Task, agent: Agent, result: AgentRun, log: Path, pr_url: str | None,
    keep: bool = False,
) -> None:
    """Delete <branch> from the clone (unless `keep`), and tell the user what happened."""
    clone = save / "physlib"
    if not keep:
        run(["git", "switch", "--detach", f"upstream/{BASE_BRANCH}"], cwd=clone)
        run(["git", "branch", "-D", branch], cwd=clone)
    info(f"task: {task.name}")
    info(f"agent: {agent.name}, model: {agent.model}")
    if result.cost_usd is not None:
        info(f"cost: ${result.cost_usd:.2f}")
    info(f"log: {log}")
    if pr_url:
        info(f"PR: {pr_url}")
    elif keep:
        info(f"PR: none, as you said no. The branch {branch} is kept in {clone} until the next run, "
             "which deletes it; to open the PR yourself, push it to your fork and run `gh pr create`.")
    else:
        info("PR: none, as nothing changed")


###################
# 14. The whole run, and the command line
###################


def work(args: argparse.Namespace) -> int:
    """Run the steps, one after the other."""
    started = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S")
    tasks_from = Path(args.tasks_from).expanduser().resolve() if args.tasks_from else None

    step("1. Determine the save location")
    save = save_location()
    info(str(save))

    step("2. Determine if a fork exists and if not create one")
    fork = ensure_fork()

    step("3. Determine if a clone already exists, and if not make one")
    ensure_clone(save, fork)

    step("5. Finding the model to run the code on")
    agent = choose_agent(args.agent, args.model, args.effort)

    step("7. Reading the task")
    task = determine_task(save / "physlib", tasks_from, args.task, args.input)
    info(f"task: {task.name}" + (f" (from {tasks_from})" if tasks_from else ""))
    info(f"bash, for CI's linter scripts: {bash()}")  # missing, it stops here, before step 8
    prs = open_prs()
    task = replace(task, context=open_prs_context(prs))

    step("8. Create a new branch based on upstream/master")
    branch = create_branch(save, started)

    step("9. Running the task")
    result, log, changed = run_task(save, task, agent, started)

    pr_url = None
    declined = False
    if changed:
        step("10. Safety checks")
        checked = safety_checks(save / "physlib", branch, task, agent)

        step("11. Creating the PR")
        # The PRs again, as some may have opened while the agent worked.
        fresh = open_prs()
        prs = fresh if fresh is not None else prs
        overlap = overlapping(save / "physlib", checked, prs) if prs else []
        if confirm_push(save / "physlib", branch, checked, task, agent, args.yes, overlap, args.allow_overlap,
                        message=result.message, draft=args.draft):
            pr_url = open_pr(save, fork, branch, checked, task, agent, args.draft)

            step("12. Handbook alignment report")
            handbook_alignment(save, tasks_from, pr_url, checked, agent, started)
        else:
            declined = True

    step("13. Clean up")
    clean_up(save, branch, task, agent, result, log, pr_url, keep=declined)
    return 0


def parser() -> argparse.ArgumentParser:
    """The command line: the task, its input for `custom`, and the options."""
    top = argparse.ArgumentParser(prog=NAME, description="Run one task on PhyslibAlpha with an AI agent, and open a PR.")
    top.add_argument(
        "task", nargs="?",
        help=f"a task listed in {CONFIG}, or `custom` (default: the default task listed there)",
    )
    top.add_argument(
        "input", nargs="?",
        help="for `custom`, the task itself, word for word; for a task with `input = true` in "
        f"{CONFIG}, the input `X` it works on",
    )
    top.add_argument("--agent", choices=AGENTS, help="claude or codex (default: claude, then codex if it fails)")
    top.add_argument("--model", help="a full model ID; needs --agent (default: claude-opus-5-5 / gpt-6.1-sol)")
    top.add_argument("--effort", choices=EFFORTS, default=DEFAULT_EFFORT, help="default: high")
    top.add_argument(
        "--yes", action="store_true",
        help="push, open the PR and post the report without asking first (default: show the change and ask)",
    )
    top.add_argument("--draft", action="store_true", help="open the PR as a draft")
    top.add_argument(
        "--allow-overlap", action="store_true",
        help="with --yes, push even if the change touches a file that an open PR on upstream changes "
        "(default: stop, as the change may duplicate it)",
    )
    top.add_argument(
        "--tasks-from", metavar="PATH",
        help="read the tasks from the Physlib checkout at PATH instead of upstream master, to test them",
    )
    return top


def main(argv: list[str] | None = None) -> int:
    """Parse the command line and run the worker, reporting a failure rather than raising it."""
    top = parser()
    args = top.parse_args(argv)
    if args.model and not args.agent:
        top.error("--model needs --agent, since a model belongs to one agent")
    try:
        return work(args)
    except WorkerError as error:
        print(_paint("31", f"\nerror: {error}"), file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        print("\ninterrupted; the clone is left as it is", file=sys.stderr)
        return 130


if __name__ == "__main__":
    raise SystemExit(main())
