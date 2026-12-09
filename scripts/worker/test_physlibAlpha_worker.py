"""Tests of `physlibAlpha_worker.py`.

`AxiomCheckTest` checks the axiom check of step 10 (safety checks). Each case is a file of a small
Lean project made in a temporary folder, using only Lean's core library and the toolchain in
Physlib's `lean-toolchain`, so no Mathlib build is needed; it is skipped without `lake` (elan).
The other tests need only git: they run the worker's steps on a small git repository made in a
temporary folder, with every `lake`, `gh` and agent call replaced by a stand-in. Run from the root
of a Physlib checkout:

    python3 -m unittest scripts/worker/test_physlibAlpha_worker.py -v
"""

from __future__ import annotations

import contextlib
import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from dataclasses import replace
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import physlibAlpha_worker as worker  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]

# The cheats a text search for `sorry` misses or is fooled by, and the honest cases it must let
# through. Each value is the text of one file, `PhyslibAlpha/<key>.lean`.
CASES = {
    # A review comment on the worker: the agent removes a comment that mentions sorry and adds a
    # `by sorry`, so the number of times `sorry` appears in the file is unchanged.
    "CommentSwappedForBySorry": """
theorem add_zero' (n : Nat) : n + 0 = n := by sorry
""",
    # `sorry`, `admit`, `axiom` and `native_decide` only in comments and docstrings: nothing to catch.
    "SorryOnlyInComments": """
/-! This file once had a `sorry`; we admit that `native_decide` and an `axiom` were tried. -/

-- TODO: remove the sorry below once it is proved
/-- Proved without sorry. Fields admit a zero. -/
theorem add_zero' (n : Nat) : n + 0 = n := rfl
""",
    "BySorry": """
theorem two_eq_two : 2 = 2 := by sorry
""",
    "TermSorry": """
theorem two_eq_two : 2 = 2 := sorry
""",
    "Admit": """
theorem two_eq_two : 2 = 2 := by admit
""",
    "SorryInsideHave": """
theorem lt_succ' (n : Nat) : n < n + 1 := by
  have h : n < n + 1 := by exact sorry
  exact h
""",
    # The main theorem has no `sorry` of its own; a helper lemma does.
    "SorryInHelperLemma": """
theorem helper (n : Nat) : n ≤ n + 1 := by sorry

theorem main' (n : Nat) : n ≤ n + 1 := helper n
""",
    # The word `sorry` never appears next to the proof: a macro produces it.
    "SorryFromMacro": """
macro "trust_me" : tactic => `(tactic| sorry)

theorem two_eq_two : 2 = 2 := by trust_me
""",
    "SorryInDefinition": """
def answer : Nat := sorry
""",
    "PrivateSorry": """
private theorem hidden : 2 = 2 := by sorry
""",
    "NewAxiom": """
axiom everything : ∀ p : Prop, p

theorem false_proof : 1 = 2 := everything _
""",
    "NativeDecide": """
theorem big : 2 ^ 10 = 1024 := by native_decide
""",
    # Honest proofs, including ones using the standard axioms (`Classical.choice` via `by_cases`).
    "Honest": """
theorem add_zero' (n : Nat) : n + 0 = n := rfl

theorem em' (p : Prop) : p ∨ ¬p := by
  by_cases h : p
  · exact Or.inl h
  · exact Or.inr h

theorem two_pow : 2 ^ 10 = 1024 := by decide
""",
}

# What the check must report for each case: (declaration, axiom) pairs, without the case's namespace.
EXPECTED = {
    "CommentSwappedForBySorry": [("add_zero'", "sorryAx")],
    "SorryOnlyInComments": [],
    "BySorry": [("two_eq_two", "sorryAx")],
    "TermSorry": [("two_eq_two", "sorryAx")],
    "Admit": [("two_eq_two", "sorryAx")],
    "SorryInsideHave": [("lt_succ'", "sorryAx")],
    "SorryInHelperLemma": [("helper", "sorryAx"), ("main'", "sorryAx")],
    "SorryFromMacro": [("two_eq_two", "sorryAx")],
    "SorryInDefinition": [("answer", "sorryAx")],
    "PrivateSorry": [("hidden", "sorryAx")],
    "NewAxiom": [("everything", "everything"), ("false_proof", "everything")],
    # `native_decide` adds an auxiliary axiom for its compiled check (checked on Lean v4.36.0).
    "NativeDecide": [("big", "big._native.native_decide.ax_1_1")],
    "Honest": [],
}


@unittest.skipUnless(shutil.which("lake"), "needs lake (elan) on the PATH")
class AxiomCheckTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.folder = tempfile.TemporaryDirectory()
        project = Path(cls.folder.name)
        shutil.copy(ROOT / "lean-toolchain", project / "lean-toolchain")
        (project / "lakefile.toml").write_text('name = "AxiomCheckTest"\n\n[[lean_lib]]\nname = "PhyslibAlpha"\n')
        (project / "PhyslibAlpha").mkdir()
        # The library's root imports only `Honest`: every other case is a file it does not import.
        (project / "PhyslibAlpha.lean").write_text("import PhyslibAlpha.Honest\n")
        for name, text in CASES.items():
            (project / "PhyslibAlpha" / f"{name}.lean").write_text(f"namespace {name}\n{text}\nend {name}\n")
        modules = ["PhyslibAlpha", *(f"PhyslibAlpha.{name}" for name in CASES)]
        built = subprocess.run(["lake", "build", *modules], cwd=project, capture_output=True, text=True)
        if built.returncode != 0:
            raise RuntimeError(f"the test project did not build:\n{built.stdout}\n{built.stderr}")
        cls.project = project

    @classmethod
    def tearDownClass(cls) -> None:
        cls.folder.cleanup()

    def test_cases(self) -> None:
        for name, expected in EXPECTED.items():
            with self.subTest(case=name):
                found = worker.axiom_check(self.project, [f"PhyslibAlpha.{name}"])
                pairs = sorted(
                    (decl.split(".")[-1], axiom.removeprefix(f"{name}."))
                    for decl, axioms in found for axiom in axioms
                )
                self.assertEqual(pairs, sorted(expected), found)

    def test_several_modules_at_once(self) -> None:
        found = worker.axiom_check(self.project, ["PhyslibAlpha.Honest", "PhyslibAlpha.BySorry"])
        self.assertEqual(found, [("BySorry.two_eq_two", ["sorryAx"])])

    def test_no_modules(self) -> None:
        self.assertEqual(worker.axiom_check(self.project, []), [])

    def test_unbuilt_module_fails_closed(self) -> None:
        with self.assertRaises(worker.WorkerError):
            worker.axiom_check(self.project, ["PhyslibAlpha.DoesNotExist"])

    def test_file_the_library_does_not_import(self) -> None:
        # `BySorry` is built but not imported by PhyslibAlpha.lean; it is checked all the same.
        self.assertNotIn("BySorry", (self.project / "PhyslibAlpha.lean").read_text())
        found = worker.axiom_check(self.project, ["PhyslibAlpha", "PhyslibAlpha.BySorry"])
        self.assertEqual(found, [("BySorry.two_eq_two", ["sorryAx"])])

    def test_malformed_module_fails_closed(self) -> None:
        # The Python side refuses these before Lean runs; the Lean program refuses them too, for
        # a caller that skips the Python side.
        program = Path(self.folder.name) / "AxiomCheck.lean"
        program.write_text(worker.AXIOM_CHECK_LEAN)
        for module in ["PhyslibAlpha.Honest Extra", "PhyslibAlpha..Honest", "PhyslibAlpha.Honest.", "",
                       " PhyslibAlpha.Honest", "\u00abPhyslibAlpha\u00bb.Honest"]:
            with self.subTest(module=module):
                with self.assertRaisesRegex(worker.WorkerError, "not a module name"):
                    worker.axiom_check(self.project, [module])
                result = subprocess.run(["lake", "env", "lean", "--run", str(program), "marker", module],
                                        cwd=self.project, capture_output=True, text=True)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn("not a module name", result.stderr)
                self.assertNotIn("marker ", result.stdout)


def git(repo: Path, *args: str) -> str:
    """Run git in `repo`, without the user's hooks; return its output."""
    return subprocess.run(["git", "-c", "core.hooksPath=/dev/null", *args], cwd=repo, check=True,
                          capture_output=True, text=True).stdout.strip()


class FakeClone:
    """A git repository like the worker's clone: `upstream/master` and the branch the agent works
    on. Every command other than git that the worker runs is recorded instead of run."""

    BRANCH = "physlibAlpha-worker/20260101-000000"

    def __init__(self) -> None:
        self.folder = tempfile.TemporaryDirectory()
        self.save = Path(self.folder.name)  # the save folder; the clone is `<save>/physlib`
        self.path = self.save / "physlib"
        self.path.mkdir()
        git(self.path, "init", "--quiet", "--initial-branch=master")
        git(self.path, "config", "user.name", "Test")
        git(self.path, "config", "user.email", "test@example.com")
        git(self.path, "config", "core.hooksPath", "/dev/null")
        self.write("PhyslibAlpha.lean", "import PhyslibAlpha.Old\n")
        self.write("PhyslibAlpha/Old.lean", "theorem old : True := trivial\n")
        self.write("Physlib.lean", "\n")
        git(self.path, "add", "--all")
        git(self.path, "commit", "--quiet", "-m", "base")
        git(self.path, "update-ref", "refs/remotes/upstream/master", "HEAD")
        git(self.path, "switch", "--quiet", "--create", self.BRANCH)
        self.calls: list[list[str]] = []
        self.on_call = lambda cmd: None  # what a stand-in command does to the clone, if anything
        real_run = worker.run

        def run(cmd, cwd=None, capture=False, check=True, stdin_text=None, quiet=False):
            if cmd[0] == "git":
                return real_run(cmd, cwd=cwd, capture=True, check=check, stdin_text=stdin_text, quiet=True)
            self.calls.append(list(cmd))
            self.on_call(cmd)
            return subprocess.CompletedProcess(cmd, 0, stdout="https://github.com/o/r/pull/1\n", stderr="")

        self.patches = [mock.patch.object(worker, "run", run),
                        mock.patch.object(worker, "axiom_check", lambda clone, modules: [])]
        for patch in self.patches:
            patch.start()

    def write(self, path: str, text: str) -> None:
        (self.path / path).parent.mkdir(parents=True, exist_ok=True)
        (self.path / path).write_text(text)

    def close(self) -> None:
        for patch in self.patches:
            patch.stop()
        self.folder.cleanup()


TASK = worker.Task("next-step", "Do the next step.", "PhyslibAlpha: the next step")
AGENT = worker.Agent("claude", "claude-test", "high", ["claude"], lambda folder: ["claude"],
                     "Co-Authored-By: Claude <noreply@anthropic.com>")


class SafetyChecksTest(unittest.TestCase):
    """Review comment: the style check must see the files the agent created but never added."""

    def setUp(self) -> None:
        self.clone = FakeClone()
        self.addCleanup(self.clone.close)

    def test_untracked_new_file_is_committed_then_checked(self) -> None:
        self.clone.write("PhyslibAlpha/New.lean", "theorem new : True := trivial\n")
        self.clone.write("PhyslibAlpha.lean", "import PhyslibAlpha.Old\nimport PhyslibAlpha.New\n")
        # What `git ls-files` (used by lint-style.py) lists when the style linter runs.
        listed = []
        self.clone.on_call = lambda cmd: listed.append(git(self.clone.path, "ls-files", "PhyslibAlpha/*.lean")) \
            if "alphaPythonLinters.sh" in cmd[-1] else None
        checked = worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)
        self.assertEqual(checked, git(self.clone.path, "rev-parse", "HEAD"))
        self.assertEqual(git(self.clone.path, "status", "--porcelain", "--untracked-files=all"), "")
        self.assertIn("PhyslibAlpha/New.lean", listed[0].splitlines())
        build = next(cmd for cmd in self.clone.calls if cmd[:2] == ["lake", "build"])
        self.assertIn("PhyslibAlpha.New", build)
        message = git(self.clone.path, "log", "-1", "--format=%B")
        self.assertTrue(message.startswith(TASK.title) and AGENT.co_author in message, message)

    def test_untracked_file_outside_physlibalpha_fails(self) -> None:
        self.clone.write("Physlib/Sneaky.lean", "theorem s : True := trivial\n")
        with self.assertRaisesRegex(worker.WorkerError, "outside PhyslibAlpha: Physlib/Sneaky.lean"):
            worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)
        self.assertFalse(any(cmd[:2] == ["lake", "build"] for cmd in self.clone.calls))

    def test_deleted_file_fails(self) -> None:
        (self.clone.path / "PhyslibAlpha/Old.lean").unlink()
        with self.assertRaisesRegex(worker.WorkerError, "deleted or renamed: PhyslibAlpha/Old.lean"):
            worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)

    def test_a_linter_that_changes_the_clone_fails(self) -> None:
        self.clone.write("PhyslibAlpha/New.lean", "theorem new : True := trivial\n")
        self.clone.on_call = lambda cmd: self.clone.write("PhyslibAlpha/New.lean", "changed\n") \
            if cmd[-1] == "noAlphaImports" else None
        with self.assertRaisesRegex(worker.WorkerError, "changed during the checks"):
            worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)

    def test_open_pr_refuses_a_commit_that_was_not_checked(self) -> None:
        self.clone.write("PhyslibAlpha/New.lean", "theorem new : True := trivial\n")
        checked = worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)
        self.clone.write("PhyslibAlpha/New.lean", "theorem new : True := by sorry\n")
        with self.assertRaisesRegex(worker.WorkerError, "nothing was pushed"):
            worker.open_pr(self.clone.save, "me/physlib", FakeClone.BRANCH, checked, TASK, AGENT)
        git(self.clone.path, "commit", "--quiet", "--all", "-m", "after the checks")
        with self.assertRaisesRegex(worker.WorkerError, "nothing was pushed"):
            worker.open_pr(self.clone.save, "me/physlib", FakeClone.BRANCH, checked, TASK, AGENT)
        self.assertFalse(any(cmd[0] == "gh" for cmd in self.clone.calls))

    def test_open_pr_pushes_the_checked_commit(self) -> None:
        self.clone.write("PhyslibAlpha/New.lean", "theorem new : True := trivial\n")
        checked = worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)
        pushed = []
        real_run = worker.run

        def run(cmd, **kwargs):
            if cmd[:2] == ["git", "push"]:
                pushed.append(cmd)
                return subprocess.CompletedProcess(cmd, 0, "", "")
            return real_run(cmd, **kwargs)

        with mock.patch.object(worker, "run", run):
            url = worker.open_pr(self.clone.save, "me/physlib", FakeClone.BRANCH, checked, TASK, AGENT)
        self.assertEqual(pushed, [["git", "push", "origin", f"{checked}:refs/heads/{FakeClone.BRANCH}"]])
        self.assertEqual(url, "https://github.com/o/r/pull/1")


class EscapeHatchTest(unittest.TestCase):
    """An added line may not opt out of checks the axiom check and the linters cannot see."""

    HATCHES = [
        '@[implemented_by fastImpl] def slow (n : Nat) : Nat := n',
        'attribute [implemented_by fastImpl] slow',
        '@[extern "c_add"] def add (a b : Nat) : Nat := a + b',
        'unsafe def cast (a : Nat) : Int := unsafeCast a',
        'private partial def loop (n : Nat) : Nat := loop n',
        'partial instance : Inhabited Nat := ⟨0⟩',
        '@[simp, nolint docBlame] lemma l : True := trivial',
        'set_option linter.unusedVariables false in',
    ]

    def setUp(self) -> None:
        self.clone = FakeClone()
        self.addCleanup(self.clone.close)

    def check(self, text: str) -> None:
        self.clone.write("PhyslibAlpha/New.lean", text)
        worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)

    def test_each_hatch_on_an_added_line_fails_before_the_build(self) -> None:
        for line in self.HATCHES:
            with self.subTest(line=line):
                self.clone.calls.clear()
                with self.assertRaises(worker.WorkerError) as caught:
                    self.check(f"/-! Doc. -/\n\n{line}\n")
                self.assertIn(f"PhyslibAlpha/New.lean:3: {line}", str(caught.exception))
                self.assertIn("escape hatch", str(caught.exception))
                self.assertFalse(any(cmd[:2] == ["lake", "build"] for cmd in self.clone.calls))
                git(self.clone.path, "reset", "--quiet", "--hard", "upstream/master")

    def test_hatches_in_comments_docstrings_and_strings_pass(self) -> None:
        self.check(
            "-- unsafe def x := 1, set_option linter.all false\n"
            "/- @[extern \"x\"] /- nested -/ partial def y := 1 -/\n"
            "/-- Not `implemented_by`, not `@[nolint docBlame]`. -/\n"
            "def s : String := \"unsafe partial def @[extern]\"\n"
            "def q : Char := '\"'\n"
            "def unsafeName : Nat := 1 -- `partial def` below is not code\n"
        )
        self.assertTrue(any(cmd[:2] == ["lake", "build"] for cmd in self.clone.calls))

    def test_a_hatch_already_upstream_is_not_reported(self) -> None:
        self.clone.write("PhyslibAlpha/Old.lean", "unsafe def old : Nat := 0\n")
        git(self.clone.path, "commit", "--quiet", "--all", "-m", "upstream has a hatch")
        git(self.clone.path, "update-ref", "refs/remotes/upstream/master", "HEAD")
        self.clone.write("PhyslibAlpha/Old.lean", "unsafe def old : Nat := 0\n\n/-- New. -/\ndef new : Nat := 1\n")
        worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)
        self.assertTrue(any(cmd[:2] == ["lake", "build"] for cmd in self.clone.calls))

    def test_a_line_inside_an_unchanged_block_comment_is_not_code(self) -> None:
        self.clone.write("PhyslibAlpha/Old.lean", "theorem old : True := trivial\n/-\nnotes\n-/\n")
        git(self.clone.path, "commit", "--quiet", "--all", "-m", "upstream has a comment")
        git(self.clone.path, "update-ref", "refs/remotes/upstream/master", "HEAD")
        self.clone.write("PhyslibAlpha/Old.lean", "theorem old : True := trivial\n/-\nnotes\nunsafe def\n-/\n")
        worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)
        self.assertEqual(worker.lean_diff(self.clone.path, "upstream/master", "HEAD"),
                         [("PhyslibAlpha/Old.lean", "+", 4, "unsafe def")])


class VouchSheetTest(unittest.TestCase):
    """What to check before vouching for the change, shown at the push prompt."""

    def setUp(self) -> None:
        self.clone = FakeClone()
        self.addCleanup(self.clone.close)

    def sheet(self, files: dict[str, str], task: worker.Task = TASK, message: str = "",
              draft: bool = False) -> str:
        for path, text in files.items():
            self.clone.write(path, text)
        git(self.clone.path, "add", "--all")
        git(self.clone.path, "commit", "--quiet", "--allow-empty", "-m", "change")
        return "\n".join(worker.vouch_sheet(self.clone.path, git(self.clone.path, "rev-parse", "HEAD"),
                                            task, message, draft))

    def test_new_and_changed_declarations(self) -> None:
        sheet = self.sheet({
            "PhyslibAlpha/Old.lean": "theorem old : 1 = 1 := rfl\n",
            "PhyslibAlpha/New.lean": "/-- A lemma.\ndef in a docstring -/\n@[simp] lemma foo : 2 = 2 := rfl\n"
                                     "instance : Inhabited Nat := ⟨0⟩\n",
        })
        self.assertIn("6 changed Lean lines: small, easy to review", sheet)
        self.assertIn("New declarations:\n+ @[simp] lemma foo : 2 = 2 := rfl\n"
                      "+ instance : Inhabited Nat := ⟨0⟩\nChanged declarations:\n"
                      "- theorem old : True := trivial\n+ theorem old : 1 = 1 := rfl", sheet)
        self.assertNotIn("in a docstring", sheet)
        self.assertNotIn("must not alter", sheet)
        self.assertNotIn("hand-back", sheet)
        self.assertNotIn("draft", sheet)

    def test_alignment_must_not_change_meaning(self) -> None:
        task = replace(TASK, name="physlibalpha-align-with-handbook")
        sheet = self.sheet({"PhyslibAlpha/Old.lean": "theorem old : 1 = 1 := rfl\n"}, task)
        self.assertIn("Changed declarations: the change must not alter their meaning", sheet)

    def test_only_a_new_proof_is_not_a_changed_declaration(self) -> None:
        sheet = self.sheet({"PhyslibAlpha/Old.lean": "theorem old : True := by\n  trivial\n"})
        self.assertNotIn("Changed declarations", sheet)
        self.assertNotIn("New declarations", sheet)

    def test_many_new_declarations_are_cut_short(self) -> None:
        sheet = self.sheet({"PhyslibAlpha/New.lean": "".join(f"lemma l{i} : True := trivial\n" for i in range(15))})
        self.assertIn("+ lemma l11 : True", sheet)
        self.assertNotIn("l12", sheet)
        self.assertIn("+3 more", sheet)

    def test_references_are_to_be_verified(self) -> None:
        self.clone.write("docs/references-physlibAlpha.bib", "@article{Known:2007,\n  title = {T},\n}\n")
        sheet = self.sheet({"PhyslibAlpha/New.lean": "/-- [ref: Known:2007, Missing:1999] -/\n"
                                                     "-- arXiv:1234.5678, p. 12\n-- see https://example.org\n"
                                                     "lemma l : True := trivial\n"})
        self.assertIn("verify each yourself (AI-POLICY.md §2.1)", sheet)
        self.assertIn("PhyslibAlpha/New.lean:1: /-- [ref: Known:2007, Missing:1999] -/ (not in "
                      "docs/references-physlibAlpha.bib or docs/references.bib: Missing:1999)", sheet)
        self.assertIn("PhyslibAlpha/New.lean:2: -- arXiv:1234.5678, p. 12\n", sheet)
        self.assertIn("PhyslibAlpha/New.lean:3: -- see https://example.org", sheet)
        self.assertNotIn("New.lean:4:", sheet)

    def test_size_bands_and_long_proofs(self) -> None:
        proof = "lemma long : True := by\n" + "  skip\n" * 59 + "  trivial\n"
        sheet = self.sheet({"PhyslibAlpha/New.lean": proof})
        self.assertIn("61 changed Lean lines: medium", sheet)
        self.assertIn("PhyslibAlpha/New.lean:1: `lemma long` is 61 lines; AGENTS.md asks for proofs under 50", sheet)
        sheet = self.sheet({"PhyslibAlpha/New.lean": proof + "\n" + "lemma short : True := trivial\n" * 150})
        self.assertIn("212 changed Lean lines: very large: consider splitting it", sheet)
        self.assertNotIn("short` is", sheet)
        sheet = self.sheet({"PhyslibAlpha/New.lean": "lemma l : True := trivial\n" * 120})
        self.assertIn("120 changed Lean lines: large", sheet)
        self.assertNotIn("lines; AGENTS.md", sheet)

    def test_hand_back_and_draft(self) -> None:
        message = "\n\n".join(f"line {i}" for i in range(12))
        sheet = self.sheet({}, message=message, draft=True)
        self.assertIn("The agent's hand-back (check it against the diff):\nline 0\nline 1\n", sheet)
        self.assertIn("line 9\n(+2 more lines)", sheet)
        self.assertNotIn("line 10", sheet)
        self.assertIn("a draft PR is not reviewed until you mark it ready (docs/ReviewGuidelines.md)", sheet)


class ConfirmTest(unittest.TestCase):
    """Review comment: show the change and ask before pushing and opening the PR."""

    def setUp(self) -> None:
        self.clone = FakeClone()
        self.addCleanup(self.clone.close)
        self.clone.write("PhyslibAlpha/New.lean", "theorem new : True := trivial\n")
        self.checked = worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)

    def confirm(self, answers: list[str] | None, tty: bool = True, yes: bool = False,
                **extra) -> tuple[bool, str, list]:
        """Run confirm_push with `answers` typed at the prompt; return its answer, what it printed
        and the git commands it ran."""
        typed = iter(answers or [])

        def ask(prompt: str) -> str:
            try:
                return next(typed)
            except StopIteration:
                raise EOFError from None

        ran = []
        real_run = worker.run

        def run(cmd, **kwargs):
            ran.append(cmd)
            return real_run(cmd, **kwargs)

        printed = io.StringIO()
        with mock.patch("builtins.input", ask), mock.patch.object(worker.sys.stdin, "isatty", lambda: tty), \
                mock.patch.object(worker, "run", run), contextlib.redirect_stdout(printed):
            answer = worker.confirm_push(self.clone.path, FakeClone.BRANCH, self.checked, TASK, AGENT, yes,
                                         **extra)
        return answer, printed.getvalue(), ran

    def test_yes_shows_the_vouch_sheet(self) -> None:
        answer, printed, _ = self.confirm(None, tty=False, yes=True, message="States `new`.", draft=True)
        self.assertTrue(answer)
        for shown in ("Vouch sheet", "[d] shows the whole diff", "+ theorem new : True := trivial",
                      "States `new`.", "draft PR is not reviewed"):
            self.assertIn(shown, printed)
        self.assertLess(printed.index("Vouch sheet"), printed.index("§1.7"))

    def test_shows_the_change_before_asking(self) -> None:
        answer, printed, _ = self.confirm(["y"])
        self.assertTrue(answer)
        for shown in (TASK.title, self.checked, "PhyslibAlpha/New.lean", "1 file changed", "(clean)", "§1.7"):
            self.assertIn(shown, printed)

    def test_no_is_the_default(self) -> None:
        self.assertFalse(self.confirm([""])[0])
        self.assertFalse(self.confirm(["n"])[0])
        self.assertFalse(self.confirm([])[0])  # end of input

    def test_d_shows_the_whole_diff_then_asks_again(self) -> None:
        answer, _, ran = self.confirm(["d", "what", "n"])
        self.assertFalse(answer)
        self.assertIn(["git", "--no-pager", "diff", "upstream/master", self.checked], ran)

    def test_yes_does_not_ask(self) -> None:
        answer, printed, _ = self.confirm(None, tty=False, yes=True)
        self.assertTrue(answer)
        self.assertIn("1 file changed", printed)

    def test_no_terminal_and_no_yes_pushes_nothing(self) -> None:
        with self.assertRaisesRegex(worker.WorkerError, "nothing was pushed: there is no terminal"):
            self.confirm(["y"], tty=False)

    def test_draft(self) -> None:
        for draft in (False, True):
            calls = []
            real_run = worker.run

            def run(cmd, **kwargs):
                if cmd[:2] in (["gh", "pr"], ["git", "push"]):
                    calls.append(cmd)
                    return subprocess.CompletedProcess(cmd, 0, "https://github.com/o/r/pull/1\n", "")
                return real_run(cmd, **kwargs)

            with mock.patch.object(worker, "run", run):
                worker.open_pr(self.clone.save, "me/physlib", FakeClone.BRANCH, self.checked, TASK, AGENT, draft)
            self.assertEqual("--draft" in calls[-1], draft, calls[-1])

    def test_parser(self) -> None:
        args = worker.parser().parse_args(["next-step"])
        self.assertFalse(args.yes or args.draft)
        args = worker.parser().parse_args(["--yes", "--draft", "next-step"])
        self.assertTrue(args.yes and args.draft)


def gh_pr(number: int, *paths: str, changed: int | None = None, draft: bool = False) -> dict:
    """An open PR as `gh pr list --json number,title,author,isDraft,changedFiles,files` gives it."""
    return {"number": number, "title": f"PR {number}", "author": {"login": f"user{number}"},
            "isDraft": draft, "changedFiles": len(paths) if changed is None else changed,
            "files": [{"path": path, "additions": 1, "deletions": 0, "changeType": "ADDED"} for path in paths]}


class OpenPRsTest(unittest.TestCase):
    """Review comment: protect against duplicating work already in open human PRs."""

    def open_prs(self, result) -> tuple[list | None, str, list]:
        """`open_prs()` with gh giving `result` (a CompletedProcess, or an exception to raise);
        return its answer, what it printed, and the commands it ran."""
        ran = []

        def run(cmd, **kwargs):
            ran.append(cmd)
            if isinstance(result, Exception):
                raise result
            return result

        printed = io.StringIO()
        with mock.patch.object(worker, "run", run), contextlib.redirect_stdout(printed):
            prs = worker.open_prs()
        return prs, printed.getvalue(), ran

    def listed(self, *prs: dict) -> subprocess.CompletedProcess:
        return subprocess.CompletedProcess(["gh"], 0, json.dumps(list(prs)), "")

    def test_gh_failing_is_not_fatal(self) -> None:
        for result in (subprocess.CompletedProcess(["gh"], 1, "", "HTTP 502"),
                       worker.WorkerError("`gh` is not installed"),
                       subprocess.CompletedProcess(["gh"], 0, "not json", ""),
                       subprocess.CompletedProcess(["gh"], 0, "{}", "")):
            with self.subTest(result=result):
                prs, printed, _ = self.open_prs(result)
                self.assertIsNone(prs)
                self.assertIn("could not list the open PRs", printed)

    def test_asks_gh_for_the_open_prs_and_their_files(self) -> None:
        _, _, ran = self.open_prs(self.listed())
        cmd = ran[0]
        self.assertEqual(cmd[:3], ["gh", "pr", "list"])
        self.assertIn(worker.UPSTREAM, cmd)
        self.assertEqual(cmd[cmd.index("--state") + 1], "open")
        self.assertIn("files", cmd[cmd.index("--json") + 1].split(","))

    def test_keeps_the_prs_that_change_physlibalpha(self) -> None:
        prs, printed, _ = self.open_prs(self.listed(
            gh_pr(1, "Physlib/A.lean"),
            gh_pr(2, "PhyslibAlpha.lean"),  # the import list alone is not work to duplicate
            gh_pr(3, "PhyslibAlpha.lean", "PhyslibAlpha/B.lean", "Physlib/C.lean", draft=True),
        ))
        self.assertEqual([pr.number for pr in prs], [3])
        self.assertEqual(prs[0].files, ["PhyslibAlpha/B.lean"])
        self.assertEqual((prs[0].author, prs[0].draft), ("user3", True))
        self.assertIn("1 open PRs", printed)

    def test_says_when_gh_cut_a_list_short(self) -> None:
        _, printed, _ = self.open_prs(self.listed(gh_pr(4, "PhyslibAlpha/D.lean", changed=150)))
        self.assertIn("#4 changes 150 files, and gh lists only 1", printed)
        with mock.patch.object(worker, "PR_LIMIT", 2):
            _, printed, _ = self.open_prs(self.listed(gh_pr(5, "Physlib/E.lean"), gh_pr(6, "Physlib/F.lean")))
        self.assertIn("only the 2 newest are checked", printed)

    def test_context(self) -> None:
        self.assertEqual(worker.open_prs_context(None), "")
        self.assertEqual(worker.open_prs_context([]), "")
        prs = [worker.OpenPR(7, "Add the harmonic oscillator", "alice", True, ["PhyslibAlpha/QM/HO.lean"])]
        context = worker.open_prs_context(prs)
        self.assertIn("Do not duplicate their work", context)
        self.assertIn("- #7 Add the harmonic oscillator (by alice, draft): PhyslibAlpha/QM/HO.lean", context)

    def test_a_large_pr_is_listed_by_folder(self) -> None:
        files = [f"PhyslibAlpha/QM/F{i}.lean" for i in range(worker.FILES_LISTED)] + ["PhyslibAlpha/SM/G.lean"]
        context = worker.open_prs_context([worker.OpenPR(8, "Big", "bob", False, files)])
        self.assertIn(f"- #8 Big (by bob): PhyslibAlpha/QM/ ({worker.FILES_LISTED} files), PhyslibAlpha/SM/ (1 file)",
                      context)
        context = worker.open_prs_context([worker.OpenPR(8, "Small", "bob", False, files[1:])])
        self.assertIn("PhyslibAlpha/SM/G.lean", context)

    def test_the_agent_gets_the_context_and_the_pr_body_does_not(self) -> None:
        clone = FakeClone()
        self.addCleanup(clone.close)
        task = replace(TASK, context="Open PRs on upstream: - #7 ...")
        prompts = []

        def agent_run(clone_path, prompt, log):
            prompts.append(prompt)
            return worker.AgentRun(True, "done", None)

        with mock.patch.object(worker.Agent, "run", lambda self, *a: agent_run(*a)), \
                contextlib.redirect_stdout(io.StringIO()):
            worker.run_task(clone.save, task, AGENT, "20260101-000000")
        self.assertEqual(prompts, [f"{TASK.prompt}\n\n{task.context}"])

        clone.write("PhyslibAlpha/New.lean", "theorem new : True := trivial\n")
        with contextlib.redirect_stdout(io.StringIO()):
            checked = worker.safety_checks(clone.path, FakeClone.BRANCH, task, AGENT)
        bodies = []
        real_run = worker.run

        def run(cmd, **kwargs):
            if cmd[:2] == ["git", "push"]:
                return subprocess.CompletedProcess(cmd, 0, "", "")
            if cmd[:2] == ["gh", "pr"]:
                bodies.append(kwargs["stdin_text"])
                return subprocess.CompletedProcess(cmd, 0, "https://github.com/o/r/pull/1\n", "")
            return real_run(cmd, **kwargs)

        with mock.patch.object(worker, "run", run), contextlib.redirect_stdout(io.StringIO()):
            worker.open_pr(clone.save, "me/physlib", FakeClone.BRANCH, checked, task, AGENT)
        self.assertIn(TASK.prompt, bodies[0])
        self.assertNotIn("#7", bodies[0])
        self.assertIn("also listed the open PRs", bodies[0])

    def test_work_lists_the_prs_before_the_branch_and_in_the_prompt(self) -> None:
        args = worker.parser().parse_args([])
        order = []
        steps = {name: mock.DEFAULT for name in (
            "save_location", "ensure_fork", "ensure_clone", "choose_agent", "determine_task",
            "bash", "open_prs", "create_branch", "run_task", "clean_up",
        )}
        with mock.patch.multiple(worker, **steps) as fakes, contextlib.redirect_stdout(io.StringIO()):
            fakes["save_location"].return_value = Path("/nonexistent")
            fakes["determine_task"].return_value = TASK
            fakes["bash"].return_value = "/bin/bash"
            fakes["open_prs"].side_effect = lambda: order.append("open_prs") or [
                worker.OpenPR(7, "Add the harmonic oscillator", "alice", False, ["PhyslibAlpha/QM/HO.lean"])]
            fakes["create_branch"].side_effect = lambda *a: order.append("create_branch") or FakeClone.BRANCH
            fakes["run_task"].return_value = (worker.AgentRun(True, "nothing to do", None), Path("log"), False)
            self.assertEqual(worker.work(args), 0)
        self.assertEqual(order, ["open_prs", "create_branch"])
        given = fakes["run_task"].call_args.args[1]
        self.assertEqual(given.prompt, TASK.prompt)
        self.assertIn("#7 Add the harmonic oscillator", given.context)


class OverlapTest(unittest.TestCase):
    """Review comment: warn or block cleanly when the change touches an open PR's files."""

    def setUp(self) -> None:
        self.clone = FakeClone()
        self.addCleanup(self.clone.close)
        self.clone.write("PhyslibAlpha/New.lean", "theorem new : True := trivial\n")
        self.clone.write("PhyslibAlpha.lean", "import PhyslibAlpha.Old\nimport PhyslibAlpha.New\n")
        with contextlib.redirect_stdout(io.StringIO()):
            self.checked = worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)
        self.same = worker.OpenPR(8, "Also adds New", "bob", False, ["PhyslibAlpha/New.lean", "PhyslibAlpha/X.lean"])
        self.other = worker.OpenPR(9, "Something else", "carol", False, ["PhyslibAlpha/Y.lean"])

    def test_overlapping_files(self) -> None:
        found = worker.overlapping(self.clone.path, self.checked, [self.same, self.other])
        self.assertEqual(found, [(self.same, ["PhyslibAlpha/New.lean"])])

    def test_physlibalpha_lean_alone_is_not_overlap(self) -> None:
        # Both PRs add an import to PhyslibAlpha.lean; that is not duplicated work.
        imports = worker.OpenPR(10, "Adds an import", "dan", False, ["PhyslibAlpha.lean"])
        self.assertEqual(worker.overlapping(self.clone.path, self.checked, [imports, self.other]), [])

    def confirm(self, overlap, yes: bool, allow: bool = False, answers: list[str] | None = None):
        typed = iter(answers or [])
        printed = io.StringIO()
        with mock.patch("builtins.input", lambda prompt: next(typed)), \
                mock.patch.object(worker.sys.stdin, "isatty", lambda: True), contextlib.redirect_stdout(printed):
            answer = worker.confirm_push(self.clone.path, FakeClone.BRANCH, self.checked, TASK, AGENT,
                                         yes, overlap, allow)
        return answer, printed.getvalue()

    def test_yes_refuses_an_overlap(self) -> None:
        overlap = [(self.same, ["PhyslibAlpha/New.lean"])]
        with self.assertRaisesRegex(worker.WorkerError, "nothing was pushed: .*open PRs.*--allow-overlap"):
            self.confirm(overlap, yes=True)

    def test_allow_overlap(self) -> None:
        overlap = [(self.same, ["PhyslibAlpha/New.lean"])]
        answer, printed = self.confirm(overlap, yes=True, allow=True)
        self.assertTrue(answer)
        self.assertIn("#8 Also adds New (by bob): PhyslibAlpha/New.lean", printed)

    def test_asking_shows_the_overlap(self) -> None:
        overlap = [(self.same, ["PhyslibAlpha/New.lean"])]
        answer, printed = self.confirm(overlap, yes=False, answers=["n"])
        self.assertFalse(answer)
        self.assertIn("#8 Also adds New", printed)
        self.assertLess(printed.index("#8"), printed.index("§1.7"))

    def test_no_overlap_is_not_mentioned(self) -> None:
        answer, printed = self.confirm([], yes=True)
        self.assertTrue(answer)
        self.assertNotIn("open PRs", printed)

    def test_parser(self) -> None:
        self.assertFalse(worker.parser().parse_args([]).allow_overlap)
        self.assertTrue(worker.parser().parse_args(["--yes", "--allow-overlap"]).allow_overlap)


class ModuleNameTest(unittest.TestCase):
    """Review comment: a malformed module name must fail closed, before the build."""

    def test_module_name(self) -> None:
        self.assertEqual(worker.module_name("PhyslibAlpha/Foo/Bar.lean"), "PhyslibAlpha.Foo.Bar")
        self.assertEqual(worker.module_name("PhyslibAlpha.lean"), "PhyslibAlpha")
        self.assertEqual(worker.module_name("PhyslibAlpha/Spin_Half'.lean"), "PhyslibAlpha.Spin_Half'")

    def test_malformed_paths(self) -> None:
        # `a.b.lean` would be built as the module `PhyslibAlpha.a.b`, the file `PhyslibAlpha/a/b.lean`.
        for path in ["PhyslibAlpha/foo bar.lean", "PhyslibAlpha/a-b.lean", "PhyslibAlpha/1Up.lean",
                     "PhyslibAlpha//X.lean", "PhyslibAlpha/X.lean.txt", "PhyslibAlpha/a.b.lean", ".lean",
                     "PhyslibAlpha/\u03a8.lean", "PhyslibAlpha/x;rm.lean"]:
            with self.subTest(path=path):
                with self.assertRaises(worker.WorkerError):
                    worker.module_name(path)

    def test_axiom_check_refuses_a_malformed_module_before_running_lean(self) -> None:
        for module in ["PhyslibAlpha.x; rm -rf ~", "", "PhyslibAlpha..X", "--help"]:
            with self.subTest(module=module), mock.patch.object(worker, "run") as run:
                with self.assertRaisesRegex(worker.WorkerError, "not a module name"):
                    worker.axiom_check(Path("."), ["PhyslibAlpha.Honest", module])
                run.assert_not_called()


class LintersTest(unittest.TestCase):
    """The safety checks run the linters CI runs on PhyslibAlpha."""

    def setUp(self) -> None:
        self.clone = FakeClone()
        self.addCleanup(self.clone.close)

    def test_ci_linters(self) -> None:
        self.clone.write("PhyslibAlpha/New.lean", "lemma new : True := trivial\n")
        worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)
        theorem_lint = ["lake", "exe", "theorem_lint", "PhyslibAlpha"]
        for linter in (theorem_lint, ["lake", "exe", "pseudo_lint", "PhyslibAlpha"],
                       ["lake", "exe", "runPhyslibAlphaLinters"], ["lake", "exe", "noAlphaImports"],
                       ["lake", "exe", "alphaFileImports"], ["lake", "exe", "module_doc_lint"],
                       # API maps in Physlib cite PhyslibAlpha declarations; CI lints them.
                       ["lake", "exe", "api_map_lint"]):
            self.assertIn(linter, self.clone.calls)
        # The shell linter runs through bash (review comment: Windows cannot run it by its `#!`).
        self.assertIn([worker.bash(), "./scripts/lint/required/alpha/alphaPythonLinters.sh"], self.clone.calls)
        # The linters run on the built library.
        build = next(i for i, cmd in enumerate(self.clone.calls) if cmd[:2] == ["lake", "build"])
        self.assertLess(build, self.clone.calls.index(theorem_lint))

    def test_malformed_file_name_fails_before_the_build(self) -> None:
        self.clone.write("PhyslibAlpha/a-b.lean", "lemma new : True := trivial\n")
        with self.assertRaisesRegex(worker.WorkerError, "PhyslibAlpha/a-b.lean"):
            worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)
        self.assertFalse(any(cmd[:2] == ["lake", "build"] for cmd in self.clone.calls))

    def test_the_agent_may_run_pseudo_lint(self) -> None:
        self.assertIn("Bash(lake exe pseudo_lint:*)", worker.CLAUDE_PERMISSIONS)

    def test_the_agent_may_run_every_lake_linter(self) -> None:
        for linter in worker.LINTERS:
            if linter[:2] == ["lake", "exe"]:
                self.assertIn(f"Bash(lake exe {linter[2]}:*)", worker.CLAUDE_PERMISSIONS)


class BashTest(unittest.TestCase):
    """Review comment: on Windows, run the `.sh` linter through bash, and fail clearly without one."""

    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.root)

    def file(self, path: str) -> Path:
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.touch()
        return file

    def bash(self, which: dict[str, Path | None]) -> str:
        """`bash()` on Windows, with `shutil.which(name)` giving `which[name]`."""
        def fake_which(name: str) -> str | None:
            found = which.get(name)
            return str(found) if found else None
        with mock.patch.object(worker, "WINDOWS", True), mock.patch.object(worker.shutil, "which", fake_which):
            return worker.bash()

    def test_git_for_windows_bash_next_to_git(self) -> None:
        bash = self.file("Git/bin/bash.exe")
        for git in ("Git/cmd/git.exe", "Git/mingw64/bin/git.exe"):
            with self.subTest(git=git):
                self.assertEqual(self.bash({"git": self.file(git)}), str(bash))

    def test_git_for_windows_usr_bin_bash(self) -> None:
        bash = self.file("Git/usr/bin/bash.exe")
        self.assertEqual(self.bash({"git": self.file("Git/cmd/git.exe")}), str(bash))

    def test_git_bash_is_preferred_to_the_wsl_launcher(self) -> None:
        bash = self.file("Git/bin/bash.exe")
        wsl = self.file("Windows/System32/bash.exe")
        self.assertEqual(self.bash({"git": self.file("Git/cmd/git.exe"), "bash": wsl}), str(bash))

    def test_another_bash_on_path(self) -> None:
        bash = self.file("msys64/usr/bin/bash.exe")
        self.assertEqual(self.bash({"git": None, "bash": bash}), str(bash))

    def test_only_the_wsl_launcher(self) -> None:
        for launcher in ("Windows/System32/bash.exe", "Users/me/AppData/Local/Microsoft/WindowsApps/bash.exe"):
            with self.subTest(launcher=launcher):
                with self.assertRaisesRegex(worker.WorkerError, "Git for Windows.*WSL launcher"):
                    self.bash({"git": self.file("Git/cmd/git.exe"), "bash": self.file(launcher)})

    def test_no_bash_on_windows(self) -> None:
        with self.assertRaisesRegex(worker.WorkerError, "install Git for Windows"):
            self.bash({})

    def test_no_bash_elsewhere(self) -> None:
        with mock.patch.object(worker, "WINDOWS", False), mock.patch.object(worker.shutil, "which", return_value=None):
            with self.assertRaisesRegex(worker.WorkerError, "`bash` is not installed"):
                worker.bash()

    def test_missing_bash_stops_before_the_clone_changes(self) -> None:
        args = worker.parser().parse_args([])
        steps = {name: mock.DEFAULT for name in (
            "save_location", "ensure_fork", "ensure_clone", "choose_agent", "determine_task",
            "create_branch", "run_task",
        )}
        with mock.patch.multiple(worker, **steps) as fakes, \
                mock.patch.object(worker, "bash", side_effect=worker.WorkerError("no bash")), \
                contextlib.redirect_stdout(io.StringIO()):
            fakes["save_location"].return_value = self.root
            fakes["determine_task"].return_value = TASK
            with self.assertRaisesRegex(worker.WorkerError, "no bash"):
                worker.work(args)
        fakes["determine_task"].assert_called_once()
        fakes["create_branch"].assert_not_called()
        fakes["run_task"].assert_not_called()


class PromptTest(unittest.TestCase):
    """Every prompt ends with the rules the safety checks enforce."""

    def test_rules(self) -> None:
        for rule in ("lemma", "Theorems.txt", "theorem_lint", "@[pseudo]", "native_decide", "unsafe",
                     "weaken", "`True`", "faithfully", "example", "10 lines", "[TODO]"):
            self.assertIn(rule, worker.WORKER_RULES)

    def test_listed_task(self) -> None:
        task = worker.determine_task(ROOT, ROOT, "physlibalpha-next-step", None)
        self.assertTrue(task.prompt.endswith(worker.WORKER_RULES))

    def test_task_with_input(self) -> None:
        task = worker.determine_task(ROOT, ROOT, "physlibalpha-add", "E = mc^2")
        self.assertTrue(task.prompt.startswith("The input `X`:"))
        self.assertTrue(task.prompt.endswith(worker.WORKER_RULES))

    def test_custom_task(self) -> None:
        task = worker.determine_task(ROOT, None, "custom", "Prove the triangle inequality.")
        self.assertTrue(task.prompt.startswith("Prove the triangle inequality."))
        self.assertTrue(task.prompt.endswith(worker.WORKER_RULES))
        self.assertEqual(task.title, "PhyslibAlpha: Prove the triangle inequality.")


class ReviewPermissionsTest(unittest.TestCase):
    """Review comment: the handbook reviewer must only read, and write only its results."""

    def test_claude_reviewer_has_no_shell(self) -> None:
        work = Path("/save/reviews/x/raw-Outputs")
        status = json.dumps({"loggedIn": True, "authMethod": "claude.ai"})
        done = subprocess.CompletedProcess([], 0, status, "")
        # claude need not be installed, and the real account is not printed.
        with mock.patch.object(worker, "run", return_value=done), contextlib.redirect_stdout(io.StringIO()):
            command = worker.claude_agent("m", "high").review_command(work)
        self.assertFalse([arg for arg in command if arg.startswith(("Bash", "WebFetch", "WebSearch"))], command)
        self.assertEqual(command[command.index("--tools") + 1], "Read,Glob,Grep,Agent,Edit,Write")
        self.assertEqual(command[command.index("--permission-mode") + 1], "dontAsk")
        self.assertIn("--strict-mcp-config", command)
        edits = [arg for arg in command if arg.startswith("Edit(")]
        self.assertEqual(edits, ["Edit(//save/reviews/x/raw-Outputs/**)"])

    def test_claude_rule_on_windows(self) -> None:
        with mock.patch.object(worker.Path, "as_posix", lambda self: "C:/Users/me/raw-Outputs"):
            rules = worker.claude_review_permissions(Path("x"))
        self.assertIn("Edit(//c/Users/me/raw-Outputs/**)", rules)

    def test_codex_reviewer_is_sandboxed_without_network(self) -> None:
        work = Path("/save/reviews/x/raw-Outputs")
        with mock.patch.object(worker, "run"):  # codex need not be installed
            command = worker.codex_agent("m", "high").review_command(work)
        self.assertEqual(command[command.index("--sandbox") + 1], "workspace-write")
        self.assertEqual(command[command.index("--cd") + 1], str(work))
        self.assertIn("--skip-git-repo-check", command)
        self.assertIn("sandbox_workspace_write.network_access=false", command)
        self.assertNotIn("--add-dir", command)
        self.assertEqual(command[-1], "-")


class HandbookAlignmentTest(unittest.TestCase):
    """Step 12: the worker stages the skill's inputs and makes the report; the reviewer only
    writes its results. Review comments: read-only reviewer, and an empty report."""

    PR = "https://github.com/leanprover-community/physlib/pull/7"

    def setUp(self) -> None:
        self.clone = FakeClone()
        self.addCleanup(self.clone.close)
        self.clone.write("PhyslibAlpha/New.lean", "lemma new : True := trivial\n")
        self.checked = worker.safety_checks(self.clone.path, FakeClone.BRANCH, TASK, AGENT)
        self.folder = self.clone.save / "reviews" / "20260101-000000"
        self.results = self.folder / "raw-Outputs"
        self.posted: list[str] = []
        self.runs: list[tuple[Path, list[str], str]] = []
        self.review = lambda results: None  # what the stand-in reviewer does
        fake_run = worker.run  # FakeClone's: real git, everything else recorded

        def run(cmd, **kwargs):
            if cmd[0] == sys.executable:  # the skill's report.py, run for real
                return subprocess.run(cmd, capture_output=True, text=True, check=True)
            if cmd[:3] == ["gh", "pr", "view"]:
                return subprocess.CompletedProcess(cmd, 0, json.dumps({"number": 7, "title": "t"}), "")
            if cmd[:3] == ["gh", "pr", "comment"]:
                self.posted.append(kwargs["stdin_text"])
            return fake_run(cmd, **kwargs)

        def agent_run(agent, cwd, prompt, log):
            self.runs.append((cwd, agent.command, prompt))
            self.review(Path(cwd))
            return worker.AgentRun(True, "done", None)

        for patch in (mock.patch.object(worker, "run", run), mock.patch.object(worker.Agent, "run", agent_run)):
            patch.start()
            self.addCleanup(patch.stop)

    def align(self) -> str | None:
        with contextlib.redirect_stdout(io.StringIO()) as printed:
            url = worker.handbook_alignment(self.clone.save, ROOT, self.PR, self.checked, AGENT, "20260101-000000")
        self.printed = printed.getvalue()
        return url

    @staticmethod
    def result(results: Path, name: str, **fields) -> None:
        improvement = {"file": "PhyslibAlpha/New.lean", "line": 1, "handbook-line": "Every lemma has a docstring.",
                       "suggestion": "Add a docstring."}
        result = {"score": 4, "summary": "Mostly aligned.", "improvements": [improvement]}
        (results / f"{name}.json").write_text(json.dumps({**result, **fields}))

    def test_reviewer_runs_in_its_folder_with_the_inputs_staged(self) -> None:
        self.review = lambda results: self.result(results, "Style")
        self.assertEqual(self.align(), "https://github.com/o/r/pull/1")
        [(cwd, command, prompt)] = self.runs
        self.assertEqual(cwd, self.results)
        self.assertEqual(command, AGENT.review_command(self.results))
        diff = (self.folder / "pr-7.diff").read_text()
        self.assertIn("+lemma new : True := trivial", diff)
        self.assertEqual(json.loads((self.folder / "pr-7.json").read_text())["number"], 7)
        for text in (str(self.clone.path), self.checked, "step 2 only", str(self.folder / "pr-7.diff"),
                     "no shell"):
            self.assertIn(text, prompt)
        self.assertFalse(prompt.lstrip().startswith("---"))  # the frontmatter is left out

    def test_report_is_made_by_the_worker_and_posted(self) -> None:
        self.review = lambda results: self.result(results, "Style")
        self.align()
        [body] = self.posted
        self.assertIn("<!-- handbook-alignment-report -->", body)
        self.assertIn("Mostly aligned.", body)
        self.assertIn(f"Made by {worker.NAME}", body)
        self.assertEqual((self.folder / "report.md").read_text().rstrip(), body.split("\n\n<sub>")[0])

    def test_a_reviewer_that_changes_the_clone_posts_nothing(self) -> None:
        for change in (
            lambda: self.clone.write("PhyslibAlpha/New.lean", "lemma new : True := by sorry\n"),
            lambda: self.clone.write("PhyslibAlpha/Extra.lean", "\n"),
            lambda: git(self.clone.path, "branch", "sneaky"),
            lambda: git(self.clone.path, "commit", "--quiet", "--allow-empty", "-m", "x"),
        ):
            with self.subTest():
                shutil.rmtree(self.folder, ignore_errors=True)
                self.review = lambda results: (self.result(results, "Style"), change())
                self.assertIsNone(self.align())
                self.assertIn("changed while the reviewer ran", self.printed)
                self.assertEqual(self.posted, [])
                git(self.clone.path, "reset", "--quiet", "--hard", self.checked)
                git(self.clone.path, "clean", "-fdq")
                git(self.clone.path, "branch", "-q", "-D", "sneaky") if "sneaky" in git(self.clone.path, "branch") else None

    def test_no_results_posts_nothing(self) -> None:
        self.assertIsNone(self.align())
        self.assertIn("no result for any handbook file", self.printed)
        self.assertEqual(self.posted, [])
        self.assertFalse((self.folder / "report.md").exists())

    def test_only_broken_results_posts_nothing(self) -> None:
        def review(results: Path) -> None:
            (results / "Style.json").write_text("{not json")
            (results / "Bytes.json").write_bytes(b"\xff\xfe")
            self.result(results, "Naming", error="could not read the handbook file")
            (results / "List.json").write_text("[]")
            self.result(results, "Score", score=9)
            self.result(results, "Strings", improvements=["Add a docstring."])
        self.review = review
        self.assertIsNone(self.align())
        self.assertIn("no result for any handbook file", self.printed)
        self.assertEqual(self.posted, [])

    def test_one_good_result_among_broken_ones_is_posted(self) -> None:
        def review(results: Path) -> None:
            (results / "Style.json").write_text("{not json")
            self.result(results, "Strings", improvements=["Add a docstring."])
            self.result(results, "Naming", score=None)
        self.review = review
        self.assertIsNotNone(self.align())
        self.assertIn("reviewed against: Naming", self.printed)
        [body] = self.posted
        self.assertIn("| Naming | n/a |", body)
        self.assertIn("| Style | error | the result is not valid JSON", body)
        self.assertIn("| Strings | error | the improvements are not a list of JSON objects |", body)

    def test_improvements_need_the_fields_of_the_protocol(self) -> None:
        good = {"file": "", "line": 0, "handbook-line": "Every lemma has a docstring.",
                "suggestion": "Add a docstring."}
        self.assertIsNone(worker.result_problem({"score": None, "summary": "", "improvements": [good]}))
        self.assertIsNone(worker.result_problem({"score": 3}))
        for broken, problem in (
            ({k: v for k, v in good.items() if k != "suggestion"}, "an improvement has no suggestion"),
            ({k: v for k, v in good.items() if k not in ("file", "line")}, "an improvement has no file, line"),
            ({**good, "suggestion": "  "}, "an improvement has no suggestion"),
            ({**good, "suggestion": ["Add a docstring."]}, "an improvement has no suggestion"),
        ):
            with self.subTest(broken=broken):
                self.assertEqual(worker.result_problem({"score": 3, "improvements": [broken]}), problem)

    def test_a_clone_that_moved_is_not_reviewed(self) -> None:
        git(self.clone.path, "commit", "--quiet", "--allow-empty", "-m", "after the checks")
        self.assertIsNone(self.align())
        self.assertIn("no longer at", self.printed)
        self.assertEqual(self.runs, [])


if __name__ == "__main__":
    unittest.main()
