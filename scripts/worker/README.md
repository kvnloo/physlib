# physlibAlpha-worker

> This README contains a mermaid diagram, so should be viewed using a markdown viewer.

`physlibAlpha_worker.py` runs one task on PhyslibAlpha with an AI agent and, once you have seen the change and said yes, opens a PR with the result. The numbers in the diagram are the sections of the script.

```mermaid
flowchart TD
    start(["physlibAlpha_worker.py [task] [input]"])
    subgraph setup ["Set up"]
        save["1. Find the save folder"]
        fork["2. Find or create the user's fork of physlib"]
        clone["3. Find or make a clone of the fork"]
        agent["5. Choose the agent (Claude Code, else Codex)"]
        task["7. Read and check the task and its input from<br>physlibAlpha_worker.toml and .agents/skills/(task)/SKILL.md;<br>the prompt ends with the rules step 10 enforces,<br>then lists the open PRs on upstream that change PhyslibAlpha,<br>so the agent does not duplicate them"]
        branch["8. Create a new branch from upstream/master<br>(the first step that changes the clone)"]
        save --> fork --> clone --> agent --> task --> branch
    end
    runTask["9. The agent runs the task in the clone"]
    changed{"Anything changed?"}
    checks["10. Safety checks, on one commit of everything the agent left<br>(new files included)<br>only PhyslibAlpha changed, nothing deleted,<br>every file has a valid module name, PhyslibAlpha builds,<br>no changed declaration depends on sorry or a<br>non-standard axiom (checked in Lean),<br>no added line uses an escape hatch<br>(unsafe, partial, implemented_by, extern, nolint, a linter turned off),<br>CI's PhyslibAlpha linters pass (theorem_lint, pseudo_lint and<br>api_map_lint included;<br>the shell ones through bash, on Windows Git for Windows' bash)"]
    ask{"11. Show the change (log, status, diff --stat),<br>a vouch sheet (new and changed declarations, references to verify,<br>size, long proofs, the agent's hand-back; shown under --yes too)<br>and any file it shares with an open PR on upstream,<br>and ask: push and open the PR?<br>(AI-POLICY §1.7; --yes skips the question)"}
    pr["11. Push the commit that was checked and open a PR on upstream<br>(--draft: as a draft)"]
    report["12. Handbook alignment report, posted on the PR<br>(the worker stages the PR's description and diff;<br>the reviewer only reads, with no shell or network,<br>and writes its results in one folder;<br>the worker checks them and makes the report;<br>nothing is posted if the clone changed or no result is good)"]
    clean["13. Delete the branch (kept if you said no) and print a summary"]
    stop(["Stop with an error, leaving the clone as it is"])

    start --> setup --> runTask --> changed
    setup -- "no such task, or a missing input" --> stop
    changed -- no --> clean
    changed -- yes --> checks
    checks -- pass --> ask
    ask -- "y" --> pr --> report --> clean
    ask -- "n" --> clean
    ask -- "no terminal and no --yes" --> stop
    ask -- "--yes, and the change shares a file<br>with an open PR (no --allow-overlap)" --> stop
    checks -- fail --> stop
    runTask -- agent fails --> stop

    classDef ends fill:#e5e7eb,stroke:#6b7280,color:#111827
    classDef setupStep fill:#dbeafe,stroke:#3b82f6,color:#1e3a8a
    classDef agentStep fill:#ede9fe,stroke:#8b5cf6,color:#3b0764
    classDef checkStep fill:#fef3c7,stroke:#d97706,color:#78350f
    classDef prStep fill:#dcfce7,stroke:#16a34a,color:#14532d
    classDef failStep fill:#fee2e2,stroke:#dc2626,color:#7f1d1d

    class start,clean ends
    class save,fork,clone,branch,agent,task setupStep
    class runTask,report agentStep
    class changed,checks,ask checkStep
    class pr prStep
    class stop failStep
    style setup fill:#eff6ff,stroke:#3b82f6,color:#1e3a8a
```
