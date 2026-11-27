# Cached conductor-one RH session

This target checks `RHIndexed.riemannHypothesis : _root_.RiemannHypothesis` on the warm Windows Lean 4.33.0 compact project. The source specializes the compact prime-error estimate and its zero-exclusion criterion at conductor one. It imports the arithmetic prerequisites and contains its own zeta reflection step. This target covers RH-02 and its consequence in the [indexed proof](https://chatgpt.com/library?file_id=libfile_ebbd3b1b6f9881918320758c4d6d624d&account_id=personal). Separate Lean declarations would be needed to certify the fourth-power bound and its converse (RH-03 and RH-04).

## Start in Windows Command Prompt

With an existing v21-style cache at `C:\G4330\compact-4330\project`, open this checkout and call `migration\windows-rh-stage1\Run.cmd`. If the launcher has not been downloaded yet, these commands work from any directory.

```bat
if not exist "%LOCALAPPDATA%\RHStage4330\migration\windows-rh-stage1\Run.cmd" git clone --single-branch --branch adapter/grh-compact-lean4330 https://github.com/randogelist/Finite-Dirichlet-Factorization-Closure-of-GRH.git "%LOCALAPPDATA%\RHStage4330"
call "%LOCALAPPDATA%\RHStage4330\migration\windows-rh-stage1\Run.cmd"
```

The launcher starts the first attempt immediately, waits for any existing compact build to release its lock and reuses Lake's compiled project modules and pinned dependency checkouts. It applies committed Lean repairs from `adapter/grh-compact-lean4330` before each new attempt. It checks the toolchain, project build inputs, dependency revisions and the warm Mathlib cache. It leaves unrecognized edits in place and reports the affected path.

Keep the window open. Between attempts the session holds its own session lock and releases the shared build lock. A new repair commit starts the next incremental build. Ctrl+C closes the session. Use `-Root` for a different existing cache root, `-Processors` to set the processor budget (default 24), and `-PollSeconds` to change the revision-check interval (default 30).

## Results

Each attempt writes to `C:\G4330\compact-4330\rh-stage-runs\<attempt>\`. The build log is `04-build.log`, the axiom report is `05-axioms.log`, and failures are recorded in `07-failure.log`. A local pass produces `receipt.json` with the source revision, compiler and Mathlib pins, compiled module hash and audit hashes. The audit checks the literal Mathlib statement and the exact set `propext`, `Classical.choice`, `Quot.sound`.

The v21 [Windows receipt](../../evidence/local/COMPACT_GRH_4330_WINDOWS_V21.json) covers the original five exports in `+Main`, including `riemannHypothesis`. Its proof uses `New.grh`. The present target has a distinct declaration and receipt. Project certification uses the separately authorized Netcup verification path.
