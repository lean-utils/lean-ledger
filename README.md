# lean-ledger

A guarantee ledger for Lean 4 projects: it records what each theorem of a
project states, and what the definitions its statements rest on mean, and
fails a check when either changes without the owner recording it. Taken from
rr2's ledger (https://github.com/rofrol/rr2, `Rr2/Guarantees/`), itself from
rr's, with its paths and module names made a configuration.

A project keeps its own data, three Lean files in a directory it names:

| File | What |
| ---- | ---- |
| `Roots.lean` | the semantic roots, listed by hand: the predicates and instances the statements name and the definitions review adds, and the axioms granted to named proofs. Read as literal data, never run. |
| `Recorded/Statements.lean` | each proof's statement as Lean prints it, written by `--update` |
| `Recorded/Definitions.lean` | each definition the roots reach, transitively, with a fingerprint of its meaning and its module, written by `--update` |

The rules (what fails, who changes the records, what the check does not
see) are in `Ledger/Verdict.lean`'s module doc.

## Using it

    require «lean-ledger» from git "https://github.com/lean-utils/lean-ledger" @ "<commit>"

    -- the project's own program and its `lake test`
    def config : Ledger.Config :=
      { project := "rr2", sources := ["Rr2"], owned := ["Rr2"],
        guarded := ["Rr2", "Posix", "Issueq", "Tui"], ledgerDir := "Rr2/Guarantees" }
    def main (args : List String) : IO UInt32 := Ledger.cli config args

or, with no code, `lake exe ledger --source Rr2 --guard Posix ROOT [--update]`
(`Main.lean` lists the options and their defaults).

| Module | What |
| ------ | ---- |
| `Ledger.Verdict` | pure: `Config` and its `problems`, the record format (`Kind.render`, `Kind.parse`), the comparison and the rules, `verdict` |
| `Ledger.Extension` | pure: `parseRoots` (the roots module as inert data), the additive rule an integration applies to an agent's records (`recordExtension`, `rootOrigins`, `rootExtension`), `extensiblePath` |
| `Ledger.Check` | git and Lake through a caller's `Runner`: `modulesOf`, `print`, `check`, `update`, `extension` (against an integration base, in a private clone, under the caller's scratch directory) |
| `Ledger.Cli` | `cli` (`ROOT [--update]`) and `configOf` (the options of the program `ledger`) |
| `Printer.lean` | the printer, run interpreted in the checked checkout's Lake environment; the library holds its text (`Ledger.printerSource`) |

The configuration is explicit: which directories are scanned, which module
prefixes the project owns (every scanned module has one, and only their
predicates and instances are candidate roots) and which prefixes the roots'
walk fingerprints (the owned ones and the libraries the project pins by
commit; the walk stops at any other module, Lean's own included). The check
fails closed on an unusable configuration, on no module, on no roots module,
and on any `.lean` file in the ledger's directory other than its three data
files, so that no proof is hidden from the scan.

## Trust boundary

- The printer a check runs is the one compiled into the checker
  (`Ledger.printerSource`, written to a temporary file and run with the
  checkout's `lake env lean --run`), never the checkout's copy of this
  package: a candidate's `lake-manifest.json` that points this package
  elsewhere does not change the printer a consumer's own build runs.
- The configuration comes from the caller's code. A consumer's integration
  passes the one of its own running build, never one read from the
  candidate.
- Every module of an owned prefix must be read from the checkout's own
  build (`.lake/build/lib/lean`): a module found first on another search
  path (`LEAN_PATH`) or shipped by a dependency package under an owned name
  fails the printing.
- Not covered: the check runs the candidate's Lake, toolchain and Lean code
  (`lakefile.lean`, `#eval`, macros, `initialize`, imported with
  initializers enabled), which can make the build pass and the printer print
  what the records expect. It guards against a mistaken change and ordinary
  dependency substitution, not against a hostile candidate running as the
  same user; a consumer that integrates agents' work keeps an independent
  review for that.
- The printer's temporary directory is in the system's temporary directory
  and removed when the run returns; a kill of the check leaves it there.

## Toolchain

One printer per commit of this repository, for its `lean-toolchain`
(`leanprover/lean4:nightly-2026-11-19`). The printer uses Lean's
meta API, which changes between toolchains: a consumer pins a commit whose
toolchain is its own, and a toolchain bump here is a new commit consumers
move to with theirs.

## Checks

`lake build` and `lake test` (the pure rules, the printer on probe modules,
and the check, `update` and `extension` on throwaway Lake packages).

## Licence

Apache License 2.0.
