# lean-ledger's own rules for agents

- Everything is Lean: the library, the printer, the program, its tests and
  any helper or stand-in a test needs. No shell, bash, perl or Python files
  in this repository.
- The queue is `issues/ORDER` with one `issues/ID.md` per item, in rr2's
  format. It changes only through `rr2 issue add|move|edit|finish`, which
  takes the queue's lock and commits each change at once; never by hand.
- No dependency beyond Lean. Consumers pin this repository by commit; every
  pinned commit carries a pushed tag `pin/<sha12>` here, never moved or
  deleted.
- The record format (`Kind.render`, `Kind.parse`), the roots module's form
  (`parseRoots`) and the rules are a contract with every consumer's
  recorded data: a change needs the owner's approval and a plan for each
  consumer's records.
- Keep `README.md`'s module table, trust boundary and toolchain section
  true when they change.

## Architecture map

- The core is the pure verdict, `Ledger/Verdict.lean`: `Config`, the record
  format, the comparison and the rules. `Ledger/Extension.lean` (imports
  Verdict): the roots as inert data and the additive rule. Both do no I/O.
- `Ledger/Check.lean` (imports both): git and Lake through a `Runner`, the
  printer written out from `printerSource` and run in the checkout's Lake
  environment.
- `Printer.lean`: the printer, imports Lean; held by the library as text
  (`include_str`), never imported. `Tests/Main.lean` checks that the text
  the build holds is the file.
- `Ledger/Cli.lean`, `Main.lean`: the command line.
- Allowed directions: Verdict ← Extension ← Check ← Cli ← Main; nothing
  imports `Printer`.

## Trust, effects and privileged operations

- The check runs `git` and `lake` in the checkout it is given, and through
  `lake` the checkout's own code; `README.md`, Trust boundary, states what
  that covers and what not.
- `update` writes only the two record modules, each through a temporary
  file beside it renamed into place; `extension` clones the base into a
  directory it owns and removes it.

## Verification

`lake build`, `lake test`.
