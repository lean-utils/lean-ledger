# Decisions

## Licence

- 2026-11-24, the whole repository: use the licence the Lean project uses,
  the Apache License 2.0 (Lean 4's own `LICENSE`, shipped with the
  toolchain as `~/.elan/toolchains/<toolchain>/LICENSE`), instead of the
  MIT licence the first commit b4b8a19 put in; this supersedes that
  choice. The owner is the only author in this repository's history, so he
  may relicense; this repository was never published under MIT. `LICENSE`
  holds the licence's full text
  (https://www.apache.org/licenses/LICENSE-2.0.txt) with the appendix's
  copyright line filled in as "Copyright 2026 Roman Frołow".

## The repository (2026-11-15)

The owner approved taking rr2's guarantee ledger checker into a project of
its own that other Lean repositories of the owner can use, each keeping its
own roots and records, and rr2's dependency on it (rr2 item dykxv6). The
design was decided by the coordinating rr2 session under the owner's
delegation, with consult round 20261115-212920-e1ed: the name `lean-ledger`;
an explicit configuration; the printer resolved by the library itself; fail
closed on an empty selection, missing roots and a ledger directory that
could hide proofs; one printer per commit for its toolchain.

A ledger directory inside a source directory is allowed, as rr2 keeps
`Rr2/Guarantees/` inside `Rr2/`, because the check refuses any `.lean` file
there other than the three data files; a ledger directory that is or holds
a source directory is refused.
