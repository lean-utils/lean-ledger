# Decisions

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
