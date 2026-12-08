Defects confirmed by the 2026-12-07 model audit: checks that cannot fail, ignored options, lost records

Requires: none

Verified by reading the source at 96bd8a95b1dd, nothing run (report: the model audit of 2026-12-07, prevention round 20261207-235151-0268). Each fix wants a test or seeded defect that fails first. Worst first:

- Ledger/Verdict.lean:228-234,383 with Printer.lean:204: two modules' private declarations of one name share a key, so an unrecorded one passes
- Ledger/Verdict.lean:191: --guard Lib/Dep passes validation, matches no module, guards nothing
- Printer.lean:149-178, Ledger/Cli.lean:51-55: inapplicable or repeated options ignored; --lib without --own checks nothing
- Ledger/Check.lean:110-113 print empty for single modes; :168 update does not create Recorded/
- Tests/Main.lean:334,377,445 pass for the wrong reason

Approved by the owner 2026-12-08 (translated: "I approve all", about the items from the 2026-12-07/08 model audit).
