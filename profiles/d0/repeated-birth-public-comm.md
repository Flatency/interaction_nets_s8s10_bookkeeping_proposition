# A public COMM at the existing Repeated contact

## What changed

The previous single-binder APP/LAM return theorem excludes ANN if one source
use occurs on opposite arms. It does **not** license COMM. The present proof
identifies a structural obstruction to completing that argument, then supplies
a different, existing public report at a real compiled contact.

`BodyReturnCompiledSupport` connects the original marked return cells to the
original `ReturnPortAgreement.cells`. `ReturnForkPartition.missing` follows
the actual frozen producer and ordered compiler splits; its proof is checked
here, not taken as an assumption. Thus, whenever the original input graph reads
as `t` and `MultiOwnerBodyReturn.fromKey` succeeds, there is a fixed cell empty
in **every** marked snapshot (`uniformly_missing`). Neither a source window,
`singleBinder`, coverage, nor source closedness is needed for this exclusion.
Every `VariablePortReference.reports MultiOwnerBodyReturn.decode` witness
therefore fails to select COMM (`source_report_no_comm`).

If the earlier crossing-window hypotheses do hold, their return table selects
neither patch (`crossing_unselected`), while the full confirmed public union
excludes ANN. Any public COMM must have a report outside this particular source
return branch (`public_comm_needs_other_report`). This does not assert that all
other report branches are silent, nor that no compiler return can have one
crossed occupied cell.

## Actual Repeated prefix and a different report class

`BodyReturnExistingSites` reuses the unchanged `RepeatedSource.source`,
`RepeatedTrace.canonical`, and actual eight-step compiled prefix. None of the
eight steps has a pairing field, so `repeated_public_prefix` gives the prefix
for **any** source-table reader. The live pair is 28/15 and its key is recovered
by `ProducerBindingTransport.key`. The original APP/LAM return parser returns
`none` (`repeated_not_return`): negative 15 is an original splitter, not a
negative LAM-body front. No test key replaces the recovered producer key.

The actual key does satisfy the original `BinderSocketBirth.decode`:

- caller is the original outer `f` binder at `[fn]`;
- object is the original `x` binder at `[arg,body,fn]`;
- the rows are the two original `siteF` marks;
- the columns are the two original `siteX` marks;
- there is no positive-side restriction mask.

`RepeatedBirthPublicComm.window` verifies the input of the original outer beta
at `[]`: real redex, object lambda inside the argument, both caller uses, both
variables and their original owners. It supplies the original
`BinderSocketBirth.Window`, with no post-state read value or chosen pairing
assumed. `birth_report` constructs the original **computed** public report on
source script `[[]]` using `VariableHistorySearch.Valid` and the actual initial
Lamping graph lookup. The latter is rewritten only by its proved `input_eq`.
The private `initial_valid` helper repeats the proof of the existing
`VariableHistorySearch.at_start`, using the original `Valid` and `Realized`
definitions; it does not introduce a substitute validity condition.

The exact table theorem is, for every row `i` and column `j`:

```
table i j = some [
  (inserted <siteF i, []> <siteX j, []>,
   inserted <siteF i, []> <[arg,body,fn], []>) ]
```

All four cells contain a concrete variable/lexical-owner pair. `chooses`
kernel-checks the original `BindingChoice.select = some false`.
`raw_report` inserts that report through the existing BinderSocketBirth →
BinderSubtreeReference → BinderReturnReference → GeneralPortReference raw
union. `confirmed_report` explicitly quantifies **every** other raw report,
including partial and potentially conflicting reports: their support is
contained in this four-positive table. `public_choice` proves the unique
allowed bit is COMM.

`complete_named` recovers the complete producers from the actual prefix.
`lifted_choice` uses the unchanged `CompleteKeyReference.report_iff`, hence the
reader is exactly `lift GeneralPortReference.meaning`. `public_comm` gives the
real contraction and `public_prefix_comm` gives a nine-edge public trace.
The ninth edge chooses 28/15 directly from the two simultaneously waiting pairs;
it is not the ten-step explicit-oracle fixture that first chooses 32/33 ANN.
No Lineage oracle or arbitrary completion is used to justify any fan choice.

## Candidate checks and limits

Reading the existing `CaptureBodyReturn.obj` and `AffineReturnSites.obj` shows
inner-owned variables and ambient captures, so they are not the prior
singleBinder class. This is a source inspection, not a fresh rebuild of those
heavy concrete modules. Their old diagonal report theorems were not rechecked.
The Repeated parser exclusion and the alternative birth report above **were**
checked by Lean.

This is one original compiled/public prefix, not arbitrary front=true/false
COMM preservation or a general source-domain coverage theorem. It does not
realize the prior APP-return crossing hypotheses. The useful next question is
which actual returned contacts can simultaneously satisfy that parser and the
crossed request membership, and which other public branch covers those keys;
the ordered-split obstruction rules out filling the missing cell using this
same marked return branch.

## Validation and dependency boundary

Fixed Lean: `4.24.0` (repository toolchain), one thread, warnings as errors.
Use the exact-source verifier and the compiled Lamping dependency:

```sh
python3 scripts/verify_d0.py \
  --toolchain-bin /path/to/lean-4.24.0/bin \
  --output /tmp/return-birth-review \
  --package-lib /path/to/lamping/.lake/build/lib/lean \
  --target S8S10.RepeatedBirthPublicComm --timeout 90
```

The profile validates every extracted source hash and cache's recursive source
compatibility. Four additions retain exact original source text, with only
import/namespace scaffolding: `ReturnPortAgreement.cells`,
`ReturnSocketGeometry.key_data`, `ReturnRequestGroups.reqMarks_sites`, and the
original complete `ReturnForkPartition` namespace. Original Lean files and
old import entries are unchanged. This is not a normal full aggregate build.
No replacement axiom or weakened report definition is used.

The scoped verification checks the new target and the preserved five-edge D0
ANN regression in the exact-source profile. The principal declarations depend
only on `propext`, `Classical.choice` and `Quot.sound`. The repository
default/full-library audit and legacy aggregate are not implied by these
checks.
