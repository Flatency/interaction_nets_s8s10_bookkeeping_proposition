# Repeated: original D0 suffix boundary

The reader throughout is the original
`CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning)`.
The starting prefix is exactly `RepeatedBirthPublicComm.public_prefix_comm`,
whose post-COMM keyed root was already proved in `RepeatedBirthPublicRoot`.

## Unconditional progress

`RepeatedSuffixAnn.public_prefix` extends that actual nine-edge public trace
by ANN at 32/33, obtaining ten edges. It recovers the actual producer key,
constructs a real diagonal source report, and excludes crossing occupancy in
every raw GeneralPortReference branch, including incomplete reports. The
argument does not substitute equal keys, Lineage, or an assigned oracle for
public report confirmation.

## Concrete ordinary-halting candidate, with explicit remaining gap

`RepeatedSuffixCandidate.moves` gives 29 further native moves. The kernel
checks their actual applicability, the final graph's well-formedness and
absence of every active pair, and its root `lambda h. h I I`.
`source_normal` proves this is a source normal form.

Exactly four moves in this tail are fan decisions:

| Tail index (zero based) | Actual positive / negative IDs | Proposed decision |
| --- | --- | --- |
| 0 | 41 / 36 | ANN |
| 1 | 40 / 37 | ANN |
| 18 | 58 / 59 | ANN |
| 26 | 65 / 66 | ANN |

The request list retains the **whole actual pre-state** at each site.
`RemainingReports` asks the original reader to justify these four ANN choices.
`ordinary_halt_of_reports` proves that these obligations suffice for a
39-edge public trace from the original compiled input to the passive endpoint.
The local constant bit in the mechanical native-edge check only proposes
these candidates; it does not discharge a source report or define a new reader.

**An unconditional original-D0 whole-net halt is not established.** Nor is
nontermination or absence of another publicly permitted suffix established.
This candidate's physical terminality and successful root read do not prove
its four report obligations.

## Precise first blocked source-report theorem

At the first outstanding contact, `RepeatedSuffixReportGap.key` is recovered
from the real state after the ten-edge public prefix. `computed_report` and
`raw_ann` produce an actual InputGraphSocketBindings report. Its source cut
is the outer beta `[]`. `cell` identifies the original x use and lexical
binder in each retained f-call copy; the two off-diagonal cells are empty.

`first_public_iff_no_cross` establishes the exact missing theorem:

```
not (PositiveReportSupport.OffDiagonal GeneralPortReference.raw
  RepeatedSource.source state.initialNet key)
```

This quantifies *all* legal source reports, including partial reports,
not only the constructed diagonal table. `no_extra`, `no_grouped`, and
`no_birth` check that the recursive PortHistory, grouped body, and birth
readers do not decode this key. In contrast, `native_present` and
`copy_pin_present` show that native binder/variable and copied-pin
interpretations are real remaining cases. No exclusion of these cases is
asserted. This is the next bounded semantic proof target.

## Reproduction and validation scope

Use the pinned Lean 4.24.0 with the existing exact-source standalone profile:

```sh
python3 scripts/verify_d0.py \
  --toolchain-bin /path/to/lean-4.24.0/bin \
  --output /tmp/repeated-suffix-review \
  --package-lib /path/to/lamping/.lake/build/lib/lean \
  --target S8S10.RepeatedSuffixReportGap --timeout 210
```

The verifier checks original-source hashes and recursive cache compatibility;
changed modules are recompiled. This increment adds ten representative
transitive axiom checks to `profiles/d0/axioms.json`. The target closure has
321 modules and 84 selected checks; the unchanged default D0 target has
45 selected checks. This is **not** an aggregate-entry or full-library build.
Temporary probes are not part of the candidate patch or evidence.
