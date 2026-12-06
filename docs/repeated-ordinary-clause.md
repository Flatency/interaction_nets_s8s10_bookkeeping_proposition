# Repeated: the original ordinary clause and fan Gate

Based on `a515212bc2182ba8ac96ee7dd0489d942684705b`; all earlier proof blobs
and report definitions are preserved. Publication remains with the root task.

`RepeatedOrdinaryClause.ordinary_clause` combines the concrete result using
the original names and definitions:

* the source is closed;
* `CompleteKeySpecification.Halt` for the original lifted D0 reader, original
  placement, and the exact 39-frame trace to the existing endpoint;
* true `NoActivePair nativeSignature finish.net`, independently of report
  availability or scheduling terminality;
* `NativeCheckpointCoverage.covered frames = false`;
* the original `S8S10.ReadsRoot` returns `normalForm = λh. h I I`;
* every value read by that same original root reader has exactly the required
  equality `Quot.mk Term.Beta source = Quot.mk Term.Beta value`.

The frame list is `finish.past.reverse`; `FixedReference.past_of_trace` on the
fixed replay identifies it with the already-proved original public trace.
Coverage is computed using the unchanged original root-component and frame
predicates. Root uniqueness and the existing source normal-form proof give
the beta quotient via `Term.churchRosser`; no global reference contract is
assumed. This witnesses the ordinary clause for this one placement and trace,
including its uncovered premise, not the universal obligation on all inputs.

## Parameterized report-to-Gate connection

`SeparatedBodyFanGate.ann_action` applies to any original D0 public fan edge
with its recovered legacy name and a full raw-union no-cross result. It derives
ANN from the report; the selected bit is not a hypothesis.
`gate` adds actual retained full producer records at slots 2 and 3 of the same
lambda-copy and derives the existing `NativeFanPublicTrace.Gate`. Equality of
folded keys is a consequence of these records, not a substitute for full-tree
identity. Decoder failures are not claimed to be successful names; the existing
closed compiled prefix theorem recovers success when using the Gate for root
transport.

`SeparatedBodyReportUnion.no_cross` supplies the generic source-report argument
for lexically separated binder/body fronts with arbitrary nested request-owner
and object histories and its explicit decoder exclusions. That argument covers
all source histories and incomplete reports. The two final contacts instantiate
it, and `SeparatedBodyFanGate.Repeated.checked b` combines their original public
edges with their independently checked actual retained twins.

The remaining general bridge is to derive these geometry/decoder hypotheses
(or other sufficient report classes) for every actual public fan contact.
This does not infer a Gate for all D0 reports, general COMM, or a whole mixed
trace from two certified ANN edges.

## Exact-source verification boundary

The new proof modules are ordinary unprojected source. The unchanged profile
verifier additionally extracts exact, hash-checked original declarations from
six old modules: `CompleteKeySpecification.Halt`, `NativeCheckpointCoverage`
`acceptsFrame`/`covered`, `NativeCopyReadTrace.beta`/`lambdaCopy`,
`NativeResidualBeta.directIdentity`, `RootComponentProjection.names`, and
`LampingReadbackConstruction`'s wiring/discovery definitions. Only import and
namespace scaffolding changes in the generated profile. Original source files,
definitions, declaration names, runtime rules and the public spec are untouched.
These are not renamed surrogate tests or axioms. The complete old aggregate
modules and full library remain outside this verification boundary.

```sh
python3 scripts/verify_d0.py \
  --toolchain-bin /path/to/lean-4.24.0/bin \
  --output /tmp/s8s10-ordinary-clause-recheck \
  --cache /path/to/verified-cache/source:/path/to/verified-cache/lib \
  --package-lib .lake/packages/lamping/.lake/build/lib/lean \
  --target S8S10.RepeatedOrdinaryClause --timeout 210
```

Choose another fresh output path and omit `--target` for the original default
D0 target. Pinned Lean is 4.24.0. Default transitive audits allow only `propext`,
`Classical.choice`, and `Quot.sound`. No existing caches are copied, moved or
cleared. Exact results, proof blobs and reproduction commands accompany the patch.
