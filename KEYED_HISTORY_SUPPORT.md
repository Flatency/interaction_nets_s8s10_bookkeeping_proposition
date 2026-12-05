# History-derived local keyed support

This slice removes the local ordinary-read / observed-key-agreement premise
for a structural class of actual compiled histories. It does not assert the
unrestricted producer-key invariant from the previous investigation.

`Allowed f` means the actual frame is a LAM×APP beta, or its action satisfies
the repository's `AffineAdminPatch.shapePreserving`. All beta bodies are
allowed, including direct identities. Shape-preserving steps include ordinary
demand movement, APP/LAPP activation and the supported fan/demand crossings.
It excludes syntax copying, ANN and COMM. The condition inspects actions;
it does not inspect target terms, reads, local support or anticipated reads.

`compiled` takes any closed term, any APP/LAPP placement, any oracle, and a
real `Trace (RefFire o)` from `refInit`. For any finite interleaving of these
actions it constructs a source reduct, its logical beta count, and the actual
ordinary root read. It calls `NativeReadableBetaAdapter.complete` (the actual
non-direct #14 theorem plus the existing identity theorem) for beta, and
`DemandSkeletonTransport.read_iff` for the other frames. No copies of these
proofs are used. Logical counts are summed, never identified with frame count.
The generic `trace` also starts from arbitrary well-formed readable residuals,
possibly after earlier copying; only its starting root read is a premise.

`descendant_ordinary` proves a new dynamic navigation fact. A `Descends` path
uses the actual keyed move, lexical environments and evolving stacks. From a
successful ordinary read at its start, induction along that path constructs a
successful ordinary local read at its endpoint and a no-larger subtree. The
ordinary visible-layer theorem aligns each keyed layer, including transparent
steps; no final keyed read or target term equality is a premise.

The resulting compiled-history interfaces are:

- `compiled_local`: supplies a local ordinary read and an empty footprint,
  with a witness fuel at least any requested minimum.
- `compiled_unobserved`: for every fuel and every incoming keyed stack, the
  local dynamic positive-principal footprint is empty.
- `compiled_compatible`: arbitrary two incoming stacks are `Compatible` for
  that finite local tree, with no local ordinary or footprint premise.
- `compiled_body_heads`: for a selected body reached from the root, all
  non-cut descendants of its successful old keyed read have retained heads.
  The previously supplied ordinary-body read is now inferred from history.

The key assignment can be any total function, so these theorems apply directly
to actual `NativeRetainedFanNames.labelKey`. No guessed key disequality or
physical-owner freshness is assumed. `compiled_body_heads` retains the actual
active pair, root-to-body cursor, successful old keyed body read, body-to-local
cursor and non-cut test. It does not claim every physical body is root-visible.

The regression imports the existing two compiled multiplicity trajectories
(the second physical beta accounts for zero or two logical betas). It derives
local compatibility after them and any further allowed suffix, using only their
actual traces, closedness and action classification. It does not invoke their
computed intermediate/final readbacks or compute any new support tree.

Boundaries: this class has ordinary-readable roots throughout. It neither
covers nor crosses LAM-copy/ANN/COMM intervals whose ordinary reader can fail,
although the unrestricted keyed reader may succeed there. The existing zero
example's discarded body is not made root-visible by this theorem. Supporting
such off-root bodies or copied shared bodies still requires other history
invariants. This is an independent structural class, not an enlargement of
`NativeCheckpointCoverage.covered`, and it does not close obligation ②.
RefFire uses the supplied oracle throughout; no public source-report admission
or four-port coupling theorem is claimed.

Recheck with Lean 4.24.0 through the repository verification entry:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedHistorySupport S8S10.NativeKeyedHistorySupportRegression --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
```

The default library entry is unchanged; the added modules contribute ten
audit declarations. These scoped checks do not constitute a full-library
or legacy-entry build.
