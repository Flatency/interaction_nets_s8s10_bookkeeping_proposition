# Keyed NFRC cancellation and beta composition

`NativeKeyedNfrc.fire_forward` proves that a real NFRC+ x NFRC- cancellation
preserves every successful finite keyed root read at the SAME fuel, for any
incoming key stack and lexical environment. `fire_root_equiv` gives both
finite-read directions. No ordinary old read, equal contact keys, anticipated
read, target term or target recursive read is a hypothesis.

The proof uses the actual unary native patch and `contract` operation.
`splice` proves its installed wire through ContractWirePath.hasWire_iff.
Polarity and principal pairing classify every surviving negative entrance:
either its mate survives, or it meets the negative NFRC auxiliary. In the
second case unique wiring excludes a closed auxiliary component and forces
an exterior exit. The old reader takes exactly two transparent steps, with
its entire context unchanged. Resident node labels and producer keys survive.
The existing ANN `action_children` / `retained_children` lemmas supply child
polarity, and the existing Skip/Layers induction transports the whole finite
read tree. The layer correspondence is derived from geometry; it is not an
assumed complete-reader adapter. Reverse expansion costs at most 3 times the
new reader fuel; this is not a physical runtime bound.

`NativeKeyedBetaNfrcTrace` supplies two composition interfaces:

- `cancel_then_beta` needs the actual two firings, one old keyed read and only
  the existing selected-body `Residual` checks at the concrete beta fuel.
  The intermediate post-NFRC read and final beta result are derived. The
  logical beta count is exactly the existing old frontier count.
- `trace` covers finite `Schedule.Trace (SupportedFire o ctx)` histories.
  SupportedFire contains the actual RefFire and a syntactic action choice.
  NFRC has no support guard. A non-direct beta has BodyReady: its old Residual
  checks for every successful old read/fuel, so it accepts the fuel produced
  by preceding steps. `forget` recovers the actual RefFire trace. This is a
  sufficient old-body invariant, NOT a proof that every reachable beta has
  support. No successor semantic result is stored in the invariant.

NFRC contributes zero logical steps; beta frontier counts may be zero or
multiple and add along the trace. `cancellations` additionally preserves the
term at the same fuel for a pure NFRC corridor. The mixed interface retains
the existing non-direct beta restriction; it does not claim to cover direct
identity beta or remove cross-stack/body compatibility obligations generally.

The regression is a real compiler-reachable example inside an ordinary-
unreadable but keyed-readable interval. It reuses NativeAnnLastWitness's
closed source, all-APP placement, original first beta and LAM-copy. Then:

1. (1,0), (2,18), (3,21): LAM x NFRC-;
2. (17,7), (27,6): NFRC+ x APP;
3. (30,24): NFRC+ x NFRC- cancellation;
4. (12,8): LAM x APP beta.

Every firing and the complete nine-frame compiled trace are checked in Lean.
`blocked` gives an actual stuck-view route, proving ordinary failure for every
old fuel/environment. `post_unreadable` proves the post-NFRC ordinary root
remains unreadable. Only the OLD keyed read is computed (fuel 90, actual
NativeRetainedFanNames.labelKey). `post_keyed` follows from fire_forward.
The old beta Residual and count=1 are checked; `cancel_beta` derives an unknown
final term, its read, and exactly one source beta for the two physical steps.
Neither expected intermediate/final keyed reads nor an expected final term
are premises. This fixed directed regression validates the general interface;
no arbitrary lambda enumeration is used.

The example keeps its original constant-true oracle. Its RefFire reachability
is proved; public source-report admission is not. NFRC itself is oracle-
independent and uses true retained producer keys rather than assigned keys.

Remaining scope: this proves this one control rule, not NFRC propagation,
LAM-copy, general ANN/COMM or all mixed-history support. Other control-rule
keyed preservation and automatic beta body support still block obligation ②.
The original covered predicate and library entry are unchanged. The default
audit includes the seventeen new declarations.

Recheck with Lean 4.24.0 through the repository verification entry:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedNfrc S8S10.NativeKeyedBetaNfrcTrace S8S10.NativeKeyedNfrcRegression --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 150
```

These checks do not constitute a full-library or legacy-entry build.
