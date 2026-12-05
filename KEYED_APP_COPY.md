# Positive fan / APP continuation copying

Base `2710c7254723498ddd8160a8d39755514d6e9594` is preserved unchanged.
This slice proves **DUP+ / APP** finite keyed-read equivalence using the
actual patch and genuine producer annotations.

`NativeKeyedAppCopy.compiled_root_equiv` applies after any actual compiled
prefix from any closed source, any APP/LAPP placement and any oracle.
For an actual DUP+ / APP firing, any lexical environment, any full incoming
keyed context and any term, a finite old root rawRead exists iff a finite
new root rawRead exists. There is no target-read, fixed branch, key
freshness, non-reentry, ordinary-read, public-report or LAM-copy semantic
premise. Fuel can differ. Unlike the previous LAPP-copy theorem, this is
not a same-fuel equality or a runtime-cost estimate.

`patch_shape` checks all four outputs and ordered wires: APP copies 0/1,
negative argument front 2, positive result front 3. The old positive fan's
auxiliaries route to the APP-copy principals; the old APP argument/result
auxiliaries route to the corresponding front principals. `wires` reuses
actual `FanNativeWires.wire_iff` by temporarily relabelling APP as DUP-
for the wire theorem only (same arity and same actual patch wires). The
semantic layers always use the real APP/DUP-/DUP+ labels. No new claim is
made about a label-erased substitute semantics.

The essential stack calculation is in `app_layers` and `restore`:

- Old reading first exposes APP; its function branch pops b at the old
  positive fan, while its argument starts with the untouched old context.
- New reading pops b at the result front, then exposes APP copy b. Its
  function continues with that popped context. Its argument crosses the
  new negative front, pushes b back, and restores the **entire** old context.
- An empty stack at this key blocks both sides: the old function cannot
  read, and the new result front cannot read. A successful read itself
  determines b; it is never a constant or externally assumed selection.

`forward` and `backward` induct on finite reader fuel, generalized over all
contexts, environments and routed negative entrances. The branch may differ
at later visits to the same sink. Pure one-layer helpers combine recursive
witnesses with monotonicity; no recursive target read is assumed. The proof
covers internal auxiliary wires, cycles and finite stack reentry under the
actual well-formed graph conditions. Lambda environments remain unchanged.
`birth_records` gives all four actual output producer trees. `front_keys`
derives both polarized fronts' interpreted keys from the consumed positive
fan; both success and none annotations are covered. Retained keys follow
actual history extension. `compiled_recorded` discharges record completeness
for every actual compiled prefix, so the compiled theorem has no new
history invariant to prove.

The directed client compiles `λh.(λx.x x)(λz.z h)` with all APP placements.
It verifies β `(LAM 3,APP 2)`, lambda-copy `(LAM 6,DUP- 5)`, then
continuation-copy `(DUP+ 10,APP 7)`. The final patch has APPs 12/13,
negative fan 14 and positive fan 15. Both new keys are the actual x-binder
request key. Before and after, ordinary transparent root reading fails for
all fuel. The old keyed read is checked; the new read is derived by the
universal equivalence. A separate source-beta theorem gives the read term,
and no_pairing checks there are no fan/fan choices in this prefix. This is
an actual RefFire client, not a constant-key toy or a new Lineage/public
source-report admission theorem.

The rule contributes zero logical beta work once the old keyed read has
been coupled to a source term. General source coupling and beta body support
for other events remain open. This does not finish reference obligation II
or enlarge NativeCheckpointCoverage.covered. NativeKeyedPrefixDemand is
not needed or imported. No old source module or published worktree changed.

The mixed adapter `NativeKeyedAppCopyTrace` adds this interaction without
a read-side or report premise to the prior shape, erasure, beta and frozen
LAPP copy trace class. It carries actual compiled history at each step.
APP copy contributes zero source beta steps and may change reader fuel.
The end observation remains the original ordinary `ReadsRoot`.

Reproduce with pinned Lean 4.24.0:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedAppCopy S8S10.NativeKeyedAppCopyRegression S8S10.NativeKeyedAppCopyTrace --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-app-copy.json --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

Three light modules and twenty scoped transitive-axiom declarations were
checked; no legacy entry, default audit or full-library check is claimed.
