# Internal lexical owners and actual beta readiness

Baseline: published #19 `05a211ec0abeb462db14fb9ffaa881b6205602de`.
The lambda-free restriction is removed from the ordinary-readable class.
`NativeOrdinaryArgumentReady.compiled_ready` now derives the unchanged
`NativeKeyedBetaNfrcTrace.BodyReady` from only closed compilation (arbitrary
APP/LAPP annotation), a real allowed prefix, and the current active LAM/APP.
It requires no operand wire, local observation, descendant path, syntax shape,
Tree, Core, Residual, target term, or target read as an extra premise.
Allowed means the existing beta-or-shape-preserving control class; this is not
an assertion about arbitrary intermediate-copy histories.

The reusable new fact is physical lexical dependency:

* `NativeOrdinaryCutDemand.Needs g i e` records an old ordinary path from e to
  binder i, with no lambda rebinding i on that path. `Needs.mem` proves that
  any successful keyed reading at e, at any stack/fuel, must have i in scope.
  It is a finite concrete path relation, not a support checker or desired read.
* `path_demands` follows the actual keyed `Descends` path inside an old semantic
  Tree. The visited cut's lexical distinctness ensures no lambda on the route
  rebinds i. Every genuinely added ancestor frame n therefore has a body n.2
  that Needs i. `cut_demands` specializes this to all inserted body frames.
* `queries_avoid` distinguishes free and internal owners. An old free query is
  excluded from the inserted locals by the actual cut scope. Under an operand
  lambda n, the real `ReadSafe` proves n is not the consumed i, so i remains
  absent from the operand environment. If n were an inserted body frame,
  `Needs.mem` would force i into that successful child read, a contradiction.
  Thus even internal queried owners cannot collide with inserted frames.
* Actual `operand_safe` from the preceding slice supplies ReadSafe using the
  real beta installation and old ordinary compatibility. No unproved seam
  exclusion is introduced. `sites` feeds the inferred exclusion and stack
  compatibility into the existing, unmodified Sites/Core machinery.

For the entire root, `residual` derives both operand and body Trees separately
at each actual selected occurrence. `of_root` supplies Residual from any old
successful ordinary root and an old keyed observation in a well-formed graph.
`firing_development` directly calls the existing actual `RefFire` development:
for a non-direct beta it constructs the post keyed read and a source beta path
whose length is the old `NativeKeyedBetaFrontier.count`. This preserves zero
and multiple logical occurrences; it does not substitute physical length.
`compiled_ready` obtains the old Tree from the real compiler/history theorem.
No root target read is assumed or evaluated in these generic proofs.

The directed all-APP regression is
`λh.(λx.(h x) x)(λz.(λu.λv.u u)(λq.h(q z)))`.
It performs beta `(3,2)`, actual LAM×NFRC− `(1,0)`, then selected beta `(9,8)`.
The compiler allocates unused-v eraser 12, u fan 13, operand lambda 14, h fan
17; the control step produces lambda h 18 and demand cells 19/20.
The operand reads `λq.h(q z)` at actual outer scope `[7,18]`; its queried owners
are `[18,14,7]`, including internal q. Actual root-descendant paths justify both the operand and body environments
and their arriving stack. The cut path inserts frame 10.
The operand is explicitly outside the preceding lambda-free fragment.
`ready` depends only on the genuine prefix and current active pair, not on
these local computations. `supported_suffix` plugs into the existing mixed
trace. `two_logical_betas` constructs the final observation and two source beta
steps; only the OLD root read/count are kernel computed.

The preceding counterexample to “all queries belong to the outer scope”
remains valid. This proof does not assert that statement or that a broad
owner-set criterion is necessary in arbitrary graphs; it derives its sufficient
exclusion in this particular ordinary-readable class by actual dependency and
installation safety. It does not prove keyed-only unreadable intervals have
such ordinary paths, producer history preserves them through arbitrary copy,
or the full public reference obligation ②. Existing `covered`, reporting
contracts, default entry point and default audit manifest remain unchanged.
This is a new discharge of the keyed support interface using the already
proved ordinary-history class, not a claim that ordinary beta semantics had
previously been unproved.

Reproduction with Lean 4.24.0:

```sh
python3 scripts/verify.py --toolchain-bin /path/to/lean-4.24.0/bin modules S8S10.NativeOrdinaryCutDemand S8S10.NativeOrdinaryArgumentReady S8S10.NativeOrdinaryArgumentReadyRegression
python3 scripts/verify.py --toolchain-bin /path/to/lean-4.24.0/bin --manifest scripts/axioms-native-lambda-argument.json audit
```

Modules passed: `20261205T021151Z-p9h3lnr4`. Finite audit of all 30 new public
theorems passed: `20261205T021213Z-b72ruet7`. An independent transitive whitelist
allows only `propext`, `Classical.choice`, `Quot.sound`. Delivery preserves these
logs, exact blob manifest, and patches. No heavy/full/default broad run, cache
copy/move/deletion, modifications to another worktree, or push was performed.
