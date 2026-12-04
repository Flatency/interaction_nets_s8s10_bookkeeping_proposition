# Two nested logical betas from one physical beta

The attempted producer-history invariant is **not proved or refuted here**.
Targeted runtime probes used real `compileRoot`, contractions, recorded frames,
and `NativeRetainedFanNames.labelKey` on two fixed source syntaxes already
present in the repository: Omega and NestedSpreadExample's nested projection.
They inspected 16 and 24 deterministic prefixes, respectively. Omega repeats
physical APP nodes, but those repeated nodes are not active LAM/APP redexes
at those checkpoints. No active-beta nested occurrence was found in either
probe. This is bounded exploratory evidence, not a completeness result.

The probe oracle compares actual recovered fan keys. It is NOT the public
source-report policy, and no report-admitted trace theorem is claimed. Heavy
report modules were not cached, so their source expressions were used only
in these standalone probes; their interfaces/certificates were not replicated
or claimed as imported proofs. `Probe.lean`, `NestedProbe.lean`, and filtered
logs are in the delivery. No arbitrary term enumeration was performed.

The checked deliverable takes the alternative bounded-composition route.
`nested_two` assumes an actual active beta (i,j), a successful OLD read at
its result entrance with empty lexical environment, and a nonempty OLD
transparent path from i.2 back to another entrance of the same j.2, with the
actual changed context. The inner body read must satisfy the existing
`NativeKeyedBetaLeaf.ReadSafe` at its smaller fuel. Retained old/new keys
agree, as supplied by actual `RefFire` in `firing_nested_two`. Conclusions:

- a constructed term u and post-read fuel;
- `Schedule.Steps Term.Beta 2 t u`;
- `u.treeSize < t.treeSize`;
- the actual beta contractum reads u at the original entrance/context.

Neither u, its post-read, nor an equality with a desired source reduct is a
premise. The theorem extracts both old source redexes by `beta_decompose`.
The inner body reads with lexical environment [i,i]. Singleton indexed lookup
cannot select either repeated owner: `duplicate_scope` therefore proves that
the inner term is closed. `drop_scope` removes those ambient frames without
changing the term, and `closed_instantiate` proves both discarded-argument
substitutions. This is an inner-then-outer logical development, exactly two
steps. Argument safety, argument cross-stack compatibility and argument
index-transport are unnecessary in this particular forced-erasing case.

The physical part is also derived. `follow_kept` proves any transparent hop
cannot consult the consumed LAM/APP heads. `skip_survives` preserves the old
corridor and its actual stack updates; `skip_installed` uses the real beta
result seam for the first body hop. The surviving inner body is transported
by the existing `read_transfer`, then the installed corridor yields the outer
post-read. No new support checker or supplied post-graph corridor is introduced.

The prior seven-node synthetic geometry is a regression of this theorem.
`Regression.derived_two` checks only old observations/corridor/inner ReadSafe,
then derives the root post-read and source steps. It does NOT use the earlier
`actual_post` computation. Its assigned Unit keys still have no proved
compileRoot/producer reachability. It is a test of the general seam theorem,
not an actual producer-key counterexample. The real retained-key RefFire
adapter is proved but has no new compiler-reachable nested positive witness
in this slice.

Limitations are deliberate: the outer lexical environment is empty, the
body-to-inner-redex corridor contains only transparent hops, and the inner
body has no further consumed-head dependency. This is not arbitrary nested
substitution or a complete finite development theorem. There may be further
source redexes in the retained inner term; no normal-form or whole-net halt
claim is made. The next algebraic extension is to delete the two repeated
frames over an arbitrary outer environment with the correct index lowering;
after that, lambda/application contexts and more nested visits need their
own composition. Producer-history observed-key preservation, public report
admission, general open-body support, four-port coupling and obligation ②
remain unresolved. The original covered predicate and library entry are unchanged; ten
declarations from these modules are added to the default audit.

Recheck with Lean 4.24.0 through the repository verification entry:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedNestedBeta S8S10.NativeKeyedNestedBetaRegression --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
```

These scoped checks do not constitute a full-library or legacy-entry build.
