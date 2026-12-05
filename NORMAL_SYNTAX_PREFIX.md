# Original normal bodies through beta prefixes

This slice is based on preserved commit
`11b17edb9dc13e663d277cafac99c9d04534d5d0` (tree
`ce7f232ec25a1a3ec3f8680e06f8091d80e42f00`). It adds two light Lean modules;
no existing source, entry point or default audit manifest is changed.

`NativeNormalSyntaxPrefix.compiled_body` covers arbitrary closed sources,
APP/LAPP placement and finite actual `RefFire` beta-only prefixes. Start
with a source-original lambda body certificate at its actual environment
`i :: Γ`, in the initial compiler graph, and its actual owner node `i`.
If that source body is beta-normal and each firing's positive owner is
outside `i :: Γ`, the same owner and entire `SyntaxAt` certificate survive.
The original local certificate can be extracted from `compileRoot_syntax`
or `emit_syntax`. No certificate at the prefix endpoint is a premise.

The proof derives all inner head, wire and binder-fan preservation. A
compiler non-lambda term cannot enter a lambda principal, by unique wiring;
therefore an APP in a normal subtree cannot be the consumed APP. Lambda
heads and the body entry survive by their actual wires and owner tags.
Negative binder fans cannot be either consumed syntax node. `body_trace`
derives entry survival, so the per-frame condition is only the action and
positive owner exclusion, not a check over the body tree or all cursors.
The more general `retained`, `fire` and `trace` lemmas expose the geometric
argument. Normality is a sufficient structural restriction, not a claim
of maximal coverage (e.g. an internal LAPP redex need not be active).

`drop_unused` removes a block of lexical frames when the original term is
scoped entirely over the preceding prefix. It preserves the actual binder
owners, negative fan paths and de Bruijn indices. It needs neither global
physical-owner freshness nor a target read. It composes with the earlier
fresh-frame insertion lemma for the actual newly allocated copy owner.

The existing closed source
`λh.(λx.(h x) x)(λz.(λu.u u) z)` supplies a real client. The new proof
extracts `u u` from the *whole initial* `compileRoot_syntax` certificate at
`[9,7,1]`, transports it through actual beta `(3,2)`, removes unused frame
`7`, and then uses actual LAM-copy `(7,6)` and fresh-frame insertion to
obtain `[9,12+b,1]`. `actual_lexical` pairs this exact environment with the
existing real keyed root path. `compiled_body_compatible` now proves
compatibility for every actual body descendant and every operand fuel
`fuel+2`, without a pre-copy or post-copy local-syntax premise. This is the
same nonempty-stack example whose operand fails at empty stack. Existing
key/producer and copy installation proofs are imported, not recreated.
The preceding delivery's producer isolation and the root's Core bridge
are not duplicated here.

There is also a real boundary witness in the same compiler prefix. Before
outer beta, retained use `(5,1)` is the variable `x`. Afterwards ordinary
reading succeeds there with the closed argument, but
`no_substituted_use_syntax` proves there is **no** `SyntaxAt` for **any**
environment or term: the old negative use fan now leads to a lambda
principal. Compiler syntax does not encode this transparent non-variable
edge. This is a failure of unrestricted syntax-certificate transport,
not of reading, beta semantics, or obligation II. It also explains the
scope exclusion: substitutions into the protected region remain outside
this preservation class. Arbitrary intermediate-copy histories and
non-normal original bodies are not covered. No public-report admissibility,
whole-net halting, global simulation or enlarged `covered` is asserted.

Reproduce with pinned Lean 4.24.0 and the existing light dependency cache:

```sh
python3 scripts/verify.py modules S8S10.NativeNormalSyntaxPrefix S8S10.NativeNormalSyntaxPrefixRegression --toolchain-bin /path/to/lean-4.24.0/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-native-normal-syntax-prefix.json --toolchain-bin /path/to/lean-4.24.0/bin --timeout 120
```

The delivery directory contains the patch, exact commit/tree/blob manifest,
entry-point logs/results and an independent transitive axiom whitelist.
The strict allowed set is `propext`, `Classical.choice`, `Quot.sound`.
Only these target modules and the finite manifest are checked. The old
heavy entry point, full library and default broad audit are not run.
