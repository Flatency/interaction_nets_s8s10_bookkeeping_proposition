# Installer-derived paired lexical owners

Base: PR #19 `8c3b5b713307099018c13d6d6840ca609a2d8f39`. This slice
adds three light modules and preserves every existing tracked blob, including
the published paired-frame example. It does not change the default entry or
audit list. Publication remains with the coordinating thread.

`NativeKeyedCopySyntaxAlignment.compiled_alignment` replaces the previous
fixture-specific finite `Aligned` proof. Its class is an arbitrary closed
compiler graph, a real beta-only `RefFire` prefix, then one actual LAM-copy
with a decoded request key. The operand is an old `Compiler.SyntaxAt`
subtree at an entry not consumed by that copy. The two incoming contexts
have top bits `false` and `b` at the request key; their tails and all other
keys are arbitrary. For **every fuel**, actual output cursors are `Aligned`
under the exchange of the two newly allocated owners. All old/internal
lambda owners are fixed by the allocator bound. No comparison of decoded
terms, target read, supplied new-fan key, or supplied alignment is a premise.

The proof uses the actual LAM-copy wire installer. A copied use reaches the
new positive front, then its actual pop selects owner `base + b.toNat`.
Every other binder fan on an old compiler variable route is retained: it
cannot be the consumed request, whose principal is wired to the copied
lambda. The real input producer uniqueness theorem makes its surviving key
different from the new positive front's key. Thus pushes cannot change the
selected branch. Induction covers internal lambda, APP, LAPP, and arbitrarily
long/shared negative-fan variable routes.

`compiled_normal_alignment` derives the pre-copy certificate from a normal
source-original compiler subtree and any beta-only prefix with two local
per-frame exclusions: its fixed entry survives and the consumed lambda is
outside its lexical scope. It calls the existing `NativeNormalSyntaxPrefix`
theorem. `compiled_read` then transports strict de Bruijn reads via an
injective map of **all** lexical frames, allowing repeated unrelated owner
IDs. No global owner-freshness assumption is introduced.

`NativeKeyedSuccessfulSupport.stable` proves exact ordered positive-key and
owner footprints identical at any two successful fuels, even if the lookup
environments and decoded terms differ. This is a general read-tree theorem,
not a computed cutoff. It says nothing about failed/truncated reads.

The client reuses the real closed source
`λh.(λx.(h x) x)(λz.(λu.λv.u u)(λq.h(q z)))` and its outer beta `(3,2)`,
LAM-copy `(7,6)`, selected beta `(9,8)`. An initial physical syntax certificate
for `λq.h(q z)` is transported across the first beta and instantiated through
the installer theorem. At every successful operand fuel, owner support is
`[1,14,18+b]`, and positive-key support is the one actual request key.
`compatible_at_success` combines this with the existing real APP-front
barrier. The new `cut_avoid`, `actual_core`, and `residual` reconstruct the
original interface; `development` derives **two logical beta contractions**
for the one physical selected beta, with a resulting keyed root read.
The prestate remains ordinary-unreadable (the existing all-fuel obstruction
applies). The post-read is derived, never supplied or computed as Core.

The regression still reuses finite checks for its initial compiler geometry,
one old operand read/support seed, body read, retained operand geometry, and
root decomposition/count. The generic alignment is independent of those
checks. A transitive declaration-dependency check confirms the new development
uses the actual installer/history theorems and **does not use** the old finite
`aligned`, old `paired_read`/`paired_avoid`/`cut_avoid`, old Core, old Residual,
or old development.

Remaining scope: this is one LAM-copy after a beta-only prefix, not arbitrary
intermediate-copy histories. General post-substitution operands may lack
`SyntaxAt`; input-key uniqueness does not cover arbitrary produced fronts.
We compose the actual later selected beta through the original Residual
interface, but do not prove that arbitrary later firings preserve the entire
alignment certificate. This does not close obligation ②, extend old `covered`,
validate arbitrary public reports, or prove termination. No old heavy entry,
full-library, or default audit run was attempted.

## Reproduction

Pinned Lean 4.24.0, reused shared incremental cache (no copies/deletions):

```sh
LEAN_BIN=/path/to/lean-4.24.0/bin
python3 scripts/verify.py modules \
  S8S10.NativeKeyedCopySyntaxAlignment \
  S8S10.NativeKeyedSuccessfulSupport \
  S8S10.NativeKeyedCopySyntaxAlignmentRegression \
  --toolchain-bin "$LEAN_BIN" --timeout 120
python3 scripts/verify.py audit \
  --manifest scripts/axioms-native-keyed-copy-alignment.json \
  --toolchain-bin "$LEAN_BIN" --timeout 120
```

Module run: `20261205T030149Z-i6062_fs`, passed.
Finite audit: `20261205T030221Z-82ddzi19`, all 18 new public theorems passed.
The additional whitelist permits only `propext`, `Classical.choice`,
`Quot.sound` transitively and also checks the dependency exclusions above.
