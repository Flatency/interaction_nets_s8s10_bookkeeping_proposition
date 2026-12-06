# Source-side β permutation preserves sparse report support

For a marked outer redex (λ.body) arg, select one real current-source β
at address p inside arg. There are two legal finite scripts:

1. Contract the chosen β inside arg, then contract the outer redex.
2. Contract the outer redex, then contract the copy at v ++ p for each
   occurrence v of the outer binder in body, in the structural
   left-to-right order used by the theorem.

The second script contains zero residual contractions if the argument is
erased. The address criterion checks the de Bruijn index against the number
of binders on the path to the use. The proof works on open marked fragments,
also under arbitrary surrounding source contexts.

`MarkedArgumentResiduals.contextual_permute` relates the endpoints by
`Same`: their unmarked syntax, node origins and the membership of each
node's copy history agree. The lists themselves need not agree: the
`Regression.nested_copy` case has two uses, one beneath a retained lambda,
and proves literal marked inequality.

`SparseResidualPermutation.observe_support` transports each sparse grouped
cell's availability and occupancy for any fixed tickets. Consequently the
selector is identical, which does not assert equality of wire payloads.
`reordered_report` also replays any common source suffix before observing
the sparse report. This is a source lemma only: not a projection of native
histories onto source positions, a result for body-nested β, or a proof
that every fan contact admits an original D₀ report.

Check with the standalone D₀ verifier and
`--target S8S10.SparseResidualPermutation`. This does not rebuild the
legacy full aggregate.
