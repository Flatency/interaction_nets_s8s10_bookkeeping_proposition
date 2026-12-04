# Conditional readback through retained fans

`NativeLamFanBodyRead.iff_readable` extends the permitted shared-body
structure to real retained fans. It proves complete finite-read equivalence
at the selected external LAM-copy branch, with the **same** incoming keyed
context and the **same** outer environment on both sides. The environment
must exclude the old outer owner and the selected new outer owner. This is
a conditional theorem, not a proof that every compiled or reachable body
satisfies its certificate, and not a theorem about arbitrary whole-net roots.

## What is checked on the old graph

`Body r f b e ctx` is a finite inductive certificate. Its fields contain old
resident nodes, old physical wires, survival of the visited nodes, and actual
old-key stack transitions. It covers retained LAM, APP and LAPP nodes,
retained binders, negative-fan pushes, positive-fan pops, and positive-fan
empty-stack failure. Both APP children inherit the same current context, as
the executable reader does. The predicate can unfold physical sharing and
finite revisits; it does not cover an infinite traversal or arbitrary other
transparent tags.

At a leaf returning to the copied outer binder, the only additional stack
condition is `ctx requestKey = b :: tail`. Retained-binder leaves do not need
this condition. No successful complete read, precomputed de Bruijn index,
new wiring, new key annotation, or new/old index equality is a premise.
The new wiring follows from the native installer; the new retained keys
follow from `NativeRetainedFanNames.labelKey_survives`. Both keys are actual
`labelKey` values, including its `none` case. Neither the generic theorem nor
the key-stability lemma silently assumes successful key decoding.

The old entrance fan and the new body front both push the actual request key
and selected bit. Thus corresponding body cursors start with identical
contexts. All retained fan transitions are synchronized. At a copied-binder
leaf only the new side pops the currently selected bit; the binder terminates
the read, so no equality of returned contexts is required. The existing
`NativeRelationalRead.Alignment` supplies recursive read transfer.

The certificate depends on the incoming context. Its availability for one
context does not imply availability for all contexts. The old ordinary-tree
theorem permitting independent incoming contexts remains unchanged; the new
fan theorem does not replace that stronger parameter range.

## Protected markers and same-key cancellation

`NativeLamFanStack.Protected` records a selected bit below an explicit newer
prefix and above an older tail. Other-key push/update preserves it. Same-key
push extends the prefix, and a same-key pop preserves protection while the
prefix is nonempty. `Body.same_key_pair` incorporates an actual old
negative/positive fan pair with equal actual keys and restores the full
context; this key may itself be the copy request key.

The main `Body` predicate only checks the selected head at copied-binder
leaves. It does **not** assert that the original bit has never been consumed;
a path may consume and re-establish that value. `marker_consumed` and
`empty_vs_marker` show why unconditionally ignoring one additional request
bit is false for the executable positive-fan action. The latter is a local
stack-action counterexample, not a whole-net LAM-copy counterexample.

## Actual compiled witness

`NativeLamFanBodyWitness` compiles the closed source
`((λh. h h) (λx. x x))`, performs the real β step `(LAM 2, APP 1)`, then the
real copy `(LAM 5, DUP− 4)`. The shared application 6 and internal fan 7
survive; the new binder/body fronts are 10 and 11. The actual request key is
`input (site [fn] (fork []))`; the internal key is
`input (site [arg] (fork []))`. They are present and distinct, as proved by
kernel computation from retained source/history decoding.

For either copied branch and every incoming context, `body_certificate`
builds both actual fan paths. `branch_equiv` consumes the generic theorem
for every qualified common environment. `reads_at_exact_fuels` computes the
old/new complete `λx. x x` read at fuel 5/6, and `restored_read` also derives
new success from old success via the generic theorem.

`wrong_request_head` uses the actual old/new nets at the retained fan's
principal exit: with request head `!b`, the old outer binder reads index 0,
but the new binder front selects the other copied owner, absent from the
chosen singleton environment. This is a deliberately supplied local cursor
and stack, not a claim that the complete branch-entry traversal reaches it.

## Verification boundary

The candidate is checked with fixed Lean 4.24.0 and warnings as errors,
compiling only the four new modules directly against the existing lightweight
cache. A separate import harness checks all new public theorems and rejects
any transitive axiom other than `propext`, `Classical.choice`, or `Quot.sound`.
Commands, outputs, source hashes and commit/tree binding are delivered beside
the patch. Existing dependency caches are reused through symbolic links;
they are not copied or rebuilt. No Lake target build, default audit, old
heavy-module rebuild, or full-library verification is claimed for this round.
No automatic extraction of a `Body` certificate for arbitrary compiled terms
or arbitrary reachable states is proved.
