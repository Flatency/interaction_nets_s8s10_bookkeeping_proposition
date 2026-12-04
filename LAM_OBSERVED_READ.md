# Non-front LAM-copy: transfer the actual successful old read tree

`NativeLamObservedCheck.forward_checked` proves one-way preservation at an
actual exterior copy-branch entrance. The pre-state is reached by a real
`RefStep` run from a closed compiled source; `RefFire` supplies the actual
LAM-copy post-state. The old request's retained producer record must decode
to `(q, false)`.

Given successful old `rawRead ... fuel env ctx root = some term`, the result
is `∃ newFuel, rawRead post ... newFuel env ctx root = some term` for the same
entry, complete term, outer environment and initial stack. Fuel may change.
The outer environment's owners must be residents of the old net. Allocation
then proves freshness of the new copied owner; old-owner freshness is not a
premise and is derived locally if its binder is actually read.

The remaining lexical condition is `Avoid old oldOwner (fuel-2) bodyPoint`.
The exterior request fan and old lambda consume exactly the first two old
layers. `Avoid` inspects the actual remaining finite old read tree and
forbids another abstraction of the same old physical owner. It follows the
one endpoint returned by a transparent step (including a positive fan's
actual stack-selected endpoint) and both children of an application.
Success and `Avoid` are tied to the same remaining fuel: a fuel-zero check
alone says nothing about further paths.

This replaces the earlier `NativeLamNonfrontBody.Shape` requirement. There
is no certificate for an unselected positive-fan successor, no global
finite geometric shape, no per-fan key-inequality premise, no supplied
selected request bit at binder leaves, and no target-read premise. All
retained native tags, including transparent force tags, use actual retained
keys and installed wires. `NativeLamObservedRead.forward_of_success` exposes
the trace-based `NoReentry` condition instead of the finite check.

At a copied-binder leaf, successful old reading gives its singleton lexical
position. `NativeLamRequestNoRevisit.selected_at_binder` derives request
avoidance on that actual path and uses non-front producer-key isolation to
recover the selected request bit. The real installed binder front selects
the new owner, whose lexical position is then equal. The general reader
recursion is reused from `NativeRelationalRead.forward`.

The deterministic positive-fan witness uses the closed source
`(λh. h h) (λx. (λg. g g) (λz. z x))`. After the outer beta, inner beta and
inner LAM-copy, the pending outer request remains non-front. Reading its
body visits a retained positive fan with a real `front=true` inner key.
At each visit only the selected successor is read. In that local environment, the
other physical successor has no matching binder and its read fails at every fuel.
The two application children select different successors in their respective
environments; neither visit checks its unselected successor.
This demonstrates why checking that unselected successor is unnecessary;
it does not claim the old geometry-only `Shape` itself fails for this graph.

This is not arbitrary whole-root or contextual preservation. The entrance
must be an exterior wire to a selected request auxiliary port. `NoReentry`
(or its finite `Avoid` form) remains an additional lexical restriction; it
has not been derived for every reachable successful read. The non-front
request premise remains. The earlier actual `front=true` revisit witness
refutes a naive universal no-revisit claim, not semantic preservation of
that subsequent copy; it does not independently prove either premise here
necessary.

New modules are checked with pinned Lean 4.24.0 and exact existing lightweight
dependency artifacts. No old heavy dependency, Lake target, whole library,
or default repository audit is run by this change's validation. The
accompanying delivery report records all new-module and transitive-axiom
checks, exact commit/tree, and dependency-cache boundaries.
