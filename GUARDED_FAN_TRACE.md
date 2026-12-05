# Guarded stack effects for actual reader paths

A fixed path's one-key summary is either empty-domain or a canonical
prefix replacement `required ++ tail ↦ emitted ++ tail`. Matching the
produced prefix against the next required prefix composes the effects
without forgetting the accepted domain. For example, following a pop
on branch b and then pushing b preserves precisely the inputs with that
head; it is not an unguarded wire.

`NativeGuardedFanTrace.summarize_path` lifts the existing physical event
trace to guarded operations, and `pop_socket` relates a concrete pop
guard to the physical auxiliary it selects. Summaries can be composed
at boundaries of a fixed itinerary; it is not sound to union
independently chosen itineraries for different keys.

The separate `move_append`, `path_append` and `read_append` lemmas replay
a successful physical layer, path or complete tree after simultaneously
appending arbitrary older tails to all key stacks. The exact same ports,
lambda owners, branch choices and, for a complete tree, fuel and read
value work on the same graph. They do not characterize an old stuck
layer, rewrite an itinerary on a new graph, or prove residual progress.
These are proof-side summaries; no runtime bookkeeping or cost claim
is made.

Audit manifest: `profiles/guarded-fan-trace.json`.

## Copied-binder head and corridor refinement

`GuardedStack.restrict` intersects a path's admitted inputs with a known
entry prefix without changing any admitted output. `forcesHead_spec`
checks the resulting output head exactly, including the empty-domain
case. `shortest_failure` exposes an abstract counterinput when a nonempty
summary fails the check; this is not a compiled reachability result.
`included_iff` allows a replacement corridor to admit more inputs if
both old borders extend the corresponding new borders by the same tail.

`NativeGuardedBinderLeaf.leaf_check` applies the head-only test to a
witnessed scoped read. A guarded word must erase to the actual path
events and be admitted at the actual entry. Lexical uniqueness follows
from the existing successful old read. `installed_leaf` then constructs
the selected target binder layer using actual lambda-copy routing and
valid frame pairs. It derives the old binder wire from the actual read. Neither full-stack restoration at this leaf nor a
successful new read is a premise. Other parts of a read can still need
full context agreement. The complete-tree dynamic check and universal
residual progress are not established here.

### Exact entrance prefix at a selected shared beta

`StackTail.require` classifies equality of two demanded prefixes
after replacing an actual normalized path prefix. If both explicit
prefixes end together (or exhaust the demand), no older bits are
required. A disagreement before either end rejects the path. If one
ends first, the older tail must begin with the demanded part of the
other prefix's remaining periodic word. This is an exact same-itinerary
test, not a test for equality of terms under different itineraries.

`NativeKeyedCutPrefix.Requirements.sites` applies this at actual
substitution and APP.result reentry sites. It checks the keyed operand's
retired-wire safety once at the original entry and transfers it to
compatible cuts; lexical exclusion uses the same original query list.
`frontier` scopes those requirements to the original finite keyed root
read. No successor read is assumed. The copied-operand regression uses
the new interface at both actual occurrences, via the already known
producer-separated case. It does not exhibit a reachable nonempty
periodic guard. General derivation of the entrance prefix and lexical
exclusion from compiled histories remains open.

Audit manifest: `profiles/keyed-cut-prefix.json`.
