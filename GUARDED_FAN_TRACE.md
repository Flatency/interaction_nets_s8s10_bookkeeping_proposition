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
