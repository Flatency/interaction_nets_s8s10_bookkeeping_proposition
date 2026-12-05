# The actual delta-K front-copy step preserves this keyed read

The pending event in `NativeLamRequestRevisitWitness` has now been executed:
LAM6 × DUP−11 contracts to the actual state `NativeLamFrontCopyWitness.s4`.
The same `NativeBalancedFanRead.rawRead`, using `NativeRetainedFanNames.labelKey`
of each actual state, reads the public source boundary `pin 0` as
`λ.λ.λ.1` both before and after the event.

`NativeLamFrontCopyProfile.old_profile` and `new_profile` prove the complete
fuel profiles for every incoming context: both reads equal
`if 9 ≤ fuel then some value else none`. This is a proof for every natural
fuel, not a finite search. The internal root `port 0 0` succeeds at fuel 8;
the public boundary includes one ordinary demand-wrapper layer.

The pre-state request 11 is genuinely decoded as front=true. After the
step, the retained positive fan 10 and new fronts 14/15 all have the same
actual producer key and true flag. Neither arbitrary test keys nor a
different reader are substituted. In each selected branch the old request
push occurs before the old lambda; the new body-front push occurs after
its new copied lambda. The retained positive fan then pops exactly that
bit and restores the incoming context.

`NativeLamFrontCopyAlignment.alignment` constructs actual finite transparent
corridors between these syntax-layer pairs:

| Dynamic lambda depth | Old owner | New owner |
| --- | --- | --- |
| 1 | 6 | 12 |
| 2 | 9 | 9 |
| 3 | 6 | 13 |

The terminal environments are `[6,9,6]` and `[13,9,12]`; both query owner 9
at exact index 1. Actual `Trace` proofs produce these words. The paired
frames `[(6,13),(9,9),(6,12)]` preserve membership for the terminal query,
without requiring a static owner renaming; no such renaming can map these
two complete owner words. `NativeLamFramePositions` reuses the existing
per-frame environment interface to state this query-specific condition.

The resulting `boundary_iff_readable` holds for every common outer
environment, initial context and requested term in this fixed instance.
It does not assert that every outer environment succeeds: adding owner 9
to that environment makes the final lookup ambiguous on both sides. The
source-root result above uses the actual empty outer environment.

`NativeLamNonfanReplay` proves the identical three-step prefix and fourth
event for every oracle, keeping full states and frames unchanged. The fixed
events are β(2,1), LAM-copy(5,4), β(8,3), LAM-copy(6,11); all have
`action.pairing = none`. Thus there is no ANN/COMM answer or report to
justify. The compile placement remains fixed; it is distinct from the
oracle. The producer decoder's front=true flag is also distinct from an
oracle answer.

The current public `SourceTableSemantics.Fires` definition requires a report
only when `pairing = some bit`, so its report clause is vacuous on these
events. The new `report_free` proves the corresponding generic logical
obligation without importing or redefining that public relation. The
actual `Fires` instantiation has not been Lean-checked in this delivery:
its available cached transitive sources did not match the current profile.
No incompatible cache or separately recreated relation was used in its place.

This example permits genuine repeated physical-owner visits while preserving
keyed readback. It is not a counterexample to stepwise preservation, and does
not prove a general front=true theorem. The previous fixed-single-frame
relation cannot simply discard NoReentry: future generalization needs a
stack of actual dynamic frame pairs, matching transparent corridors, and
query-specific terminal membership correspondence. Those obligations must
be derived from real geometry/history; the frame-interface lemma alone
assumes their membership condition and does not establish it for arbitrary
reachable graphs. The instance above establishes them for its actual path.

Validation uses pinned Lean 4.24.0, new-source checks, and strict transitive
axiom audits. Existing dependencies are reused only where source profiles
match. No old heavy dependency, default audit, Lake target or full library
has been rebuilt; see the delivery report for commands and exact scope.
