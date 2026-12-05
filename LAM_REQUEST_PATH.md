# Actual request paths: a binder-return theorem and a reachable counterexample

An arbitrary successful root read need not avoid revisiting an active
LAM-copy request. The new modules separate the valid binder-return theorem
from that stronger, false assertion.

## General interface derived from actual reader steps

`NativeLamReadTrace.Trace` records finite recursive descent through the
executable reader. Follow hops preserve the environment; an abstraction
conses its actual physical owner; either application child receives the same
layer-returned context. Its owner word is in final environment order, and
`Trace.environment` proves `final.env = owners ++ initial.env`. This equation
is derived, not supplied as an environment correspondence.

`Trace.readable` proves that each actual recursive descendant of a successful
read has some finite successful read; it does not claim the descendant reads
the same term as its ancestor. It includes both application branches and
arbitrary finite transparent follow paths.

The positions/count bridge then gives a no-freshness-premise equivalence:

```
positions (owners ++ owner :: env) owner = [i]
  iff owner ∉ owners and owner ∉ env and i = owners.length.
```

Thus, if the initial environment already has the selected owner and the
terminal layer successfully reads that SAME binder, the actual abstraction
word cannot contain the owner again. Repetitions of other owners are allowed.
Starting complete read success supplies terminal read success automatically.

`NativeLamRequestGeometry` proves the physical connection needed to turn this
lexical fact into request avoidance. Any actual recursive step inspecting
the active negative request must follow its principal; the actual active
principal wire then exposes the old lambda owner. Invalid slots have no
recursive child, so a separate negative-entry or port-polarity premise is
unnecessary. Well-formedness is retained to justify actual mate/label lookup.

`NativeLamRequestNoRevisit.request_avoiding_of_readable_terminal` combines these
facts. It constructs the existing request-avoiding `NativeLamNonfrontPath.Path`
from an unrestricted actual Trace, initial environment, starting read success,
and a terminal view of the same binder. It assumes neither per-step request
exclusion, owner freshness, precomputed positions, nor a decoder flag.

`selected_at_binder` then uses actual compiled reachability and a real public
`fork = some (q,false)` record. It proves that a successful old-body trace to
the copied binder retains the entire request stack `b :: incomingTail`.
The initial push is the actual branch/body entrance convention. No Body or
Shape certificate, per-fan key inequality, no-revisit premise or terminal
selected-head condition is assumed. This is a success-directed binder-layer
interface; it is not a complete arbitrary-body two-sided simulation.

`NativeLamRequestReturnWitness` instantiates the general interface on the
actual δδ body: an application-function child followed by the internal
negative fan. Fuel3 body success and the actual terminal binder suffice to
derive request avoidance and the selected head, for every branch and input
context. It uses neither Shape nor the earlier manual key-separation proof.

## Real reachable failure of unconditional request avoidance

`NativeLamRequestRevisitWitness` starts from the existing closed compiler
source `((λh. h h) (λu. λv. u))`. The three actual firings are β(2,1),
LAM-copy(5,4), then β(8,3). The resulting graph has active LAM6 × DUP−11.
The request's real retained record decodes the actual source-derived key
`input (site [fn] (fork []))` with `front=true`; retained positive fan10 has
the same actual key. No test annotation assignment is supplied.

The real boundary path enters request11 at auxiliary1, reads lambda6,
passes through fan10, reads lambda9, enters the SAME request11 at auxiliary2,
then reads lambda6 again and ends at binder9. Public Trace certificates
connect these actual moves. For every incoming context, boundary fuel9
reads `λ.λ.λ.1`; internal socket0:0 takes fuel8. The final environment is
[6,9,6], with positions6=[0,2] and positions9=[1]. Thus repeated owner6 and
request11 coexist with complete successful readback because the terminal
variable queries owner9, not owner6.

This is a real finite compiled prefix and a successful complete root read,
not an unrelated local cursor or random enumeration. The target LAM6 ×
DUP−11 event is active but is not executed in this witness. The example
refutes unconditional request avoidance and global physical-owner uniqueness;
it does NOT refute a non-front-only avoidance claim and does NOT prove that
a subsequent LAM-copy fails to preserve semantics.

## Boundary for further layer semantics

The proved interface discharges the selected stack condition at a successful
return to the copied binder under non-front history. Arbitrary-body global
Shape extraction remains unproved. A path ending at a different binder cannot
use this no-revisit argument, as the actual counterexample demonstrates.
For front=true, static exclusion of same-key consumers is impossible in
general: actual propagated positive and negative fronts share the key and
can consume/re-establish branch bits along the read.

Further general alignment needs to track the dynamic selected branch for
individual lexical frames and compare exact binder positions, permitting
multiple visits to one physical owner. The existing relational reader
interface already permits separate environments/stacks and such a relation;
this delivery does not supply the missing general frame relation or an
unrestricted whole-root LAM-copy preservation theorem.

## Validation

The independent candidate is based on the frozen public-integration source
c4079c74a4463885ebacbacbd5c4f08684ec1cba. Only new small modules and this
scope document are added. Fixed Lean4.24.0, warnings-as-errors direct source
checks and a separate strict transitive-axiom audit are recorded in the
accompanying report. Existing compatible dependency caches are linked,
not copied or rebuilt. No full-library or default Lake workflow is claimed.
