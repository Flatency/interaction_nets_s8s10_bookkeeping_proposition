# Pending branch frames on actual producer paths

The front=true request key need not remain at the head of the executable
stack at every old-reader point. A selected APP producer auxiliary can carry
the branch while its positive front has temporarily popped that bit.

`NativeLamPendingFrame.Pending f q frames b ctx` means that virtually
restoring the actual branch bit b would recover `Tracked f q frames`.
It stores neither a reader result nor a variable-leaf head check. The
corresponding physical producer progress must identify b; key equality alone
does not identify a branch.

`NativeLamProducerPending` derives intermediate pop, APP, optional retained
lambda, and matching push layers from actual APP / APP-then-LAM firings of a
closed compiled source. Existing retained producer records supply the common
key; installer branch wires supply the common b. These local progress
interfaces still take an entry head and Tracked state as inputs; they do
not derive those inputs from arbitrary source reachability. The APP function child is
allowed to terminate at a retained binder while the marker remains pending.
Only the argument corridor is asserted to restore it. History extensions
must avoid the stated selected owners and entry endpoint. The optional
retained-lambda owner guard follows automatically if the tracked old owner
was resident before the APP producer.

`NativeLamRestoringTree.Tree` is a finite old-only structural class: ordinary
lambda/application trees close the leaves; APP and APP-then-LAM blocks expose
actual old-reader layers (supplied here by producer history), cover the
function subtree with uniform `OnlyRetainedBinders` for every branch, fuel
and context, and continue recursively from the restored argument exit.
That function-side condition is stronger than checking only the currently
successful function read. The macro key is fixed to the actual target request key.
`body_forward` establishes the initial tracked frame from the actual request
push and derives the complete dynamic Check from the old successful body
read. It assumes neither a final copied-leaf head, Choice, full Check, Marked
word, nor a target path/read. This is a selected body-frontier theorem with
valid outer lexical frames, not unrestricted public-root preservation.

The real source delta (lambda u. lambda v. u (lambda w. w v)) has two such
same-key pop/return corridors. Its five-step prefix consists of beta, LAM,
APP, LAM, APP firings, followed by the pending LAM6 x DUP-13 copy. No
DUP x DUP ANN/COMM decision is used by that prefix. The actual producer
records decode all five live fronts with the same front=true key.
`NativeLamPendingFrontWitness` describes all three leaf classes for each
outer branch: two retained-binder leaves leave the request stack at its
incoming value; the copied-binder leaf restores the branch selected by its
lexical frame. A reachable intermediate point with an empty incoming stack
falsifies the proposed everywhere-Tracked invariant, while the previously
proved complete old and new root reads both succeed.

`NativeLamPendingFrontClosure` independently proves a ten-state invariant
for every actual child descent from either real body branch, including both
application children and the added lambda environment. Every query of copied
binder 6 must reach the restored terminal at port 24:0, with the expected
branch head and binder index 1 in the actual old environment and the
specified valid paired new lexical frames. The closure does not construct
a new-net BodyReach path. This conclusion is obtained from actual old
successor closure, not by assuming the desired terminal state.

`NativeLamPendingTreeWitness` constructs the finite producer Tree for the
same actual source from the APP/LAM birth records and the intervening
survival step. It derives each body Check with the generic tree theorem,
then assembles the public-root prefix and invokes the existing dynamic
boundary transfer. Its new complete-root success therefore follows from
the actual old root read and this new structural proof. It does not reuse
the previous marked-leaf Check or previous root-transfer theorem.

These results do not prove that an arbitrary reachable front=true
read tree decomposes into these producer corridors. In particular, the
single pending-bit relation does not yet cover an arbitrary second same-key
pop before the first return, unrelated interleaved producers, or a copied
lambda replacing what this interface classifies as a retained owner. Such
cases need a relation between the ordered outstanding producer cursors and
the dynamic lexical frames. No global counterexample to LAM-copy semantics
is claimed.

Validation uses the fixed Lean 4.24.0 executable, direct compilation of only
the new modules, and a declaration-existence / transitive-axiom audit.
Existing lightweight dependency artifacts are reused only with matching
source blobs and artifact hashes. Full-library, Lake heavy targets, and the
default audit are not run or claimed here.
