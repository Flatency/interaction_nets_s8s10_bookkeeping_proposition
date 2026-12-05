# Actual lineage and outstanding branch loans

An actual APP producer followed by finitely many LAM-copy firings can
justify a no-overlap corridor without a whole Tree, Check, target read, or
final-head condition. Each LAM firing must consume the previous terminal
negative body front. This is the explicit history subclass in
`NativeAppLamAncestry.Chain`; it does not admit arbitrary intervening firings.

The APP branch and result-front tags protect its entrance. Every entered
lambda already has a unique principal mate, so it cannot simultaneously
be the next active lambda at the terminal request. `Corridor.copy` therefore
preserves all previous spine lambdas automatically and appends the selected
new lambda. The caller supplies no per-lambda survival guards. Actual
producer records also derive the terminal/result key equality; physical
installer branches separately establish the same bit b.

`Spine.next` classifies each executable layer: either lambda/idle with the
remaining spine as its child, or the terminal negative auxiliary/push b.
Thus the selected APP.arg / lambda.body route has no additional positive
pop before that return. With a current actual result-principal entrance and
its executable head b, `restoring_events` derives exactly

    pop :: idle :: replicate numberOfLamCopies idle ++ [push b]

and restores the complete incoming context. The entrance/head are local
inputs; they are not inferred for an arbitrary root. The theorem excludes
APP.fn and newly generated positive binder-front paths. Each LAM-copy still
creates such a positive front, so this is not a whole-net no-pop theorem.
`NativeLamLineageWitness` instantiates a nonempty f2/f3 lineage from the
existing complex closed source, without introducing or searching a new term.

For that fixture's later s5 graph, `NativeLamPendingFrontWord` proves every
actual body descent (either APP child, any early stop) has a word prefix of

    [pop, idle, idle, push b, pop, idle, push b]

The first return must occur before the second pop; at most one loan is
outstanding at every prefix. The body starts with b on its request stack.
The earlier root entry push is not included in this body word. The exact
stack placement is either the original b::tail or the exposed tail.

For genuinely multiple outstanding loans, `NativeLamPendingLoans` supplies
an explicit relative-stack interface. Loans record positive-front IDs and
branch bits in pop order. The virtual selected stack is

    loans.map bit ++ executableStack

A real nonstuck positive layer derives its bit and cursor before appending
the loan. A matching negative auxiliary releases the last loan. The
finite Prefix algebra preserves this virtual stack, with fixed copied
frames and no arbitrary same-key request push. Retained frames have a
separate safe extension lemma. This algebra does not prove that arbitrary
actual histories belong to Prefix or that a returning producer matches a
loan; those facts still need physical lineage evidence.

LIFO is sufficient but is not forced by bit-stack equality: releasing an
older loan gives the same virtual stack exactly when the returned bit and
all bypassed younger bits equal that older bit. Different physical front
IDs may therefore commute algebraically when their bits coincide. This
statement alone is not a reachable graph counterexample.

`NativeLamPendingOverlapWitness` gives a narrowly scoped native-reference
obstruction using the same closed source and its existing s5 state. An
explicit alternative oracle selects COMM at the active 25/21 pair; six
actual RefFire steps establish the resulting net. Its target 6/13 remains
active and the relevant fronts retain the actual front=true key. A body
entered with b::c::tail has a real intermediate word [pop,idle,idle,pop]
before either return, then the complete descent returns b before c and
ends with c::b::tail. Equal b/c still permit this selected complete body
read; unequal bits make its inner function sibling fail at every fuel.

The boundary descent explicitly starts with a preloaded older q bit c.
This is not a claim that a standard empty-stack root generates c. No
public-rule certificate for this COMM, complete-root success, or LAM-copy
semantic counterexample is supplied. It refutes only a no-overlap inference
from unrestricted native-reference reachability and such local contexts;
it does not refute a properly restricted public/whole-success invariant.

Still open: extracting these corridors or a suitable ordered-loan relation
from arbitrary admissible front=true histories, including interleaved
positive/binder excursions and new request pushes/copy frames while loans
remain open. Those new pushes need the missing bits' positions relative
to the executable stack, not only a borrowed prefix. No general root
preservation result or public-policy counterexample is asserted here.

Verification uses fixed Lean 4.24.0 for only the new modules, public theorem
existence and transitive-axiom checks, and small independent consumer tests.
The 226 earlier dependency artifacts are reused only with matching source
blobs and artifact hashes. No old heavy target, full-library build, or
default audit is run or claimed.
