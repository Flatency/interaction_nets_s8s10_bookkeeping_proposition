# Shared beta with scoped operand witnesses

For each selected variable use in the old finite body, the semantic
certificate reads the old APP argument at the **actual arriving stack**
and in the lexical scope `locals ++ Γ`. It must yield the original
argument renamed by `locals.length`, and its physical itinerary must
avoid the retired pair. Each cut can use its own finite fuel. The
installation proof transports that old read along the real binder/argument
splice; it does not assume the successor graph reads.

The former exact-itinerary proof remains a sufficient provider.
A non-cut return through APP.result is ruled out by a separate size
test: all successful reads of the body at the reentry stack have size
strictly below the encountered subterm. An independent old body read
with size at least the original body is enough for a contradiction.
Both checks refer to old paths.

`NativeKeyedScopedBeta.root_develop` visits the selected **outermost**
APP occurrences of the actual finite old root read, then derives the
exact counted source development and the installed keyed read.
`NativeKeyedScopedPublicBeta.certificate` connects this result to an
original public firing and extends the semantic root certificate.

The compiled copied-operand regression uses direct old reads at all
four actual substitution sites, with no compatibility or successor-read
premise. It retains the two logical contractions of one physical beta.
A separate seven-node, well-formed local regression changes the fan
itinerary to a different retained identity copy and derives the beta
result even though the old compatibility test fails. That second
fixture uses a supplied key and stack, not compiled public provenance.
Neither regression proves that arbitrary mixed histories supply scoped
witnesses, or closes task ②.

Audit manifest: `profiles/scoped-beta.json`.

## Separate physical alignment from scope insertion

`NativeKeyedScopedAlignment.insert_scope` uses the existing relational
reader with the unextended caller scope on both sides. It permits
different physical hops and matching abstractions with distinct owner
numbers. After alignment, lexical insertion uses the owner queries on
the **target** path, not the source path. This avoids duplicating the
relational reader induction with a renaming index. Wire safety is
likewise a requirement on the target route only.

`NativeKeyedInsertedScopeRegression.public_certificate` applies this to
a compiled term obtained by placing both uses below a retained binder:
`λh.(λx.(h x) x)(λz.(λu.λw.u u) z)`. Both reachable caller copies read
the open operand at index zero; the actual four substitution sites
require index one in their extra scope. The whole public prefix is
proved without pairing reports. The scoped old cut read is derived by
alignment and target-owner exclusion, not evaluated as the expected
result. This fixture does not require divergent physical itineraries
between the argument and its substitution. The separate local alternate
path regression still carries no compiled reachability claim.

## The operand wire-safety check is a zero count

For a successful read from APP.argument, with the active LAM absent
from the caller scope, `ReadSafe` is equivalent to a zero selected-APP
count. No successful path can first enter the retired LAM through a
different function port or bind it while it is absent from the scope.
The only remaining obstruction is a return to APP.result.

If that return does occur, every successful old argument read at its
arriving stack is strictly smaller than the original operand,
independently of fuel and lexical environment. Accordingly a size
lower bound only at these actual return contexts suffices to prove
safety; no uniform empty-stack read is needed.

The inserted-scope regression now gets operand safety from the zero
count, computed from the actual fan hop and binder rather than a
specialized copied-operand safety proof. This does not establish zero
counts or suitable size bounds on all mixed histories.

## Exact marked source script

The selected frontier now provides source addresses as well as a count.
Lambda and application visits extend the syntax path; transparent hops
change only the physical cursor and its context. The list is prefix-free,
and each member has a corresponding visit to the selected physical APP's
result socket with an actual arriving context. Two successful reads of
the same cursor and context give the same script, even with different
fuel or lexical environments.

The same retained-exterior induction carries either the old counted
result or replay on a marked source tree. At each selected occurrence
the scoped substitution theorem identifies the contraction at the
current subtree root. Consequently marked replay uses precisely those
addresses, without a separate search for a beta path. The public
adapter appends them to an existing legal marked history whose
erasure agrees with the old keyed observation.

In the inserted-scope example one physical APP yields two distinct
addresses. Both current syntax occurrences have the same original
input address as the physical APP producer, while the compiled
public step supplies the actual post-read. This origin equality is
proved for the fixture, not for arbitrary mixed histories. The generic
theorem still assumes scoped site witnesses and old observation agreement;
it does not establish the residual extension in obligation ②.

## Fixed-graph identity of a selected visit

A raw reader child cursor consists of its physical endpoint and its
**full** keyed stack context. On one regular graph, the child's slot
recovers the old inspection slot, including undoing an actual fan push
or pop. The reverse mate then gives the unique predecessor.
A pin is never a child. Consequently two pin-rooted routes to the same
cursor agree on their depth, syntax address, and lambda frames, and a
nonempty rooted route cannot return to the same full cursor. This is
not termination: the contexts need not remain bounded.

In particular, two different syntax addresses selected at the same
physical APP must differ in at least one keyed stack. The compiled
affine-scope regression exhibits the same selected endpoint at both
addresses. None of these statements identifies visits across a native
rewrite, replaces full contexts with finite fields, or proves the old
scoped site witnesses. The inverse is proof-side only.

Target: `S8S10.NativeKeyedCursorInverseRegression`;
audit manifest: `profiles/keyed-cursor-inverse.json`.

### Locating the separating branch

Follow two different visits to one selected APP backwards along their
common physical socket suffix. The first different predecessor is
necessarily at a negative fan principal: its two proof-side stack heads
choose the two actual auxiliary wires. The common suffix's stack effect
on that fan's key is a guarded prefix map `(u, [])`. Its output prefix is
empty because the two next heads differ. Thus the first different bit
at that key in the original visit contexts is at offset `u.length`.

In the compiled affine example, the difference is immediate at the
principal of owner 15, with the two wires ending at the body sockets of
owners 12 and 13. The key is the input fork for the binder at
`[.body, .fn]`, and the first different bit is at depth zero. This
identifies the separating *physical* branch in a fixed graph; it does
not yet transport that branch or its meaning across a rewrite.

## Observation transport across a same-key ANN

For an actual ANN with equal contact keys, the skipped two- or
four-hop corridors restore the entire arriving stack *before* the
kept layer inspects it. This stronger local condition transfers any
finite first observation in both directions. The selected branch
address, ordered physical lambda frame owners, and full arriving
context are identical. Neither side needs a successful whole read.

For a surviving eager APP, the observation is identified by
inspecting its result socket, not by the reader's entering socket.
The crossed fixture selects APP 3 from a retired positive auxiliary
before the splice and directly from the root pin afterwards. It is a
well-formed native fixture and does not assert compiler reachability.

This does not infer ANN permission from equal keys, transport the
identity of the first backwards separating fan, or cover COMM,
lambda copy, or beta substitution. All stacks and paths here are
proof objects; there is no change to the physical rules.

Target: `S8S10.NativeAnnSelectedAtRegression`;
audit manifest: `profiles/ann-selected-at.json`.

## Logical cut transport across administrative demand steps

A finite root route can stop at an actual non-unary socket without
requiring the rest of the read to succeed. The demand-skeleton
simulation moves this cut to the corresponding logical socket. It
preserves the syntax address and full arriving stack and maps the list
of opened lambda owners, including a fresh physical owner after
LAM × FRC.

In the compiled all-LAPP identity application, the first NF demand
activates the LAPP. Logical result slot 2 is the old LAPP principal
(physical slot 0), but the new APP result (physical slot 2). The
regression derives the new visit via that paired socket, not by
equating physical coordinates or running a complete read.

Across a finite administrative segment, the single-step relative
owner maps compose on the live paired sockets. Each step is seeded
from that step's physical graph, so this proof does not decode fresh
administrative outputs with the duplication-only origin decoder or
assume global names for an earlier mixed history. It transports a
known observation; it does not establish its agreement with an
arbitrary marked source occurrence across copy or beta.

Target: `S8S10.NativeKeyedAdminVisitRegression`;
audit manifest: `profiles/keyed-admin-visits.json`.

## The cut guard for eager APP copying

Eager `DUP+ × APP` moves a pop from the old function child to the new
result front. The result entrance reaches the chosen fresh APP only
when the old key stack has the corresponding head bit. The old
APP sees the stack before the pop; the fresh APP sees the popped
stack. After the respective child seams the function keeps that
popped stack and the negative argument front restores the original
stack. These proofs are on the actual wires and do not require
either child to finish reading.

The guard cannot be discarded on all well-formed nets. The hand-wired
regression reads an old APP and its identity argument with empty
context, but neither copied APP is reachable by a partial visit after
the rewrite from that same context. This obstruction is not claimed
compiler-reachable. In the existing compiled APP-copy regression,
two root syntax addresses reach old APP 7 with opposite head bits
supplied by their lambda body front. They reach new result owners 12
and 13 respectively, both without that bit and with their original
syntax addresses and physical lambda frames.

This proves the local guard and the child seams, not its availability
at every old encounter under arbitrary mixed histories. It adds no
runtime check.

Target: `S8S10.NativeKeyedAppCopyVisitRegression`;
audit manifest: `profiles/keyed-app-copy-visits.json`.

## A lambda copy can resolve a repeated-owner lookup

Valid dynamic frames partition the old lambda's lexical positions
between its two allocated physical owners. No retained frame can
contribute to either list, and no index is in both lists. If the old
query has a unique index, the actual installed binder corridor reads
that index exactly when its branch selects the right frame; the
other branch finds no owner. This is an exact local condition, not
an invariant that every compiled route satisfies.

The reverse implication for readability cannot hold on arbitrary
well-formed native graphs. A hand-wired instance of the repeated
owner pattern visits the copied lambda, a retained lambda, and the
copied lambda again. The final old binder is ambiguous at indices
0 and 2, so no reader fuel suffices. The actual copy allocates distinct
owners for those visits. A retained fan then supplies the branch;
the new root reads index 2 in the false variant and index 0 in the
true variant. This uses a proof-side unit key and is not asserted
compiler-reachable or a counterexample to the public contract. The
compiled deltaK example instead queries the retained middle binder.

Target: `S8S10.NativeLamBinderPartitionRegression`;
audit manifest: `profiles/keyed-lam-binder-partition.json`.
