# front=false COMM with excluded downstream consumers

`NativeCommCopiedDomain.root_equiv_no_consumers` proves equality of finite
keyed root-readback results across an actual COMM, under these hypotheses:

- The old net is well formed with root boundary `[.neg]`.
- Actual old producer records recover distinct keys `p` and `q`, and the
  negative request has `front=false`.
- Every retained old positive fan has a public key outside
  `{q, copy p false q, copy p true q}` (`NoRetainedConsumers`).

The initial context is arbitrary. Negative fans may write any of the excluded
keys. Contexts agree only outside this family; `positive_outside` proves that
`p` is not excluded. Actual COMM routing and key installation give the local
crossing, and strong induction on the remaining `p` stack handles arbitrary
auxiliary matching and feedback. There is no fixed hop bound. The resulting
proof instantiates `NativeRelationalRead.Alignment`.

A more local `ClosedDomain` interface permits support exclusion only on the
relevant entrances, provided actual retained-reader children and selected
COMM exits remain in that domain. `domain_of_no_consumers` derives this
closure for all valid negative entrances from the graph-local condition above.
Neither interface assumes equality of eventual readback results.

`NativeCommCopiedLocal` also proves the ordered-word local crossing: the
old q prefix and the row projections of its copied keys are updated by the
same `(i,j)::H`. Its actual installed keys are `copy p i q` on rows and `p`
on columns. This local result does not establish ordered downstream consumption.

## Compiled ten-step regression

`NativeCommCopiedRepeated` uses the verified eight-step `RepeatedTrace`
canonical prefix, then an actual ANN at `(32,33)` and COMM at `(28,15)`.
It proves ten-step reachability from that compiled initial net under an
explicit oracle which returns true exactly at `(32,33)`. This oracle is
specified test data, not a theorem that a public pairing rule selects it.
No Lineage reader or Lineage-to-public-observation equivalence is used.

The actual recovered keys at 28 and 15 are distinct, with negative front=false.
The only retained positive fan is 20, whose key is p, establishing support
exclusion. Installed nodes 38/39 have copied q keys; 40/41 have p. The checked
old keyed read at fuel 100 is

```text
lambda h. h ((lambda x. x x) I) ((lambda x. x x) I)
```

The generic preservation theorem yields the same finite read after the COMM.
The regression does not assert an exact post-step fuel or a trace visiting
both rows.

## Scope and verification

Support exclusion is a sufficient condition, not proved for every compiled
state. Arbitrary downstream positive consumers of q or its copied keys remain
outside this theorem; the general ordered-consumer problem is unresolved.
These are raw keyed-readback results, not source adequacy or universal key
recovery. The default library import entry remains unchanged.

From the repository root, using the pinned Lean 4.24.0 toolchain:

```sh
python3 scripts/verify.py modules S8S10.NativeCommCopiedLocal S8S10.NativeCommCopiedDomain S8S10.NativeCommCopiedRepeated --toolchain-bin /path/to/lean-4.24.0-linux/bin --threads 1 --timeout 60
python3 scripts/verify.py audit --toolchain-bin /path/to/lean-4.24.0-linux/bin --threads 1 --timeout 60
```

The default audit covers the key installation, both domain interfaces,
the finite checker, and the compiled regression.
These scoped checks do not constitute a full-library or legacy-entry build.

## Finite path-support certificate

`NativeCommCopiedPath.check` takes a finite list of candidate reader
entrances. It checks their actual port polarity, excludes the internal
negative principal of the fired pair, rejects a positive principal
consumer of the three excluded keys at any listed entrance, and checks
closure under possible successive entrances. For a crossing it includes
both exits; for ordinary reader moves, `samples_cover` proves that
empty, false-head and true-head contexts cover all one-step child views.
This is structural closure, not finite-fuel readback testing.

`check_sound` converts a passed check to a `ClosedDomain`. With the root
in the list, `NativeCommCopiedPath.root_equiv` derives whole-root keyed
readback equivalence. Positive consumers outside the list are unrestricted.
This is a proof-side certificate, not an instruction for the runtime or
a theorem that all reachable graphs admit such a certificate. The compiled
ten-step regression verifies an explicit 23-entrance certificate in Lean,
and now obtains its actual post-COMM read via this path theorem.

```sh
python3 scripts/verify.py modules S8S10.NativeCommCopiedPath --toolchain-bin /path/to/lean-4.24.0-linux/bin --threads 1 --timeout 60
```

## Scoped consumption inside the root domain

`NativeCommScopedRoot.root_equiv` permits a consumer of an excluded key
when a surviving same-key negative fan pushes a fresh bit and is connected
principal-to-principal to the positive consumer. The consumer pops that
fresh bit, not a relocated older bit. The two reader executions recover
their own incoming stacks and agree outside the three ignored keys.
The proof composes these local moves with the real COMM feedback proof
and finite-tree alignment; it does not bound the number of scopes.

The old `ClosedDomain` embeds into this `ScopedDomain`. The actual-key theorem
derives the installed key interface from the surviving producer records;
this does not establish that the public pairing reports always select
such a COMM. A separate seven-node, well-formed **explicit-key** fixture
performs a real COMM. Every proposed old-style exclusion domain containing
the root fails, while the new scoped theorem applies and both roots
read as `λx.x` at fuel 7. The fixture does not claim compiler reachability
or agreement of its explicit annotations with the public producer keys.

Nonadjacent and interleaved consumers, and any consumer that reaches an
older redistributed bit, still require a stronger source/path invariant.

```sh
python3 scripts/verify.py modules S8S10.NativeCommScopedRoot S8S10.NativeCommScopedWitness --toolchain-bin /path/to/lean-4.24.0-linux/bin --threads 1 --timeout 60
```

## Original non-front requests in compiler history

`NativeCommInputOrigin.compiled_input_origin` identifies a negative request
whose recovered key is `(.input name, false)` with the same original
negative fan and source seed in the initial compilation. The recovered
producer tree is the original input. A different live fan whose producer
tree contained that name would have required consuming this still-live
input. Actual extraction freshness and injectivity of compiler seed names
rule that out. This forbids the name even inside nested copy keys of
positive fans.

Thus `root_equiv_original_request` proves whole-root keyed readback
preservation across actual COMM of such an original request. Once the
actual records decode, both key distinctness and positive-consumer
exclusion follow; neither is a separate hypothesis. This does not certify
that the public reports permit the COMM. A negative request whose key is
already a copy is outside the freshness argument because its original
input leaves may already have been consumed.

```sh
python3 scripts/verify.py modules S8S10.NativeCommInputOrigin --toolchain-bin /path/to/lean-4.24.0-linux/bin --threads 1 --timeout 60
```

## Copied requests whose inner key is original

`NativeCommSingleCopy.root_equiv_single_copy` removes the same key and
consumer premises when the non-front request has key
`copy(outer, row, input name)`. The outer key may itself be nested.
`compiled_birth` traces the live row back to the actual COMM that consumed
the original negative input, with newborn ID `base + row`. Once born,
the row cannot be inherited without consuming it, or recreated by consuming
the original input a second time. The proof uses the full extraction history,
not injectivity of the decoder from full producer trees to interpreted keys.

The existing ten-step compiled trace checks both live rows and derives their
consumer exclusion via this theorem. This witness uses an explicit oracle;
it does not certify public pairing. An inner key that is itself a copy is
not covered by this single-copy result.

```sh
python3 scripts/verify.py modules S8S10.NativeCommSingleCopy S8S10.NativeCommSingleCopyRepeated --toolchain-bin /path/to/lean-4.24.0-linux/bin --threads 1 --timeout 65
```

## General non-front consumer isolation

`NativeCommNonfrontIsolation.live_nonfront_unique` generalizes the
original and single-copy arguments. For an injective initial seed, a
current successfully decoded non-front key q can occur as a structural
subkey only of its own current producer key. The proof inducts on the
actual newest-first extraction history, simultaneously for all q:
the decoder either gives an original input or an actual COMM row whose
inner key was non-front before birth. Inheriting a surviving q would
require consuming it, and constructing a new copy does not duplicate
an old non-front record. The proof does not assume that decoding is
injective on the full producer trees.

Hence `root_equiv_nonfront` removes key inequality and consumer exclusion
for **all** successfully decoded non-front requests at actual well-formed
COMM firings. The inner key may have any nesting depth. The theorem
compares finite root-read results under arbitrary initial stacks and the
previously proved arbitrary auxiliary matching/feedback. It does not
establish successful decoding, validate public pairing or cover same-key
front=true COMM.

```sh
python3 scripts/verify.py modules S8S10.NativeCommNonfrontIsolation --toolchain-bin /path/to/lean-4.24.0-linux/bin --threads 1 --timeout 65
```

## Why front=true still needs a pairing premise

`NativeCommSameKeyWitness.finite_read_failure` uses the actual existing
closed ANN-last compilation prefix. Its two front=true fans have the
same recovered key but different full producer trees. Choosing COMM with
an explicit test oracle destroys the old finite keyed root observation:
the installed positive column is reached with an empty stack, and the
new root fails at every fuel. This is a compiler-reachable witness with
actual recovered keys, not evidence that the public reporting rule admits
that choice. It rules out deleting key distinctness from the front=true
transport theorem for arbitrary native oracles.

```sh
python3 scripts/verify.py modules S8S10.NativeCommSameKeyWitness --toolchain-bin /path/to/lean-4.24.0-linux/bin --threads 1 --timeout 65
```
