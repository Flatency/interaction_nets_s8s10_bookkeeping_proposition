# Body-head reentry: geometry, dynamic stacks, and a lexical subclass

This slice adds no support checker. It classifies failures of an existing
non-cut body head and proves retention over actual finite old read-tree
paths. All reader, key-footprint, active-pair and compiler interfaces are
imported from the existing modules.

`reentry` proves that a successful non-cut cursor which consults a consumed
head must either be the APP function entrance j.0, or meet the APP result
j.2. In either case it exposes a strictly smaller successful read of the
same lambda body i.2 at the **current** dynamic stack. The dispatch proof
uses actual mate/label and active wiring, not a hypothetical target graph.
`survivor_reentry` rules out j.0 at surviving entrances. Thus the first head
failure after retained layers must reenter the selected APP result.

The remaining binder possibility is not an additional scope-backedge case:
`own_binder_cut` proves that any successful singleton lookup of i in
locals ++ i :: Gamma selects the known cut index. Repeated owners require no
freshness convention; a repeated i would make that lookup non-singleton.

`Descends` records genuine lambda/application/follow transitions with their
actual successor stacks and environments. `Descends.read` derives a
successful descendant read no larger than the root term. Transparent loops
are handled by finite fuel, not claimed strict decreases in syntax size.
`descendant_head_of_observed` then rules out reentry when the returning
context agrees with the original body context on its actually observed
keys. It reuses `compatible_of_observed`, `compatible_read`, and the valid
same-full-cursor size theorem. No cross-stack same-sink size equality is
assumed. Conversely `lost_requires_observed_change` proves a failed head
requires disagreement at some key in that finite original footprint.

A reusable proved subclass removes that agreement premise altogether:
`descendant_head_of_ordinary` applies when the local old body has an ordinary
successful read. `descendant_head_of_syntax` obtains this from the real
`Compiler.SyntaxAt.read` adapter in any containing well-formed graph. The
whole root need not be ordinarily readable, and the ordinary read's lexical
environment/value need not equal the keyed read's. Its layer structure gives
compatibility for every stack. This is a local lexical subclass, not a theorem
that every historical body retains such a compiler certificate. The regression
reuses the existing closed-source zero/shared-two histories, proving retained
heads for **every** actual non-cut descendant of their selected body; it
neither enumerates paths nor evaluates an old head-support checker.

Geometry alone is insufficient. `NativeKeyedBodyHeadGeometry` constructs a
small seven-node, well-formed polarized native net with an active nonidentity
beta. It has successful empty-stack root, body and argument reads. Two actual
fan moves inside the body change its key stack from [false] to [true] and
reenter the same APP result. The head is non-cut and not retained. The body
at [true] is strictly smaller than at [false], and the changed key is observed
by the latter. `fire` is a real RefFire. Its post-read is I, with exactly two
contextual source steps exhibited from (lambda x.((lambda x.I) I)) I; a
single source step is formally impossible. The outermost frontier count is
one, so the existing local-body premise genuinely matters for that strategy.

IMPORTANT: this geometric example assigns a Unit key to its two fans. It
has no proved compileRoot reachability or recovered producer-history keys.
It is not a counterexample to legal compiled/key-coherent histories, and no
minimality theorem is claimed. No compiler-reachable counterexample was
obtained in this slice. Actual RefFire legality on a well-formed residual is
distinct from provenance of that residual and its key assignment.

The next history obligation is now precise: prevent, or semantically account
for, return to j.2 with a change on an original body-observed key. Agreement
is only needed at potential consumed-head returns; the rest of the exterior
already follows from the prior geometry. The #18 non-front-key disjointness
might address some names, but it has not been applied here and cannot be
silently extended to front keys. Alternatively a general development must
handle nested repeated occurrences rather than assume one outer contraction
covers them. This slice does not establish all-history body support, argument
safety/index transport, control-step preservation, four-port coupling, any
covered enlargement, or completion of obligation ②. It does not supply a new
post-read hypothesis or replace the current body theorem.

Recheck with Lean 4.24.0 through the repository verification entry:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedBodyHeads S8S10.NativeKeyedBodyHeadGeometry S8S10.NativeKeyedBodyHeadsRegression --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
```

The default library entry is unchanged. The default audit adds 24 declarations
for these modules. Scoped checks do not constitute a full-library or
legacy-entry build.
