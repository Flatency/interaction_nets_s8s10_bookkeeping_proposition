# Paired copied owners, lexical indices, and actual capture safety

Baseline: published #19 `b64d20c1870d62f5869be15648b1ed9d761b5937`.
This slice adds a reusable finite owner-transport theorem and a NEW derived
Residual for a genuinely ordinary-unreadable, keyed-readable beta prestate
whose operand contains an internal lambda and refers to a copied outer binder.
It does not claim an all-history coverage theorem.

`NativeKeyedOwnerTransport.Aligned` relates finite OLD cursor trees under a
physical owner map. A binder query may change physical ID; a lambda also maps
its owner and extends the paired scopes. Applications and transparent follows
carry the actual successor stacks and endpoints. No decoded term or desired
post-reading is stored in the relation. An injective owner map provides:

* `positions_map`: all owner occurrences keep their positions, hence singleton
  strict lookup stays singleton, including under internal lambda frames.
* `read_transfer`: strict de Bruijn decoding in the mapped environment yields
  the same term. Physical owner equality is not confused with lexical identity.
* `dependency_transfer`: the previous contextual Needs path transports with
  its owner mapped too, including when it passes below an internal lambda.
* `queries_map` / `avoid_transfer`: query exclusion from inserted frames
  transfers if those frames are fixed by the owner map. This directly feeds
  the EXISTING capture-safety premise; it does not assume RenameSafe or Core.
* `of_compatible` and `safe_transfer` reuse ordinary same-owner compatibility
  for later movement along an actual body path and retained-wire safety.

The client reuses the exact closed source from the preceding ordinary-argument
fixture, without term enumeration:
`λh.(λx.(h x) x)(λz.(λu.λv.u u)(λq.h(q z)))`, all APP.
It reuses outer beta `(3,2)` and then fires actual LAM-copy `(7,6)`, followed by
selected beta `(9,8)`. Copy produces z owners 18/19, positive front 20 and
negative front 21. The internal operand lambda is q=14, h=1, and the inserted
body lambda is v=10. The old operand is a lambda, not a direct copied-variable
wire; its z query is deeper at `16.1`.

For the two actual old occurrences (operand fuels 23/24), ownerMap pairs
18 with 19 and fixes every other owner, including 14, 1 and insertion frame 10.
`aligned` is constructed from the actual finite old cursor heads; the
involution/injectivity of this map is proved. `paired_read` transports the
indexed operand observation, and `paired_dependency` transports the z dependency
through internal q. `inserted_read` derives, on the OLD graph, the exact shift
`λq.h(q z)` from indices `(h=2,q=0,z=1)` to `(h=3,q=0,z=2)` beneath v.
No target beta reading is used to obtain this fact.

The capture proof reaches the real installation as follows:

1. `paired_avoid` derives absence from `[10]` by the owner map and the old
   false-branch footprint. It includes both internal and free owner queries.
2. `barrier` is imported from the actual closed compiler beta prefix and LAM
   copy. The operand's observed positive key is the copied producer's key.
   `compatible` uses that barrier to preserve this key at EVERY body descendant;
   no per-cut stack equality is supplied by hand.
3. `cut_scope` derives `[10]` from actual body paths. `cut_avoid` transports the
   paired exclusion to the cut. The physical old operand ReadSafe facts are
   kernel-checked at the two finite budgets and transported by compatibility.
4. `actual_core` uses existing `core_of_sites`; `residual` exposes only the two
   old outermost selected occurrences and supplies these derived Cores.
   Neither Core nor Residual is decided by computation or taken as a premise.
5. `development` calls the real RefFire frontier/installation theorem to
   construct a successor keyed read and TWO source beta steps. Only the old
   root value and frontier count are evaluated; no desired post-read is checked.

`internal_query_path` certifies the actual root environment `[14,18,1]` at the
copied z query. `ordinary_root_impossible` rules out every ordinary root fuel:
a hypothetical ordinary root would give an empty-stack keyed read there,
contradicting the real installed positive-front theorem. `old_root` supplies
the successful keyed root in this SAME graph. The input history and selected
step are real RefFire witnesses; no altered public report contract is used.

Remaining scope: the generic owner alignment is proved for arbitrary finite
moves/trees, but its realization here is a bounded actual geometry certificate
for one shared source corridor. This is not automatic pairing from arbitrary
copy histories, nor all-fuel BodyReady. The insertion scope is this actual
single frame; a general compiler/history theorem must construct suitable owner
maps, finite alignments, frame-fixing facts and retained operand safety for
other internal-copy/reentry cases. Existing covered, default entry point,
default audit manifest and public scheduling semantics are unchanged.

Reproduction with Lean 4.24.0:

```sh
python3 scripts/verify.py --toolchain-bin /path/to/lean-4.24.0/bin modules S8S10.NativeKeyedOwnerTransport S8S10.NativeKeyedPairedFrames S8S10.NativeKeyedPairedFramesBeta
python3 scripts/verify.py --toolchain-bin /path/to/lean-4.24.0/bin --manifest scripts/axioms-native-keyed-paired-frames.json audit
```

Module evidence: `20261205T024305Z-kb5rgo0k`. Finite audit of all 37 new public
theorems: `20261205T024355Z-twv8qiv9`. Independent transitive whitelist permits
only `propext`, `Classical.choice`, `Quot.sound`. Small delivery patches/logs
preserve exact sources. No heavy/full/default broad build, cache copy/move/
deletion, modification of another worktree, or push was performed.
