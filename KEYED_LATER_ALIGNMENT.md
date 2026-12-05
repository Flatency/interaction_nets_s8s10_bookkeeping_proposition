# Paired operand support across later actual frames

Base: PR #19 `4b54ca3233770b2dab831cfdab9a9b70f77ee3ac`.
This slice adds three light proof modules and this document, plus one exact
upstream dependency. It preserves every baseline tracked blob and changes
neither the default entry nor default audit. Publication remains with root.

## Actual installation, not equal decoded values

`NativeKeyedExteriorAlignment.Preserved` records, at every layer of an old
finite keyed tree, equality of the positive-key observations, the actual
reader move **including its successor stack**, and recursive cursor support.
The first entrance may be replaced by a physical seam; recursive entrances
and queried physical owners remain the same.

`contract_preserved` proves this relation by strengthening #26's actual
retained-wire argument. Its inputs are well-formedness, a real active pair
and valid RHS, retained keys, old `ReadSafe`, one old successful read, and
one local installed head wire. The actual `fire_preserved` adapter derives
keys/wires/tags from `RefFire`: the caller supplies only old `Uninspected`
node exclusion and a surviving incoming endpoint. There is no post-read,
whole new tree, arbitrary-report semantic conclusion, or Gate premise.
This exterior result applies to any real native RHS, including fan rules.

`aligned_transfer` transports an existing owner-map `Aligned` relation
through two such trees. `fire_aligned` combines both actual installations;
one old successful read suffices, because the old paired relation and
injective owner map derive the second. `support_eq` preserves the exact
ordered key/owner footprints, including repetitions. `uninspected_transfer`
lets existing cross-stack compatibility discharge a second old support check.

## A control frame that changes the observed route

`NativeKeyedNfrcAlignment.cancel_preserved` uses the REAL NFRC splice and
`open_exit` polarity theorem. At an old surviving negative entrance wired
to the consumed NFRC-minus auxiliary, the old reader takes two transparent
steps to the NFRC-plus auxiliary. Its remaining finite subtree is retained
at the new entrance. The remaining subtree must not inspect either consumed
control node; this is an old cursor support check, not a target condition.

`skip_aligned` removes equal-length actual transparent corridors from two
paired observations. `cancel_aligned` then derives the actual post-NFRC
`Aligned`, retaining the owner map and arbitrary incoming stacks. The fuel
changes from `fuel+2` to `fuel` because two reader hops disappeared. This is
not a logical beta count or a physical runtime-cost equation.

## Directed compiled clients

* `LaterAlignmentRegression.Paired.after_beta_aligned` starts with the
  previous actual-installation alignment for the lambda-bearing operand.
  Restricting it to the internal lambda body at `14.2`, the real later beta
  `(9,8)` preserves the paired copied owners `18/19`. The exact post query
  support is `[1,14,18+b]`. Only old support/read facts are checked; post
  alignment and support are derived. Local operand preservation does NOT
  turn this physical beta into zero source steps: the existing whole-root
  development still has two logical contractions.
* `ChangedCorridor.after_cancel_aligned` reuses the existing closed compiled
  NFRC fixture and its mixed prefix. The real cancellation is `(30,24)`.
  At the actual root descendant `22.2` under frames `[22,19,16]`, the old
  mate is `24.1`, followed by two transparent hops; the new mate is APP
  result `28.2`. `entry_changed` proves that the old/new moves differ, so
  this is genuinely outside the exterior-entry class. The result holds
  for every second incoming stack, with owner map `id`; internal copied
  binders and their producer-stack effects remain inside the preserved
  subtree. The old root is ordinary-unreadable by the existing all-fuel
  obstruction. No ordinary old or new reading is assumed.

These are actual `RefFire` histories; this slice does not enlarge public
pairing/report permissions. It derives `Aligned` and its support interface,
not a new blanket `Residual` theorem for all mixed histories. Arbitrary
re-entry through consumed NFRC nodes is excluded by the remaining-subtree
support condition. More general rewrites that change internal owners or
multiple interacting corridors still need a relational update proof.
Obligation ②, old `covered`, and termination claims are unchanged.

## Exact dependency and reproduction

`NativeKeyedExteriorRead.lean` is copied BYTE-FOR-BYTE from PR #26 head
`cf4baf662a5680a607369ed9df7a446b8922f4f5`, blob
`b861882ff08d363036cec6260199bed3176f18d7`. Its separate local dependency
commit is `d74a0216f1f6e4fbea03083f132d7b27ef937f5a`; omit that commit if the
same upstream module is already integrated. No heavier public aggregate is
imported by the new structural proof modules.

```sh
LEAN_BIN=/path/to/lean-4.24.0/bin
python3 scripts/verify.py modules S8S10.NativeKeyedExteriorRead \
  S8S10.NativeKeyedExteriorAlignment S8S10.NativeKeyedNfrcAlignment \
  S8S10.NativeKeyedLaterAlignmentRegression --toolchain-bin "$LEAN_BIN" --timeout 120
python3 scripts/verify.py audit \
  --manifest scripts/axioms-native-keyed-later-alignment.json \
  --toolchain-bin "$LEAN_BIN" --timeout 120
```

Lean 4.24.0: module run `20261205T031830Z-27aplweb` passed; finite audit
`20261205T031857Z-4spt009c` passed (25 new public theorems plus 3 exact
upstream theorems). Strict transitive whitelist passed, allowing only
`propext`, `Classical.choice`, `Quot.sound`. Dependency checks exclude the
previous finite paired alignment and the NFRC fixture's post-read/development
proofs, and require the real installer/splice/key chain. No full-library,
old heavy entry, or default audit was run. Existing caches were reused
without copying, deleting, or moving them.
