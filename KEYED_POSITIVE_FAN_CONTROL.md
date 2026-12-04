# Positive fans crossing either unary negative control

Base: `232e2bfbbaf245f6ed2124721de1f48029f11c6a`, preserved unchanged.
The two new modules import `NativeKeyedFanControl.shape_root_equiv` and its
actual finite keyed read-tree transport; they do not copy the induction.

`NativeKeyedPositiveFanControl.compiled_dup` handles both **DUP+ / FRC**
(`normal := false`) and **DUP+ / NFRC-** (`normal := true`). Given any closed
source, any APP/LAPP placement, any actual `RefStep o` compiled prefix and
an actual firing of the selected rule, it proves equivalence of finite
root `rawRead` existence for every term and every incoming keyed context,
using the genuine producer `labelKey` on each state. Fuel may differ.
There is no ordinary-read, newborn-key, target-read, or target-equality
premise. `compiled_remaining` combines both with the previous NFRC+ / DUP-
result under the exact `AffineAdminPatch` classification of the three
shape-preserving, non-administrative fan-consuming rules.

The `patch` theorem checks the actual ordered installation for both rules:
slots 0/1 are copies of the old negative unary control, slot 2 a new DUP+;
pins 0/1 go to the control-copy principals, pin 2 to the new fan principal;
copy auxiliary 1 goes to fan auxiliary 1/2 respectively. Consequently the
old traversal skips the unary control and then pops at the positive fan;
the new traversal pops at the reallocated fan then skips one control copy.
`dup_key` derives equality of the interpreted old/new key from the actual
producer output record, including the `none` case. Its front flag becomes
true; no claim of equality of the full records is used. Both parent records
exist by `compiled_recorded` on every compiled history. Other fans retain
their real keys. Binding environments use the already-proved syntax-name
mapping, including repeated binder IDs. Empty per-key stacks are covered
by the same finite-read equivalence, with no invented routing choice.

The directed regression reuses the source and eager prefix documented in
`MixedUnreadable`: `λh.(λx.x x)(λz.h z)`. It directly proves six RefFires:
`(LAM 1,NFRC- 0)`, `(LAM 3,APP 2)`, `(LAM 6,DUP- 5)`,
`(NFRC+ 9,APP 7)`, `(LAM 11,APP 4)`, `(DUP+ 13,NFRC- 16)`.
The last event reallocates the positive fan at ID 20. Its key is the
compiled x-binder fork. Before and after it ordinary transparent root
reads fail for all fuel; the old keyed read succeeds, and the post keyed
read is derived from `compiled_dup`, not computed or assumed. Source beta
reduction to `λh.h (λz.h z)` is checked independently. `no_pairing` checks
that no fan/fan choice occurs in the six-event prefix. This is a RefFire
client, not a new public source-report or Lineage admission theorem.
The heavy `MixedUnreadable` module is neither imported nor rebuilt; its
terminal/adequacy conclusions are not reused or reasserted. There is no
concrete compiled FRC fixture here; its general prefix theorem is proved
for any actual occurrence, and no occurrence-existence claim is made.

These controls contribute zero source beta steps when composed with
existing finite-frontier beta results. Arbitrary physical beta steps can
still represent zero or multiple source contractions; their body-support
premises remain open. LAPP / DUP- copies syntax and remains outside this
class. No full simulation, terminal normalization, new public scheduling
claim or enlargement of NativeCheckpointCoverage.covered is asserted.

## All shape-preserving controls

`NativeKeyedShapeControls.root_equiv` handles all fourteen existing
`AffineAdminPatch.shapePreserving` entries: the eight administrative rules,
the three fan/unary rules, and the three eraser/unary rules. For the last
three, the literal patch has no newborn fan and any live fan retains its
physical owner and producer key. The proof uses the same actual geometry
and finite read-tree simulation. It is not a theorem for arbitrary erasure.

`NativeKeyedShapeTrace.compiled_conversion` uses the actual compiled prefix
at every step and assigns zero source beta steps to these controls. Direct
beta remains unconditional given its literal binder/body wire; non-direct
beta retains the existing old-body support. The endpoint is the original
ordinary `ReadsRoot`, with no ordinary read assumption at intermediate
states. General syntax copying and public fan pairing are separate open cases.

Reproduce with pinned Lean 4.24.0:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedPositiveFanControl S8S10.NativeKeyedPositiveFanControlRegression S8S10.NativeKeyedShapeControls S8S10.NativeKeyedShapeTrace --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-shape.json --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

The scoped manifest records 18 declarations. These focused checks do not
replace the default audit, legacy-aggregate build, or full-library build.
