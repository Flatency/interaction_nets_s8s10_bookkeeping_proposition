# A reachable boundary of empty-stack beta support

Base: `382da827c3f4f1e124d5df1868d7ff8abf27e29b` (unchanged).
This slice adds two light modules; it changes no default entry or audit list.
It does not prove general lambda-copy preservation or extend `covered`.

`NativeKeyedCopiedOperand` uses the actual `LAM × DUP−` patch and
`FanNativeWires.wire_iff`. If an old retained operand directly uses the
lambda being copied, its installed wire reaches the new positive fan's
principal. `layers` proves the two physical reader layers. For any actual
incoming key stacks and lexical environment, `read_copied_use` gives the
exact read at fuel ≥ 2: no top bit means failure; top bit `b` selects owner
`base + b.toNat`, and the existing singleton indexed lookup decides its
variable. Duplicate owner IDs are not excluded by a freshness assumption.

`compiled_empty_impossible` applies after **any** actual closed-source
`RefStep` prefix followed by this copy. Its only local premises are the old
binder-use wire and survival of that endpoint. With actual retained producer
keys, the resulting operand fails at empty stacks for every fuel and every
environment. This refutes an unconditional source-history inference of the
operand-empty premise of the new `EmptySupport` / `EmptyFrontier` sufficient
route. Those modules are not imported, copied, or purportedly generalized.
This is neither a failure of beta preservation nor a counterexample to②.

There is also a useful positive result: `compatible_push_other` proves that
pushing a **different** key preserves this operand's old-to-old `Compatible`
relation for every fuel. It uses real installed layers, not a target read.
The unobserved stack tails are unrestricted. This gives a concrete replacement
for empty-stack support on this local geometry; source history still has to
supply the relevant producer inequality for each body path.

## One directed real source

All-APP compilation of
`λh.(λx.(h x) x)(λz.(λu.u u) z)` is closed. The prefix is outer beta
`(LAM 3, APP 2)`, then copy `(LAM 7, DUP− 6)`. The retained selected redex
`(LAM 9, APP 8)` is non-direct: `u` is used twice. It is not the copied `z`
binder. No source terms were enumerated.

The actual output has `APP 8.1 — DUP+ 14.0`. Its real positive-front and
negative-body-front producer key is the input fork at `[body, fn]`.
`occurrence_path` and `operand_path` exhibit the two real root descendants:
contexts with that key pushed false/true and lexical environments `[12,1]`
and `[13,1]`. Both operand reads are `var 0`; resetting their stacks to empty
fails for all fuel/environments. The selected body itself is empty-readable.

`producer_separation` verifies that the retained u-fork (node 11) has a
different actual key. `cut_path`, `cut_compatible`, and `operand_at_cut` apply
the general installed-geometry lemma to both actual u uses at both root
occurrences. The remaining old `Residual` is kernel-checked.
`beta_develop` invokes the existing actual `NativeKeyedUseFrontier.root_develop`
and obtains a post-root read and **two** source beta steps, using the verified
old frontier count. No post-read value is a premise. The source-to-old-root
outer beta is also checked. All three physical actions have `pairing = none`;
this is actual `RefFire` reachability with the fixed oracle, not an additional
theorem about every public report's scheduling admission.

## Remaining obligations and reproduction

General histories still need producer/path separation beyond the exposed
copied-owner operand, and support for arbitrary body non-cut heads, operand
scope/renaming, and more general cross-stack paths. The example's remaining
`Residual` was checked, not derived for every source family. Ordinary-success
premises cannot be inferred merely from this keyed-readable root. No total
normalization, full②, or old-heavy-entry compatibility claim is made.

Reproduce with pinned Lean 4.24.0:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedCopiedOperand S8S10.NativeKeyedCopiedOperandRegression --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-copied-operand.json --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

The scoped manifest covers 32 declarations. No default, legacy aggregate
or whole-library audit was used.
