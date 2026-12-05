# Exact per-key prefix demand for fixed readers

The previous compatibility check protects the entire stack at every observed
positive fan. `NativeKeyedPrefixDemand.compatible_iff` proves a more precise
criterion for the same finite view-tree relation on the same native graph:
compare only the prefix length computed by `demand` for each actual key.
It is exact for the existing `Compatible` predicate, not for equality of
the final term, which can hide geometrically different traversals.

The computation uses actual raw read moves. A negative push can discharge
one required bit of its key. A positive pop needs one extra bit at its key,
including when that pop observes an empty stack and fails. On APP or LAPP,
the pointwise maximum merges the demands of the two children. Abstraction
and transparent paths inherit the child's requirement, and depth zero
requires no context. There is no assumption of an initial read succeeding.
The converse proves that same-view replay forces prefix equality; notably,
the two positive branches have distinct actual port slots.

In the actual compiled ANN-last copied window, the positive fan observes its
original producer key, but an earlier push supplies the bit. The incoming
demand at that key is zero, although its stack can be changed from empty to
a one-bit tail. The proof derives the same successful keyed root read at
the same fuel. This separates the criterion from equality of whole
observed stacks on a genuine compiled graph.

The result concerns alternate contexts on a fixed graph. It is useful as a
sharper old-argument condition for non-direct beta, but does not establish
that an arbitrary actual beta splice supplies the required prefix or that
the retained body head cannot be reentered. No trace class or coverage
predicate is enlarged by this change.

Successful reads provide an additional useful sufficient condition for beta
subarguments. `requires_present_bits` proves every required prefix fits
the actual initial stack. In particular, once the fixed operand has a
successful read from empty stacks, every dynamic context has the same view
tree, including two nonempty contexts. `pair_compatible_of_empty_read`
supplies the old `Compatible` component with no pointwise stack comparisons.
This still does not derive the empty-context success or the lexical
renaming and retained-head conditions for general reachable operands.

Validate with pinned Lean 4.24.0:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedPrefixDemand S8S10.NativeKeyedPrefixDemandRegression --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-prefix.json --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

Two direct module checks and a nine-declaration scoped axiom audit were
run; this is not a full-library or default audit result.
