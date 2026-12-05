# Exact stack effects on actual old reader paths

A selected path's behavior on one producer key has a simple normal form:
it consumes one explicit prefix, restores the same untouched tail, and
puts one explicit prefix in front of it. A conflicting push/pop sequence
has no successful input. This is a proof instrument, not a proposed
constant-size runtime state.

`PathEdits` follows the actual keyed physical layers and a real child
route at each step. It records the selected bit for positive pops, so
replaying a different bit is not silently treated as the same path.
`of_descendant` extracts these actual edits for every queried key from
an old lexical descendant path. The reduction `run_iff` relates each old
and new stack exactly to its consumed/produced prefixes and common tail.

`compatible_at_descendant_iff` applies this to the non-direct-β
argument condition at a binder-use path: the argument's finite view tree
is the same under the two actual contexts iff the normalized effects
preserve the required prefixes with the actual tails. The alternative
`compatible_of_uniform` suffices without looking at those tails. Its
criterion is just equality of the demanded prefixes of the explicit
consumed and produced words. Taking the empty tail proves necessity for
that **uniform** criterion; it is not necessary for a particular tail.

The actual copied-window chain from lambda body to positive binder
front has a matched push and pop of the same key, restoring that key's
stack for every tail. A separate algebra diagnostic shows that a pop of
one bit followed by pushing a different bit changes the observed prefix
even while preserving stack height.

The theorem concerns two contexts on the same actual old graph. It
does not yet prove that all compiled binding-return paths preserve what
the argument demands, rule out lexical collisions, discharge the
non-direct β contract, or provide runtime cost bounds.

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedStackEffects S8S10.NativeKeyedStackEffectsRegression --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-stack-effects.json --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

Two actual Lean module checks and twelve scoped transitive-axiom checks
were used. No default, legacy aggregate or whole-library check was run.
