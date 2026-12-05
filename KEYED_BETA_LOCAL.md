# Keyed beta: selected leaf and cursor obstruction

Base: #19 `a5c4ff70592a97561aed679950709c2b3609273e`.
This bounded slice imports the actual `NativeKeyedReadCore` definitions (in
namespace `NativeBalancedFanRead`), the existing beta installation seam, and
`NativeBetaBodySubstitution.replacement`. It does not copy a reader or introduce
a target-read certificate. The library entry remains unchanged; the default audit covers both new modules.

`NativeKeyedBetaLeaf.beta_decompose` extracts the body and operand of an actual
visible APP/LAM pair from its successful old keyed decode. It yields the source
redex and `Term.Beta` contractum without any post-net read. This is one expanded
occurrence, not a global physical-to-logical step count.

`firing_selected_leaf` handles a selected binder leaf at arbitrary lexical depth
and an arbitrary finite open operand, using an actual `RefFire` and its retained
producer keys. With old environment `locals ++ i :: Γ`, the selected singleton
lookup is `[locals.length]`. The result reads the physically installed beta seam
in `locals ++ Γ` as `var depth` substituted by the existing lifted replacement.
`rename_read` uses `liftRename` under lambda, preserving local variables while
shifting free indices. It allows repeated physical binder IDs except when a
lookup used by the successful read would become non-singleton or get the wrong
index.

The sufficient hypotheses are explicit and inspect only the old finite read:

- `ReadSafe` follows the actual fan stack transitions. Consulted nodes and
  recursive entry sockets avoid the two consumed nodes; the initial argument
  socket may be consumed. The caller supplies well-formedness and actual beta.
- `RenameSafe` checks only successful singleton lookups along that same old
  traversal, with the lifted renaming at lambdas. No target term/read is checked.
- The argument and selected-use incoming stack are the **same** `ctx`. This
  is a scope restriction, not a claimed consequence of reachability. A use reached
  with another stack needs an independently justified cursor/argument transport.

`read_transfer` proves all retained intermediate layers and stack updates agree;
`selected_leaf` supplies its first wire from the actual beta seam. The RefFire
wrapper derives key retention from `retained_labelKeys`, rather than assuming
actual producer names are globally constant. These support checks are sufficient;
necessity or automatic derivation from compiler history is not established.

`NativeKeyedReadCursorObstruction.same_size_at_cursor` proves the reusable size
lemma with **both sink and stack fixed** (environment and fuel may differ). A
five-node well-formed raw-reader example proves that omitting the stack is false:
at one sink, stacks `[false]` and `[true]` yield sizes 4 and 3. Its empty-stack root
read also succeeds while entering physical lambda 0 twice, so a naive keyed
`root_fresh` is false even at a readable root. The repeated binder is unused;
the singleton variable rule therefore does not reject it. This example uses a
constant Unit key. It is not proved compiler-reachable, retained-history coherent,
or a counterexample to reference obligation ②.

The precise old-proof failure is `NativeBetaScopeHistory.lambda_fresh` invoking
`NativeBetaSupportInference.same_size` on two reads of a binder body without
remembering their fan stacks. The size bounds in `body_head`/`argument_head`
have the same issue. An ancestor invariant indexed by full cursors can recover
equal-cursor comparisons, but cannot infer physical-owner freshness when a
revisit has a different stack. A future invariant must justify compatible
revisits from history, or carry an explicit finite derivation and exact index
relations instead of physical-owner freshness. Pure follow recursion still
requires fuel, not strictly decreasing syntax size.

Next bounded target: combine this selected leaf with nonselected-frame deletion
and structural lambda/application/follow induction, carrying stack-indexed
support and exact singleton-index transport. This slice does not yet prove that
arbitrary bodies meet those conditions, or assemble a whole-root beta theorem.
One physical beta may have zero, one, or multiple expanded occurrences; no
one-to-one source-step claim is made. Ordinary unreadable intervals, four-port
simulation, the original covered class, and obligation ② remain outside scope.

Recheck with the repository entry point and fixed Lean 4.24.0:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedReadCursorObstruction --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

The two modules contribute nine declarations to the default audit. These
scoped checks do not constitute a full-library or legacy-entry build.
