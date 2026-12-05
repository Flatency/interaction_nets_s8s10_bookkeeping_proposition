# The selected-operand support for a real copied binder use

When the actual lambda-copy installer turns an old binder use into a
positive front followed by a selected physical binder, the successful
old two-layer read guarantees wire safety for a pending beta. Its first
owner is a positive fan, so neither retired beta owner can be that
front. Its chosen binder is in the actual caller environment, which
excludes the lambda about to be consumed. The selected APP has a
different tag from that binder's LAM. The unselected branch is not
required to be outside this pair.

Consequently the complete selected-operand part of the old non-direct
beta Core follows here from the actual old reading, preservation of the
inspected producer head and absence of lexical query collisions.
Neither an empty-stack operand read nor a supplied post-read is used.
The old checked fixture supplies both genuine nonempty branch contexts;
the APP-then-fan paths have no newly inserted lexical frames at these
leaves. The regression derives compatibility, wire safety and index
transport for both physical paths, not from an evaluated Residual.

This does not derive old retained-body/head support for every beta,
automatically preserve inspected heads in general compiled histories,
or cover a different operand shape. It is not an overall obligation ②
or public-report approval theorem.

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedCopiedOperandSafe S8S10.NativeKeyedCopiedOperandSafeRegression --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-copied-operand-safe.json --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

Two Lean 4.24.0 focused modules and three transitive-axiom declarations
passed. No legacy aggregate, default audit, or full-library check was run.
