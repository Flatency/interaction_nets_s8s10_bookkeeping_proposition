# A copied operand inspects exactly one head

When the actual LAM-copy installer replaces a retained old binder use
with a positive front and its two new binder targets, the entire fixed
finite view-tree compatibility test at that operand is exact after the
first reader layer: compare the head (or absence of a head) of the
single front's producer stack. The tail, other keys, and greater fuel
do not add conditions. Both empty heads agree on a failed first layer;
this does not turn a failure into a successful read.

`compatible_of_path` derives this from an actual body path whose
normalized consumed and produced words agree just at that one head.
This is more general than requiring no edit to the inspected producer:
for example, a path may consume and later restore the same bit.
It is a sufficient uniform condition without an assertion that all
compiled binding-return paths meet it.

The real nonempty-operand fixture's two branch routes produce no edits
to the inspected producer, although they both push a different key.
The theorem derives compatibility for all fuel from the actual
binder-use wire and actual path; it uses no empty operand read.

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedTopOperand S8S10.NativeKeyedTopOperandRegression --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-top-operand.json --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

Two modules and four scoped declarations passed on Lean 4.24.0.
Default, aggregate and full-library checks were not used.
