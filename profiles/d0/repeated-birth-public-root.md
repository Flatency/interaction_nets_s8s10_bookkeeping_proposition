# Retained-key reading across the actual Repeated public COMM

## Actual gate and successful root

The boundary is exactly `RepeatedTrace.canonical`: eight original compiled
non-fan edges, both fan meetings still pending. The public edge is exactly
`RepeatedBirthPublicComm.public_comm`, at positive 28 and negative 15, with the
same `frame`, `after`, and `lift GeneralPortReference.meaning` reader.
It is not the ten-step explicit-oracle fixture with 32/33 ANN first.

`recovered` kernel-checks both actual retained records through the actual
`LampingReadbackConstruction.fork` decoder:

- positive 28: `(input (site [fn] (fork [])), true)`;
- negative 15: `(input (site [arg,body,fn] (fork [])), false)`.

`negative_nonfront` uses `NativeRetainedFanNames.resident` at this actual
compiled prefix, then compares its decode with `recovered`. This proves the
real `ResidualRequests.requestAt canonical 15` has `front=false`.
`gate` follows from the original `gate_comm_nonfront`. Neither a failed
optional decode nor a source-report-to-key equality assumption supplies the
gate. No key comparison is needed for this non-front case.

`root_equiv` applies **NativeFanPublicTrace.root_equiv_step** to the unmodified
eight-step public prefix and this exact checked public edge. It establishes
an iff for every incoming keyed context and every candidate term.

The old empty-context root read genuinely succeeds with fuel 100. Its term is
the unchanged source checkpoint `RepeatedSource.beforeInner.erase`, i.e.

```
λh. h ((λx. x x) (λz. z)) ((λx. x x) (λz. z))
```

`old_read` is checked by Lean's kernel with the real net, retained labels,
empty lexical environment, empty stack at every key, and root `.pin 0`.
`new_read` is **only** `(root_equiv ...).mp ⟨100,old_read⟩`; it neither evaluates
the after-net nor assumes a successful post-read. The post-read has some finite
fuel, not an asserted fixed multiplier or an asserted fuel 100.

`public_read_boundary` packages the original eight-step public prefix, its
length, the final `CheckedFire`, and both successful boundary reads. This is
the efficient public-prefix statement: keep structural prefix edges under
`SourceTableSemantics.Fires`; attach the Gate only to the final fan edge.
Requiring `NativeFanPublicTrace.Gates` for all eight structural edges would
misstate that fan-only interface. The already-established nine-edge public
trace remains untouched.

## Verification

Use pinned Lean 4.24.0 with the unchanged dedicated entry:

```sh
python3 scripts/verify_d0.py \
  --toolchain-bin /path/to/lean-4.24.0/bin \
  --output /tmp/repeated-public-root-review \
  --package-lib /path/to/lamping/.lake/build/lib/lean \
  --target S8S10.RepeatedBirthPublicRoot --timeout 90
```

The 305-module closure reused recursively source-checked dependencies and
compiled the new target. This increment adds no source projection, import
remapping or modified original predicate. The prior exact-source standalone
profile boundary is unchanged; neither a legacy aggregate nor the whole
library was built. All 45 applicable scoped axiom checks passed, admitting
only `propext`, `Classical.choice`, and `Quot.sound`.
