# Frozen application copying preserves finite keyed reads

Base `6dd385f5bc08670be87870a440331fd379dbd5fe` is preserved. This slice
handles the actual **LAPP / DUP-** rule, which copies syntax and is not an
administrative skeleton rewrite.

`NativeKeyedLappCopy.compiled_root_at_fuel` proves equality of pre/post
`rawRead` at **the same fuel**, for any lexical environment and any incoming
keyed context, after any actual compiled prefix from any closed term and
APP/LAPP placement, for any oracle. The keys on both sides are the actual
`NativeRetainedFanNames.labelKey`. It assumes neither an old ordinary read,
a successful old keyed read, a target read, target term, newborn-key
agreement, key freshness, absence of stack reentry, nor a LAM-copy semantic
invariant. Thus it preserves successful reads and fuel-indexed failures.
`fire_root_at_fuel` is the general well-formed-state version with complete
producer records; compiled reachability discharges this via the existing
`compiled_recorded` theorem.

The proof has three separate physical/semantic components:

- `FrozenCopyRead.wires` is the existing actual `contract` wire theorem,
  **moved verbatim** into the new lightweight `FrozenCopyWires` module.
  The original `FrozenCopyRead` imports it under the same namespace and
  declarations. Its remaining reader proof is unchanged. This reuses the
  real surgery theorem, including internal auxiliary wires and cycles.
- `patch_shape` checks two LAPP copies at slots 0/1 and negative fronts at
  slots 2/3 (argument/function respectively). `birth_records` gives all
  four exact output producer records. `front_keys` derives both front keys
  from the actual old negative fan record; complete trees differ, while
  interpreted request keys agree, including the `none` case. New LAPPs
  receive no fan key under `labelKey`, as specified by its nativeFan filter.
- `arm_layers` aligns the actual cursor moves. The old negative fan pushes
  branch b before exposing the old LAPP. The new copy exposes its application
  first, then each child enters its own negative front and pushes the same b.
  Both children therefore reach corresponding old/new sockets with identical
  full stacks. `at_fuel` uses strong induction on fuel, generalized over the
  full environment and stack. Other positive fans retain their real keys;
  every push/pop branch is included. Reentry only consumes fuel and may
  revisit the same sink with a different stack. No tree-size invariant or
  non-reentry condition is used; lambda environments are unchanged.

The directed client reuses the existing source
`λh.(λx.x x)(λz.h z)`, freezing just the argument lambda's body application.
It verifies the actual prefix `(LAM 3,APP 2)`, `(LAM 6,DUP- 5)`, then
`(LAPP 7,DUP- 11)`. The last patch installs LAPPs 12/13 and negative fans
14/15. Both front keys are the old x-binder request. The shared old LAPP
appears twice in the root unfolding. The old keyed read is checked; the
post keyed read is derived from the universal equality at fuel 60.
Both endpoints fail ordinary transparent root reading for every fuel.
An independent source-beta proof identifies the read term, and no_pairing
checks absence of fan/fan choices in this short prefix. This is not a new
public source-report or Lineage admission theorem.

The result supplies zero source-beta work for this copy event when composed
with a source-coupled keyed read. It does not construct that coupling for
all other events, discharge general beta body support, or close obligation
II. No NativeCheckpointCoverage.covered enlargement is asserted.

The mixed-trace adapter `NativeKeyedCopyTrace` admits this exact tag
pair without any extra semantic premise, carries the real compiled prefix
and assigns the copy zero source beta steps. The endpoint conversion still
uses the original ordinary `ReadsRoot`; general non-direct beta support
and the other copying or fan pairing cases are not implied.

Reproduce with pinned Lean 4.24.0:

```sh
python3 scripts/verify.py modules S8S10.FrozenCopyWires S8S10.NativeKeyedLappCopy S8S10.NativeKeyedLappCopyRegression S8S10.NativeKeyedCopyTrace --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-lapp-copy.json --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

The old `FrozenCopyRead` entry still imports the heavy
`NativeRootReadProjection` and was not rebuilt. The physical wire
proof and its original helper declarations were moved without changing
their text, and both legacy imports and remaining old proofs are kept.
The four light modules and 19 scoped axiom declarations do not replace
a legacy-aggregate or full-library build.
