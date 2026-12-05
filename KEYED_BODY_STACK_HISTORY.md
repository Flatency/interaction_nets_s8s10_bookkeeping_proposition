# Deriving body stack compatibility from a one-copy source history

This slice reduces a real non-direct-beta support obligation without requiring
an empty-stack operand read. It imports the published `NativeKeyedStackEffects`
interface and the preceding actual copied-operand result.

## Structural class and result

`NativeKeyedInputFanHistory.compiled_body_compatible` applies to:

* any closed source and APP/LAPP placement, any actual **beta-only** prefix;
* one actual LAM×DUP− copy, whose old request key decodes to `some name`;
* the copied lambda's body wired to a retained APP result;
* an old retained operand directly wired to that lambda's binder;
* a local `Compiler.SyntaxAt` body certificate in the post-copy graph, an
  actual old operand read, and any actual finite body `Descends` path.

It concludes the existing operand `Compatible` at that descendant's dynamic
stack. There is **no** per-use producer inequality, normalized-effect check,
key-stack equality, empty-stack read, target read, or target term premise.
The body structure can contain arbitrary finite lambda/application syntax
and compiler binder-use trees. The theorem is not confined to a fixed source
or fixed number of uses.

The proof has three substantive parts:

1. Beta consumes no fans and creates none. Actual surviving negative fans
   retain input producer records (`compiled`). Source seed injectivity plus
   `TotalProducerHistory.unique` therefore separates their decoded keys.
   Actual copy producer records give both new fronts the old request key.
   Actual splice geometry makes the only matching negative front point to
   the old APP result (`compiled_app_fronts`).
2. A compiler binder-use path cannot cross an APP result wire: it consists
   only of negative fans ending at a binder. `SyntaxAt`, including its
   intermediate binder-path cursors, is closed under actual reader children.
   Hence every body descendant has an **empty edit list** at the protected
   key (`path_silent`), for arbitrary incoming stacks and lexical contexts.
   This is derived from geometry and syntax, not another path checker.
3. The real installed operand observes only that front key. Its successful
   old read, replayed with other keys cleared, and `requires_present_bits`
   prove zero finite demand on every other key (`operand_demand`). The real
   StackEffects `PathEdits`, `run_iff`, and `compatible_of_uniform` then yield
   compatibility. Unobserved tails are unrestricted.

## Existing reachable client and boundaries

`NativeKeyedBodyStackHistoryRegression` imports the previous closed source
`λh.(λx.(h x) x)(λz.(λu.u u) z)` and its real beta/copy trace. It supplies a
small physical `SyntaxAt` certificate for the retained `u u` body and applies
the general history theorem to **all** descendants, with arbitrary incoming
stack tails for the no-edit conclusion and all operand fuels at least two.
It does not repeat the old root-read proof or manually compose its two use
paths. The previous all-fuel/all-environment empty-operand impossibility and
actual one-physical/two-logical-beta result remain unchanged.

Still required: the old request must decode; the copy must have the stated
APP/use geometry; the post-copy selected body must have a local syntax
certificate. General compiled histories containing earlier copies/COMM need
stronger producer invariants, and bodies whose variable paths cross positive
fans need a larger structural class. We do not derive the local SyntaxAt
certificate for every beta prefix, eliminate the remaining scope/ReadSafe
obligations, prove a whole arbitrary-body beta simulation, or enlarge
`NativeCheckpointCoverage.covered`. Ordinary root readability is not assumed.
The actual history is `RefFire` reachability, not a new public-report admission
theorem. No one-physical-step/one-logical-beta assumption is introduced.

## Validation

With pinned Lean 4.24.0 and the existing cache:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedSyntaxStack S8S10.NativeKeyedInputFanHistory S8S10.NativeKeyedBodyStackHistoryRegression --toolchain-bin "$LEAN424_BIN" --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-body-stack-history.json --toolchain-bin "$LEAN424_BIN" --timeout 120
```

The scoped audit covers 23 public declarations in the three new modules.
Their transitive axioms are confined to `propext`, `Classical.choice`, and
`Quot.sound`. The legacy aggregate, default audit and whole-library build
were not part of this verification.
