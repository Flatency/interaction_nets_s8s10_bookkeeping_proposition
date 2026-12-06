# Ordinary report-cell semantics after one source beta

Base: `62c0add42a02e277b4c872b096853a456347547c`, tree
`50dffa532008e04b9d56606acd7527825923be00`. Its checkout is preserved.

## Minimal semantic dependencies

The declaration-level chain needed by the original `owner_after_copy` is:

```mermaid
graph TD
  Cell[VariablePortReference.cell_after_copy] --> Mem[VariablePortReference.mem_cell]
  Cell --> Owner[VariablePortReference.owner_after_copy]
  Owner --> Under[DynamicBinderPorts.under]
  Owner --> Born[RepeatedLocalHistory.subtree_after_step]
  Owner --> Mark[Development.mark_after_inst]
  Owner --> History[Reach.exists_run, run_append, reach_of_run]
  Owner --> Words[SourceMarkWords.preserves, initial_free, address_of_read]
  Owner --> Arg[LexicalSubterm.argument_owner_after]
  Arg --> Lex[binder_iff, under_iff, external_iff and private structural lemmas]
  Arg --> Erase[CompiledIdentityWindows.erased_subtree]
  Arg --> Copy[CopiedSourceBinder.binder_after, enclosing_event]
```

`DynamicBinderPorts.under` only transports a mark through a subtree address. It
requires neither `Fork`/`Label`, native RHS decoding, `findUse`, nor dynamic
four-port windows. Extracting only this theorem avoids bringing that separate
native interpretation into the source-copy entry.

`LexicalSubterm` is a coherent generic semantic proof layer, so its original
namespace body is moved intact. Its `CompiledIdentityWindows.erased_subtree`
dependency is a generic erasure theorem despite its module name; it is not a
test fact. `CopiedSourceBinder` supplies the actual internal/external binder
substitution proofs. These real dependencies are retained.

The old route through `DynamicBinderPorts` imported the compatibility
`SocketCausality` entry, then `CopiedSubtreeWires`, `PropagatedSocket` and
`SpreadCopyPairingSpec`. That route reaches spread/nested-projection example
certificates but supplies nothing needed for the structural `under` theorem.
The old `VariablePortReference` also imports body-return and graph-replay theory;
those are needed by its remaining theorems, not by `owner_after_copy`. No claim
is made that all older mixed theory/example modules have been eliminated from
the common base. They were not rebuilt or recursively split for this task.

## Actual source changes

- `DynamicBinderPortsCore`: the original `under` theorem, unchanged.
- `LexicalSubtermCore`: all original lexical-subterm declarations and proofs,
  unchanged; imports the small mark-transport Core and `CopiedSourceBinder`.
- `VariablePortCopyCore`: the original `owner_after_copy` theorem, unchanged;
  imports `VariablePortReferenceCore`, `LexicalSubtermCore`, and the real
  `SourceHistoryPrefix.run_append` theorem.
- `VariablePortCopyCells`: a new small composition of `mem_cell` with
  `owner_after_copy` that reaches the actual report-cell constructor.

`owner-copy-extraction.json` records the three exact moved source spans. Each
old file retains every original import and all non-moved text, adding one Core
import. All nine D0 proof blobs are unchanged. The default library entry and
default audit manifest are unchanged.

## Directly importable theorem

Import `S8S10.VariablePortCopyCells`. The new
`S8S10.PortOrigin.VariablePortReference.cell_after_copy` states:

Given an actual marked source beta `s → u`, an actual substituted use `v`, its
mark `x`, an argument occurrence `q` with mark `y`, the old lexical owner `a`,
and a supplied membership of `Lineage.inserted x y` in both selected port arms,

```text
(Lineage.inserted x y, z) ∈ ports.cell u i j
  ↔ markAt u (match binderAt arg.erase q with
       | some b => cut ++ (v ++ b)
       | none   => a) = some z.
```

Thus an internal binder follows its argument copy; an external binder stays at
its enclosing owner. The proof connects the existing cell definition to the
existing source semantics. It does not assume the post-step owner equality or a final read
value. Membership in the port arms is an explicit premise; no native port
parser, ForkKey correspondence, COMM rule selection, or compiled reachability
of that membership is proved by this theorem.

The ordinary Core closure is 188 modules; the report-cell entry adds one module.
Both have zero projected declarations and zero remapped imports. Fixed Lean
4.24.0 checked the real source and seven transitive-axiom entries for the cell
entry. Only `propext`, `Classical.choice`, and `Quot.sound` occur.

## D0 preservation and remaining boundary

The D0 five-step public ANN trace passed again, with 44 applicable audit entries.
Its exact-source profile has 283 modules and 72 remaining projected modules.
The last `VariablePortReference` projection has been removed: its users now
import `VariablePortCopyCore`. The whole D0 result is still a standalone-profile
result, not yet an ordinary-import certificate.

Removing implicit transitive imports exposed two real dependencies elsewhere:
`VariableCopyBirth` uses `LampingProjection.descend`, and `AffineReturnPorts`
uses `DynamicBinderPorts.findUse`. Their profile scaffolds now explicitly
import those original modules. No declaration body or classifier was replaced.
The small ordinary source-copy entry does not import either of those extra
report branches. The first D0 attempt correctly failed on the missing
`findUse`; the subsequent run passed after this import repair.

Old compatibility aggregates, the default audit, and the full library remain
unrebuilt. No heavy entry was run and no cache was deleted, moved or copied.
The source-site-to-ForkKey bridge is outside this slice.

## Reproduction

To check the unprojected report-cell boundary and its seven scoped
declarations under Lean 4.24.0:

```sh
python3 scripts/verify_d0.py \
  --toolchain-bin /path/to/lean-4.24.0-linux/bin \
  --output /tmp/s8s10-owner-copy-cells-check \
  --target S8S10.VariablePortCopyCells
```

On the isolated build, that target uses original Lean imports and
declarations only. For the still-standalone complete D0 report or
public-read client see the separate targets in [README.md](README.md).
