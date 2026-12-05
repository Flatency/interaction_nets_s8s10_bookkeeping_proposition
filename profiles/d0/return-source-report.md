# Source-report meaning of a single-binder body return

Base: `f9aa1c2fb07ca95b4ce3b841183231050e35ec7a`, tree
`70e93f019ffc5d5dabd88c958b95a76258906d25`. Its checkout is preserved.
This connects the existing source-copy semantics to an actual return-report
branch. No runtime rule or ForkKey equality is assumed or changed.

## Shared interface with runtime ancestry

Use the original `MultiOwnerBodyReturn.Window f s u` and original test
`BodyReturnPorts.singleBinder f.body = true`. This class requires every variable
leaf of the object body to belong to its decoded object lambda. Nested syntax
is allowed; variables owned by other binders are excluded. The window checks
only the input side of a real source beta: redex, caller, object lambda, leaf
marks, and the index/mark of each request use.

The runtime side supplies:

1. Actual `ProducerBindingTransport.key r positive negative = some k`, plus a
   `CompleteMeetingKeys.key` witness for the lifted public entry.
2. `MultiOwnerBodyReturn.fromKey t r.initialNet k = some f`.
3. `run (initial t) ps = some s` and `w : Window f s u`.
4. `singleBinder f.body = true`.
5. For the crossing conclusion: `m ∈ f.row.uses.get i`,
   `m ∈ f.col.uses.get j`, and `i ≠ j`.

The checkpoint/public bridge additionally requires `t.Closed`. The crossing
proof finds a variable leaf in the finite body itself. No leaf-address list,
post-state owner, successful observation, final readback or current pairing
choice is assumed.

Item 2 uses the **original** parser. It recognizes positive APP-return and
negative LAM-body front origins (both auxiliary index 1), checks the original
APP/LAM wire, matching object-mark histories, application-shaped body, decoded
request marks and equal callers. These checks are not inferred from address
lists. Producer names retain prior actual actions; no claim of independence
from previous oracle choices is made.

```mermaid
graph TD
  A[Actual producer names and fromKey decoding] --> B[Existing Focus and request arms]
  C[Legal source prefix and Window] --> D[Source beta owner transport]
  E[Existing singleBinder check] --> D
  B --> F[Actual return cell]
  D --> F
  D --> G[Coverage of all four arms]
  G --> H[VariablePortReference.reports]
  H --> I[LampingCheckpointWires.reports]
  I --> J[GeneralPortReference.raw]
  F --> K[Off-diagonal binding]
  J --> K
  K --> L[No confirmed ANN, including lifted public reader]
```

## Precise theorems

In `BodyReturnCopyCells`, `Window.owner_at_return` proves the owner of the
returned variable is `Lineage.inserted m f.owner`. `Window.cell_at_return`
derives both memberships using the original `arm/mem_arm` enumerator and proves:

```text
(Lineage.inserted m (BodyReturnPorts.leafMark f.owner p),
 Lineage.inserted m f.owner) ∈ (ports f).cell u i j.
```

`Window.covers_at_return` proves coverage of all marks on all arms, including
unilateral marks. `Window.report_at_return` constructs the existing
`VariablePortReference.reports D ... (ps ++ [w.cut])` when its decoder returns
these ports. Post-state coverage is derived, not supplied as an assumption.

In `BodyReturnPublicCell`, `checkpoint_of_source` uses the original input-graph
`input_cell` theorem to construct the original checkpoint report. `raw_report`
instantiates the original return decoder and inserts this report through
`BinderReturnReference.direct` into the complete `GeneralPortReference.raw`
union. `crossing` proves raw off-diagonal occupancy from one shared opposite-arm
use. `excludes_public_ann` excludes confirmed ANN. `excludes_lifted_contact`
uses the original `CompleteKeyReference.report_iff` to exclude
`Justifies (reader (lift GeneralPortReference.meaning)) ... true` at the named
pair. This is a conclusion about the selected public reader.

These are conditional source-report connections. No concrete compiled native
prefix or public-rule counterexample is constructed. The runtime thread must
prove its decoding, window and shared-use premises. No compressed ForkKey
equality follows here. An occupied crossing forbids ANN; it does not alone
establish a complete COMM report or a firing.

## Source preservation and checked boundaries

`BodyReturnSourceCore` collects five byte-identical original spans: Request,
body-leaf/single-binder primitives, Focus, and the original return arms, ports,
Window, window lemmas and HasWindow. Four old files retain all old imports and
remaining text and import this common Core. The original fromKey, decode,
public raw definitions and runtime code are unchanged. Exact spans are recorded
in `return-source-extraction.json`. All nine D0 proof blobs are unchanged.

- Ordinary `BodyReturnCopyCells`: fixed Lean 4.24.0, 191 real-source modules,
  zero projections and zero remapped imports; 11 applicable axiom checks passed.
- Public `BodyReturnPublicCell`: exact-source profile, 269 modules;
  21 applicable axiom checks passed. Old report aggregates were not rebuilt.
- D0 regression: the original five-step public ANN trace still passes;
  45 applicable axiom checks passed.

All audited axioms are among `propext`, `Classical.choice`, and `Quot.sound`.
The public bridge and full D0 remain standalone-profile results. Their old
ordinary-import aggregates, default audit and full library were not rebuilt.
No cache was deleted, moved or copied; only source-compatible artifacts were
linked. Default library and default audit entries are unchanged.

## Reproduction

The ordinary source report target is `S8S10.BodyReturnCopyCells`. The
standalone public bridge target is `S8S10.BodyReturnPublicCell`; it also
needs the pinned Lamping library specified in [README.md](README.md).

```sh
python3 scripts/verify_d0.py \
  --toolchain-bin /path/to/lean-4.24.0-linux/bin \
  --output /tmp/s8s10-return-source-recheck \
  --target S8S10.BodyReturnCopyCells
```

Use a separate output directory for the public profile and for the
existing D0 public-read check.
