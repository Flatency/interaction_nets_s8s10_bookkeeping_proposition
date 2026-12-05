# First report-Core increment

Base: `d24fd15eecadfaf99f32b2a6326399a3bb0ff5b9`, tree
`e071595b5d770c53db6db5500a7544076147fc93`. That checkout and all nine D0 proof
blobs are preserved. This increment contains three declaration cuts:

| Actual Core | Original declarations moved | Original import entry retained |
| --- | --- | --- |
| `VariablePortReferenceCore` | `Ports`, lexical `owner`, observations, report consistency, `owner_iff` and its private lookup proof | `VariablePortReference` |
| `PositiveReportSupportCore` | `confirmed`, `OffDiagonal`, selection/consistency and coverage-loss theorems | `PositiveReportSupport` |
| `DescendantWindowSpecCore` | report union `add` | `DescendantWindowSpec` |

`report-core-extraction.json` records four original source spans. Each span is
byte-identical. Each old file equals its previous text with exactly those spans
removed and one new Core import added. Every old import is retained; public
names, statements and proof terms' source text are unchanged. The new
`SourceReportObservationCore` is an optional ordinary import collecting these
three Cores. The default entry is unchanged.

These were shared bottlenecks in the preceding D0 profile: respectively 58,
27 and 28 other modules transitively imported their old modules. The new Cores
can be used independently of those legacy aggregate import surfaces.

## Checked boundaries

1. **Actual ordinary import:** the three new Cores and
   `SourceReportObservationCore` have a 188-module closure with **zero source
   projections and zero remapped imports**. All generated source texts used for
   the build equal the actual checkout files. Five representative declarations
   passed transitive-axiom checking. A direct Lean invocation on the actual
   `S8S10/SourceReportObservationCore.lean` also passed with warnings as errors.
2. **Preserved D0 result:** the original complete-key public ANN and five-step
   trace passed again in the updated exact-source profile. Its closure is 282
   modules; 59 lightweight modules were checked after the cut, using existing
   caches for the rest. All 40 profile audit entries passed. No D0 theorem was
   rewritten to accommodate the extraction.
3. **Remaining boundary:** full D0 is still a standalone result, not yet an
   ordinary-import certificate. The manifest has fallen from 75 to 73 projected
   modules. `VariablePortReference` projects only `owner_after_copy`; all its
   common source observations now come from the real Core. The old compatibility
   aggregates, default audit and full library were not rebuilt.

Every audited axiom is among `propext`, `Classical.choice`, and `Quot.sound`.
The pinned toolchain is Lean 4.24.0. No cached directory was deleted, moved or
copied. Existing caches were only linked after recursive source matching.

## Reproduction

To check the ordinary report-Core boundary and five scoped declarations
under Lean 4.24.0, run:

```sh
python3 scripts/verify_d0.py \
  --toolchain-bin /path/to/lean-4.24.0-linux/bin \
  --output /tmp/s8s10-report-cores-check \
  --target S8S10.SourceReportObservationCore
```

The generated source for this specific target is byte-identical to the
actual repository sources (no source projection and no import remapping).
To test an ordinary direct import after that build, set `LEAN_PATH` to
the build's `lib` directory and check `S8S10/SourceReportObservationCore.lean`.

For the full D0 witness and public-read client, use the separate standalone
target and pinned package instructions in [README.md](README.md).

The next local cut is concrete: `owner_after_copy` still imports the original
`DynamicBinderPorts` and `LexicalSubterm` proof layers. Their generic declarations
can be extracted onto `SocketCausalityCore`, then this last owner theorem can
join the genuine observation layer. The independent source-site-to-ForkKey
bridge is not part of this increment. The public D0 edge still requires the
remaining report constructors to receive the same treatment, or verified
same-source builds of their original aggregates.
