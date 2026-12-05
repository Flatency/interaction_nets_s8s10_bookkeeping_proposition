# Exact-source D0 witness at the compiled 14/15 contact

See [return-source-report.md](return-source-report.md) for the report-side ANN exclusion on the single-binder crossing class.
See [report-cores.md](report-cores.md) and [owner-copy-cores.md](owner-copy-cores.md) for the genuine report-Core cuts and the ordinary source-copy report cell entry.

This is a **standalone verification proposal**, based on #18 commit
`9098c7b9c03977a151d12995af1ec862e6348649`, tree
`954d85600e4c4028c491aeadf6858f846c6e01f6`.
It does not claim that the old aggregate imports, the default audit, or the full
library have been rebuilt.

## Result

The fixture is the existing `NativeAnnLastWitness.source`, compiled with its
existing placement. Four actual non-fan steps reach `s4`, with the live positive
14 / negative 15 pair. `NativeCommD0Ann.no_raw_cross` excludes **every** raw
`GeneralPortReference` report with an occupied off-diagonal cell, including
incomplete reports and arbitrary legal marked source scripts. It covers the
whole raw union, not only `SparseBindingEvidence`.

The source beta at `[body,body,body]` supplies an actual diagonal table.
`NativeCommD0Ann.confirmed_report` proves its confirmation against the entire
raw union. The new `NativeCommD0Lift` uses the **original** generic
`CompleteKeyReference.report_iff`, together with a name obtained from actual
producer history (`CompleteMeetingKeys.resident`), to prove:

- `justifies_iff b`: at that actual pair,
  `Justifies (reader (lift GeneralPortReference.meaning)) source s4 14 15 b`
  holds exactly when `b = true`;
- `public_ann`: the actual fifth step is a source-justified ANN;
- `public_prefix_ann`: the same five recorded frames form a public trace under
  `D0 = lift GeneralPortReference.meaning`.

The fixture's fixed oracle is used only to specify the existing native frames.
It is not treated as the public source rule. The public conclusions use `Fires`
and the actual full report definitions. This resolves this one same-key contact;
it is not a universal same-key theorem or a general decoder-totality theorem.

The follow-up module `NativeCommD0PublicRead` consumes that actual public
edge with the generic `NativeFanPublicTrace.root_equiv_step` theorem. Its
gate uses the original retained producer keys. It derives the successful
post-ANN reader result from the pre-read rather than evaluating the post-net.
For contrast, the exact alternate COMM is a real `RefFire` but not a
`Fires` edge under D0, and it destroys the finite read of the same result.
All of these conclusions concern this single actual contact.

## Genuine Core cuts

Seven Core modules move existing declarations, retaining their namespace,
statements and proofs. `core-extraction.json` records eight exact source spans.
The old files retain their old imports and remaining declarations, and import
the new Core. The eight previously checked D0 proof files are byte-for-byte
unchanged. Only `NativeCommD0Lift.lean` adds a new mathematical proof here.

The complete-key Core target has a closure of 188 modules, **zero declaration
projections and zero remapped imports**. It has been checked independently,
including transitive axioms of `old_key_eq` and `report_iff`. All its generated
source files equal the actual repository files. The old compatibility
aggregates remain unverified: their retained example imports still lead to the
large legacy dependency chain.

## Why a standalone profile remains necessary

The untouched `GeneralPortReference` aggregate has a 991-module closure.
At this baseline, exact source and dependency matching against the available
caches would require 609 recompilations. Report definitions are interleaved
with unrelated examples and global coverage results across many files.

`declarations.json` is a source-range manifest for 75 original modules. It
contains hashes and source coordinates, not replacement Lean definitions.
The verifier rejects source drift, extracts the specified **original text**, and
adds only namespace/open/import scaffolding. Existing import edges to the new
Cores are redirected. Generated files stay under the requested isolated output
path; no same-named shadow Lean files are installed into `S8S10/` or committed.
This is explicitly an alternate declaration profile, not a claim that Lean has
compiled the old whole modules or that text extraction proves arbitrary import
compatibility. No axiom, sorry, alternate classifier or simplified report
predicate is supplied by the profile.

The final D0 closure contains 280 modules: 169 reused only after recursively
matching that cache's own dependency source, and 111 compiled in the isolated
profile. The package is pinned by the repository to Lamping commit
`935e193d1eda846c580f21f1b288277bb18d9d61`, Lean 4.24.0. The configured package
cache was checked against that commit and toolchain.

## Reproduction

From this checkout, run the dedicated entry point:

```sh
python3 scripts/verify_d0.py \
  --toolchain-bin /path/to/lean-4.24.0-linux/bin \
  --output /tmp/s8s10-d0-profile-recheck \
  --package-lib /path/to/pinned-lamping/.lake/build/lib/lean
```

`--cache SOURCE_ROOT:COMPILED_LIB` arguments are optional optimizations; supply the pinned Lamping
package's compiled library through `--package-lib`. Caches are linked read-only,
never deleted, moved or copied. The script writes only its isolated output,
compiles one module at a time with `LEAN_NUM_THREADS=1`, and promotes warnings
to errors. Every uncached target is checked by Lean, not by a simulator. A
per-module 90-second bound prevents following a new resource bottleneck.

`result.json`, `plan.json`, per-module logs and `axioms.log` record the evidence.
The profile audit contains 35 declarations and rejects every transitive axiom
except `propext`, `Classical.choice`, and `Quot.sound`. The report explicitly
sets `full_library_passed` and `aggregate_compatibility_checked` to false.
Use a fresh output directory when changing cache choices; existing links are
never removed. Resuming the same configuration reuses passed outputs only when
the target's complete dependency-source hash still matches.

For the actual Core target, use a separate output and
`--target S8S10.CompleteKeyReferenceCore`; the same entry point then checks only
the original Core source closure and its two bridge axioms. The target source
is always scheduled for a check on a fresh run.

The default target above audits 45 declarations. To also check the
public-read transfer and the alternate-COMM contrast, add
`--target S8S10.NativeCommD0PublicRead` and use a fresh output directory.
That complete profile audits 50 declarations.

## Remaining integration boundary

The repository's ordinary `scripts/verify.py modules S8S10.NativeCommD0Lift`
and default audit were **not run**, since that command follows the untouched
heavy aggregates. Neither does this candidate change the default entry or
`scripts/axioms.json`.

The next reviewable integration step is to approve the exact report-definition
cuts recorded in the manifest, move those declarations into genuine Core files
with compatibility imports, and then build the ordinary target. Alternatively,
rebuild the original dependency chain using the same real source or verified
same-source cache. The independent generated profile is the reproducible
standalone option pending that decision; it is not an excuse to replace the
public report predicate or mark the aggregate as passed.
