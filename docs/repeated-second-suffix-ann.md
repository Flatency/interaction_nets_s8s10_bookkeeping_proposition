# Original D0: second suffix ANN 40/37

This increment starts from the confirmed eleven-edge public prefix in
`RepeatedFirstPublicAnn`. It leaves that prefix and its source files unchanged.
`RepeatedSecondPublicAnn.public_ann` proves the next actual edge, ANN 40/37,
under the original `CompleteKeyReference.lift GeneralPortReference.meaning`
reader used by `RepeatedBirthPublicComm`. `public_prefix` has length twelve.

The proof recovers the actual retained producer key and obtains its full name
from the existing public prefix. The computed input report supplies a diagonal
ANN witness. The separate `no_raw_cross` theorem covers the entire original
raw-report union, including incomplete reports: native binder/variable cells
use lexical owner prefixes; dynamic copied pins reuse the established source
copy fences; the residual-cut branch uses `SingleUseCutFence.no_cross`.
The other branches are ruled out by their actual producer decoders.
Confirmation and the complete-key lift then give the original public step.
The constant-true native firing witness inside `public_ann` only supplies its
mechanical edge; it does not replace the public reader or its report proof.

`SingleUseCutFence.no_cross` is generic in the source, graph and key. Its exact
hypothesis is a decoded subtree window with one shared object and two distinct
singleton source uses. Relocation and the first copy coordinate force disjoint
cross cells on every legal source history; report completeness is not assumed.
The old private proof is preserved. No applicability to the later identity
contacts is asserted without establishing their window hypotheses.

`remaining_reports_iff` reduces the unchanged 39-edge halting candidate to
exactly the original report obligations at 58/59 and 65/66 (`remaining_ids`).
This increment does not prove unconditional whole-net termination.

## Reproduction

Use pinned Lean 4.24.0 and the exact-source standalone verifier:

```sh
python3 scripts/verify_d0.py \
  --toolchain-bin /path/to/lean-4.24.0/bin \
  --output /tmp/s8s10-second-ann-recheck \
  --cache /path/to/verified-cache/source:/path/to/verified-cache/lib \
  --package-lib .lake/packages/lamping/.lake/build/lib/lean \
  --target S8S10.RepeatedSecondPublicAnn --timeout 210
```

The original default target is checked separately by omitting `--target` and
choosing a different output directory. The verifier checks cache source
compatibility recursively and audits transitive axioms against only
`propext`, `Classical.choice`, and `Quot.sound`. Four new modules are ordinary,
byte-exact source in this profile; no projection configuration, runtime rule,
report definition, global specification, or default entry point is changed.
This checks the exact-source standalone profile, not the old aggregate import
or the full library.
