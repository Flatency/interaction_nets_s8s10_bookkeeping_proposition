# Original D0: final two ANNs and ordinary termination

This increment is based on `670f9def72e6bf51f50dcef5be4f791e86eac827`.
It preserves the confirmed twelve-step prefix, the literal suffix schedule,
the entire original report union and the lifted public reader.

`RepeatedFinalAnnShapes.state false` is the exact old state before suffix
move 18, ANN 58/59; `state true` is before move 26, ANN 65/66. Suffix offsets
are zero-based, starting at `RepeatedSuffixCandidate.start`. Actual producer
origins identify these contacts with the second and first f calls respectively.
The shape theorems use recovered retained producer IDs and their full trees.
No inferred equality of compressed runtime keys is used as source evidence.

Both contacts are binder/body fronts on a copied identity lambda. They carry
the same inner x-use partition. `SeparatedBodyReportUnion.no_cross` handles
arbitrary nested request-owner and object histories: actual decoded fronts,
lexical binder agreement and disjoint use groups exclude crossing wires on
all legal source histories. It covers scoped grouped reports, full and partial
sparse reports, and the original PortHistory start/body reports. Its `Silent`
premises are concrete decoder failures for the other original branches;
`RepeatedFinalAnnShapes` proves all of them at both real contacts. There is no
assumed choice of ANN and no enumeration of arbitrary terms or all histories.

For each contact a three-step source history (outer beta, selected callee beta,
inner duplicating beta) exposes both identity copies and supplies a nonempty
diagonal report. Confirmation against the entire raw union establishes ANN.
Complete names are computed from the exact retained producer histories, and
the original complete-key lift gives `public_choice` and `public_ann`.

`requests_actual` identifies the full pending pre-states, not only their IDs.
`all_reports` discharges the existing suffix obligations, and `ordinary_halt`
proves a 39-edge `Schedule.Trace (SourceTableSemantics.Fires reader source)`
from the original compiled initial state to the fixed terminal whole net.
The endpoint's well-formedness, readback `λh. h I I`, and source normal-form
proof remain the existing `RepeatedSuffixCandidate.finish_wellFormed`,
`finish_read`, and `source_normal`. This is one exact original public example,
not a general normalization or COMM soundness theorem.

## Verification

Pinned Lean: 4.24.0. Run the unchanged standalone verification entry point:

```sh
python3 scripts/verify_d0.py \
  --toolchain-bin /path/to/lean-4.24.0/bin \
  --output /tmp/s8s10-final-ann-recheck \
  --cache /path/to/verified-cache/source:/path/to/verified-cache/lib \
  --package-lib .lake/packages/lamping/.lake/build/lib/lean \
  --target S8S10.RepeatedFinalPublicAnn --timeout 210
```

Omit `--target` and choose a fresh output path to check the unchanged default
D0 target. Existing caches are read-only and recursively source-checked.
The three new modules are byte-exact, unprojected source in this profile.
The audit rejects every transitive axiom except `propext`, `Classical.choice`,
and `Quot.sound`. The exact-source standalone profile is the checked boundary;
the old aggregate entry and full library are not certified here. No existing
proof modules, extraction profile, runtime rules, or default entry are edited.
