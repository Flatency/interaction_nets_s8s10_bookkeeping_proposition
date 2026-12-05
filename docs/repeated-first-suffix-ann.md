# Original D0: the first remaining Repeated ANN

This increment is based on commit
`4f4f87c2a7e153044f58ed5dbffca3041ae8076c` (tree
`be2e06e3b0ea53a359bab2ffa4532c0cf80219ee`). It leaves that committed
source tree, the original D0 definitions, the existing suffix, and all old
verification outputs unchanged.

`RepeatedFirstPublicAnn.no_raw_cross` proves that **every** original
`GeneralPortReference.raw` report at the actual 41/36 contact has empty
crossing cells. This includes partial reports and reports selecting no patch.
Together with the previously verified real input-graph diagonal report,
`public_choice` proves ANN is publicly justified. `no_raw_comm` excludes a
raw COMM choice. No oracle or equal-key assumption supplies this decision.

The proof closes the previously live branches as follows:

- `RepeatedFirstAnnCells.native_no_cross`: a successful input-graph/history
  owner answer is the actual lexical owner in the reachable marked snapshot.
  Its marked path must be a prefix of the variable's marked path. The two
  off-diagonal arms have different first f-use coordinates, ruling this out.
- `RepeatedFirstAnnCells.copied_no_cross`: decode the actual positive and
  negative dynamic pins, resolve their actual successor marks, and use their
  common descendant position. Source scope order forces equal first copying
  uses, contradicting the two different original f uses.
- `RepeatedFirstAnnLocal.local_no_cross`: successful residual relocation is
  injective on original use addresses. Any wire common to two fresh copied
  subtrees has the same first use. Thus off-diagonal relocation cannot yield
  an occupied cell. This argument does not enumerate source histories.
- The input-graph report is fixed and diagonal; the other original raw
  branches fail their actual decoders. In particular, the recursive
  PortHistory branch remains absent at this concrete key.

`RepeatedFirstCopyScope` contains reusable positive owner-answer, scope,
copy-root, and marking lemmas. All four new modules use ordinary imports of
existing declarations. The standalone profile's extraction manifest and
import remapping are unchanged; none of these new files is projected.

`public_ann` is the actual next native edge with the unchanged original
reader. `public_prefix` gives an **eleven-edge public trace** from the
compiled input. `remaining_reports_iff` removes the proved first obligation
from the previously checked 39-edge terminating candidate. Exactly three
ANN obligations remain: **40/37, 58/59, 65/66**, each at its unchanged full
candidate pre-state. No unconditional whole-net halt is claimed yet.

Verification uses fixed Lean 4.24.0 and the user-facing script:

```
python3 scripts/verify_d0.py \
  --toolchain-bin /path/to/lean-4.24.0/bin \
  --output /tmp/NEW_OUTPUT \
  --package-lib /path/to/lamping/.lake/build/lib/lean \
  --target S8S10.RepeatedFirstPublicAnn --timeout 210
```

The target closure has 325 modules, with six added representative transitive
axiom checks (90 checks total). The unchanged default D0 target has 45 checks.
This verifies the exact-source standalone profile, not the legacy aggregate
entry or the whole library. No cache is deleted, moved, or copied.
