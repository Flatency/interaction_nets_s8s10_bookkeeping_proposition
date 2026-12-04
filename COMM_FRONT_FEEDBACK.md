# Local COMM readback with front keys

This candidate stacks on Draft #15 at
`4763ce86bb94e5097b794a813d6433247d8d46ee`. It adds two opt-in modules:
`S8S10.NativeCommFrontRead` and `S8S10.NativeCommFrontFeedback`.
Their Lean blobs are unchanged from verified candidate
`3b090fe2ac06ede04f0e9d312fe371ba9336cc23`.

The hypotheses include a genuine COMM `RefFire`, a well-formed old net,
successful retained-tree/key readings, distinct old keys `p` and `q`, and
negative decoded `front=true`. The new row/column keys and physical wires
are derived from the actual installer; no post-read result is assumed.

- `crossing`: the old push-q/pop-p and new pop-p/push-q crossings preserve
  the complete context, reaching corresponding positive interfaces.
- `feedback_crossing`: for the actual P0--N0 auxiliary feedback wire,
  exterior entrance N1 and p stack `0^n1 ++ tail`, both readers take
  `2*(n+1)` transparent hops to corresponding P1 interfaces. The final
  p stack is `tail`; q gains `0^n1`; all other stacks are unchanged.
- `outcome`: every finite p stack either exhausts along this feedback
  channel (both readers fail at every fuel), or reaches those interfaces
  with the same complete context. The disjunction need not be exclusive
  when the exterior continuation itself blocks.

This proves local single-feedback behavior, not general whole-root
preservation. It does not cover `front=false`, equal keys, all auxiliary
matching shapes, or universal reachability/decoded-front conditions.
The larger `requestAt.front`/`live_level` bridge is not rebuilt here.
Old and new exit node handles differ; the actual route proves their
interface correspondence. `drain_read` supplies a stack-dependent fuel
offset for each reader's own continuation, not equality of arbitrary
exterior continuations.

The next step is to derive interface transitions from general splice
geometry and construct a stack-dependent simulation. COMM feedback
cannot use ANN's global four-hop bound.

## Verification

Use the pinned Lean 4.24.0 toolchain through the public verification entry:

```bash
python3 scripts/verify.py modules S8S10.NativeCommFrontRead S8S10.NativeCommFrontFeedback
python3 scripts/verify.py audit
```

If needed, append `--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`
to each command. The default audit includes `crossing`,
`feedback_crossing`, and `outcome`, preserving all prior entries.
These checks cover the requested modules and default audit, not the full
library. Neither the default Lean import entry nor the global specification
is changed.
