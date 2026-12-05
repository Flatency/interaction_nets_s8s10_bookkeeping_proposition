# Actual erasure and keyed root readback

`NativeKeyedErasure.fire_forward` proves any actual erasure preserves a
successful finite keyed root read, at the same fuel and incoming context.
A fired pair qualifies when its positive node is ERA+ or its negative node
is ERA−. It need not lie in a component disconnected from the root. The
theorem is forward: it does not claim equivalence of failures.

The read-tree proof examines the actual previous wires. An eraser itself
always blocks a read. With ERA+ opposite an APP, negative fan, or unary
demand, trying to read that retired negative node necessarily attempts its
blocked principal. With ERA−, the old positive principal is paired to
the eraser and cannot be entered from an outside cursor. The only other
semantic lookup on a retiring lambda would require its binder in the old
lexical environment, but a successful traversal from the root has never
entered that lambda. This is proved as a recursive environment invariant,
rather than assumed at arbitrary caller environments. All reached nodes
and wires therefore survive, with unchanged actual producer keys.

`NativeKeyedErasureTrace.compiled_conversion` adds every erasure as zero
source beta steps to the existing shape-preserving, direct-beta and
supported non-direct-beta trace class. The conversion still uses the
original ordinary `ReadsRoot` at the endpoint. No public fan-pair permission,
general copying or unrestricted non-direct beta support is supplied.

The compiled fixture wraps the existing closed copied-window example
`W` as `λx. (λq. W) (λy. y x)`. The discarded argument still lies in
the root's ordinary graph component via the x binder. Four real wires
witness the path from root to the erased lambda. After inner beta and
LAM-copy, the ordinary reader fails at all fuel both before and after
`LAM16 × ERA−15`. The keyed post-read is derived at the original fuel
from the general theorem, not computed. The four actual native frames
use a fixed oracle; this example is not a public source-report result.

Check the three modules and eight scoped declarations using pinned Lean
4.24.0:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedErasure S8S10.NativeKeyedErasureTrace S8S10.NativeKeyedErasureRegression --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-erasure.json --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

Only this scoped proof slice was checked. No default audit or full-library
verification is claimed.
