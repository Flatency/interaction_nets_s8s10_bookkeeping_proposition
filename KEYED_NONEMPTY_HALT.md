# An ordinary halt after the real nonempty-operand beta

The existing closed example has a three-frame prefix ending with a
non-direct beta. Its old operand cannot read at empty stacks, but both
actual occurrences read at their own branch stack. The previous
development proof requires two source beta contractions at that frame.

This increment verifies a fixed **18-frame native extension**. It reaches
an entirely stopped graph, and the original ordinary reader obtains
the de Bruijn form of `λh. h (λz. z z) (λz. z z)`. No keyed-only terminal
observation is needed. Three explicit contextual beta contractions prove
conversion from the original source, independent of the schedule proof.

The extension has exactly three pairing decisions. The named-key
oracle specifies the candidate native frames, not their public approval.

| State and exact active pair | Choice that needs an original public report |
|---|---|
| `r3`, 14/11 | COMM |
| `r5`, 23/15 | ANN |
| `r6`, 19/22 | ANN |

For any reader, supplying these three specific `Justifies` facts turns that
same recorded prefix into an original public trace. Its endpoint is then a
public ordinary halt and every successful ordinary observation is beta
convertible to the source. The other 18 total frames need no pairing
report; the no-active-pair proof is for the whole graph. The unchanged coverage
predicate is false: the second frame is a lambda copy in the rooted
component after the first beta. Its exact definitions and characterization have
a lightweight import, `NativeCheckpointFrames`.

This does not assert that all three reports exist for D0 and does not
prove general public coverage, candidate correctness, or a scheduling
guarantee. It isolates a fixed end-to-end regression without treating
`RefFire` as `Fires`. Lean 4.24.0 and 14 scoped axiom checks.
