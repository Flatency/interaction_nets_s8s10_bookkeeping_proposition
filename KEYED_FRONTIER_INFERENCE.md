# Infer the exterior of a finite keyed beta frontier

This slice removes all exterior retention checks from the previous
`NativeKeyedBetaFrontier.SupportedFrontier` interface. It imports the actual
frontier/body/read semantics and uses actual `RefFire` and retained producer
keys. It does not add an alternative reader or assume a desired post-read.

`root_exterior`: for **any** well-formed native net, an actual active LAM/APP
pair and a successful finite keyed root read imply `Exterior`. At each old
cursor before the first selected APP on a branch, its entry survives and the
consumed lambda owner is absent from its environment. Every nonselected head
is retained. At the selected APP, entry survival and environment exclusion
still hold, then traversal stops. Other physical owner IDs may repeat; stacks
are the actual `rawMove` successor stacks. This theorem is not restricted to
compiled histories. For a reachable compiled state its well-formedness comes
from `compileRoot_wellFormed` and repeated `RefFire.wellFormed`.

The key local argument is `exterior_head`: consulting the consumed lambda's
principal would, by unique wiring and the active pair, force the current entry
to be the consumed APP principal. Consulting its binder would require that
lambda in the environment. Both contradict the propagated exterior facts.
Consulting the consumed APP can succeed only at its result, precisely the
selected frontier. `children_away` transfers surviving entries through every
actual lambda/application/fan-follow move. Induction is on reader fuel, with
no sink-only tree-size claim or global owner-freshness hypothesis.

`root_frontier_iff` proves that under these premises the old full frontier
predicate is equivalent to the new `Bodies` predicate. Its finite `check`
inspects **only** the selected old body/argument obligations; it performs no
post-net read. This is exact relative to that sufficient interface, not a
necessity theorem for beta semantics. `root_develop` uses it to construct the
post-read and `Steps Term.Beta (count ...) t u` for the actual physical firing.
Counts are old outermost-frontier occurrences, not physical step counts. The
selected occurrence's entire installed subtree is handled by the existing
`firing_occurrence`; its interior is not also contracted by this induction.

`bodies_of_zero` and `zero_preserves` give a stronger special case: if the old
frontier count is zero, no body support is required at all. The actual firing
preserves the old root term. Regression reuses the already compiled connected
zero and shared-two histories and the original LAM-copy `s2 -> s3` history.
Only old reads, residual body support (for positive counts), and old counts
are inputs. Exterior support and post-reads are derived. In the copied case
the ordinary root fails at every fuel (`copied_ordinary_unreadable`), whereas
the actual retained-key read succeeds. No early ANN or altered report occurs.

Remaining history obligations are now inside the selected body: retained
non-cut heads, selected binder-use survival, compatible argument/use stacks,
argument `ReadSafe`, and exact `RenameSafe` index transport, plus the non-cut
body-root seam. Child-away guards there have the existing local derivation,
but this slice leaves that interface unchanged. Neither successful keyed
reading nor this exterior theorem establishes those body conditions for all
histories. Direct identity has existing separate coverage; its rejection by
this body-seam branch is not a semantic counterexample.

For intervals ordinary reading cannot traverse, apply this theorem at each
keyed-readable beta checkpoint and add the logical counts with the existing
`NativeKeyedBetaFrontier.steps_append`. It constructs the next keyed read, but
history must still supply body support at its returned fuel/cursor. Control
steps need their own actual key/read-preservation proofs; only the existing
fixed copied checkpoint is exercised here. Arbitrary copy/COMM/ANN histories,
keyed-unreadable intervals, four-port coupling, and full obligation ② remain
open. The original `covered` and default entry are unchanged. Sixteen declarations
from this extension are included in the default audit.

Recheck with Lean 4.24.0 through the repository entry:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedFrontierInference S8S10.NativeKeyedFrontierInferenceRegression --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
```

The regression's local opacity annotation avoids elaborating a large reducible
predicate without changing kernel checking. Scoped checks do not constitute
a full-library or legacy-entry build.
