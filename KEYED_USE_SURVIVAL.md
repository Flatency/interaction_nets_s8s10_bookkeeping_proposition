# Infer selected binder-use survival

This slice removes one remaining body condition from actual non-direct beta:
selected-use entry survival. It also removes the already locally derivable
child-entry guards, and derives the body-root non-cut guard from nonidentity.
It imports the real keyed body/frontier interfaces and the actual polarized
wire theorem `NativeAnnEntryGeometry.wire_flip`; no copied semantics or target
read certificate is used.

`NativeKeyedUseSurvival.binder_use_away` is independent of body support. In any
well-formed native net, assume an active LAM i / APP j, no direct binder/body
wire, and a successful old argument read at j.1 in an environment excluding i.
Then **every actual wire to i.1 has a surviving other endpoint**, regardless
of its dynamic stack or body path. Polarization restricts a consumed endpoint
to i.2, j.0 or j.1. Nonidentity rules out i.2; the active principal wire and
unique wiring rule out j.0; successful argument reading outside i rules out
j.1. Positive consumed ports and nonexistent ports cannot be endpoints of
that wire. This is stronger than a reachable-history-only lemma and does not
assume global owner freshness or absence of other repeated owners.

`cut_wire` uses the real singleton-index selection to recover the physical
binder wire. `Core` retains old non-cut head checks and selected argument
`Compatible`, `ReadSafe`, `RenameSafe`, but has no entry-survival premises.
`core_supported` reconstructs the original `Supported` by the new geometric
lemma and the existing actual `children_away`. `firing_body` connects that
result to the real installed beta and capture-avoiding `instantiate`.

The whole-root `NativeKeyedUseFrontier.root_develop` does not ask callers for
extra argument reads or environment exclusions. The prior `root_exterior`
derives the selected occurrence's environment exclusion; `beta_decompose`
extracts the argument from the same successful old root subtree. The new
finite `Residual` predicate checks only Core at selected occurrences. Thus
actual RefFire + well-formedness + nonidentity + old keyed root success +
Residual derive a new keyed read and `Steps Term.Beta (count ...) t u`.
No expected u or post-net reading is an input. Count and outermost-frontier
convention are unchanged, including zero/multiple logical contractions for
one physical beta. For arbitrary compiled reachable histories, well-formedness
is supplied by `compileRoot_wellFormed` and repeated `RefFire.wellFormed`;
this slice requires no additional history theorem for entry survival.

Regression reuses the existing connected zero/shared-two compiled histories
and original ANN-last LAM-copy s2 -> s3. Only old reads, residual checks,
nonidentity and counts are computed. New reads and source paths come from the
general theorem. The copied checkpoint's ordinary root fails at every fuel
by the existing `NativeAnnLastWitness.unreadable_root`; no early ANN or report
change is used. This removes proof obligations rather than claiming a new
class of semantic successes beyond the previous sufficient predicate.

Boundary: nonidentity is essential to this entry-survival statement. For the
usual direct identity, the binder's use can be i.2 itself, which is consumed.
The repository already has direct identity beta coverage; this is not a new
semantic counterexample or a global gap. No stronger claim for arbitrary body
head retention is made. Those heads may require comparing reads at different
stacks, where sink-only tree-size reasoning is unavailable. Cross-stack
compatibility, argument safety and exact renaming remain history obligations.
The #18 non-front-key theorem was not needed and is not applied to front keys.

Ordinary-unreadable but keyed-readable beta checkpoints use this same adapter;
logical source counts compose using `NativeKeyedBetaFrontier.steps_append`.
Body support must still be supplied at each generated read's fuel/cursor.
General control-step preservation, keyed-unreadable intervals, four-port
coupling, the original covered predicate and completion of obligation ② are
not established. The default library entry is unchanged; ten declarations are added to the
project audit.

Recheck with Lean 4.24.0 through the repository verification entry:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedUseSurvival S8S10.NativeKeyedUseFrontier S8S10.NativeKeyedUseSurvivalRegression --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
```

The regression avoids a large elaborator expansion without relaxing kernel
checking or resource limits. These checks do not constitute a full-library
or legacy-entry build.
