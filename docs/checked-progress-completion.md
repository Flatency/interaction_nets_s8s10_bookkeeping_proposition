# Conditional ordinary soundness from checked progress

`CompleteKeyCheckedProgress` provides an alternative completion route for
one real public ordinary no-active halt. It imports the lightweight
complete-key schedule theorem and original ordinary readback, with no
local fan or beta readiness dependency.

Fix a complete-key report relation D, placement A and source t. Assume
complete-key coherence (uniqueness, not global report existence), initial
well-formedness, and a real public trace of N frames to a no-active net z.
The certificate is any `List Frame → RefState → Prop`, so it can record
information about the entire actual prefix. Supply its initial proof and
`Progress`: from every certified public prefix which is not public-terminal,
there exists a **nonempty actual public extension** whose concatenated
prefix has a certificate. Other enabled edges need not preserve it.

The generic `Schedule.CheckedProgress.terminal_extension` performs strong
induction on N minus the accumulated prefix length. The fixed-policy
`TotalProducerPolicy.prefix_bound` bounds every concatenated public prefix;
nonempty extension makes the measure strictly decrease. Public terminality
then implies genuine `NoActivePair` through one-halt `AgreesFrom`, so the
construction cannot stop merely because a reader lacks permission.

`certified_halt` constructs one certified public halt with exactly N steps
and the same whole graph as z. `certified_halt_read` transports the original
ordinary `ReadsRoot z.net v` to it using `GraphReadsRoot`. No intermediate
read or post-read of a proposed progress extension is assumed.

Finally supply `ReadSound`: every ordinary read at a certified actual prefix
is beta-convertible to the source. `ordinary_sound` concludes conversion for
the original halt's v, even if that original trace was never certified.
This interface is intended for a separately proved checked-replay invariant;
no #26 invariant or local readiness rule is imported here.

A later #26 instantiation can use
`Cert hs r := ∃ run : Trace (Fires (reader D) t) hs (refInit A t) r,
NativeKeyedPublicExteriorEndpoint.Checks run`.
Its nil constructor provides initial certification, and its existing
`compiled_conversion` provides ReadSound for closed t. This file neither
imports that module nor establishes the remaining Progress premise.

Progress, initial certification and certificate read soundness are explicit
remaining obligations. This file does **not** prove them for the public D0,
does not assume or prove every actual edge is Ready, and does not claim the
unrestricted soundness obligation is solved. `fixed` is the existing
noncomputable mathematical producer policy, not an executable BK scheduler.
Only whole-graph equivalence, not identical runtime IDs/history, is used.

Pinned Lean 4.24.0, standalone target:

```sh
python3 scripts/verify_d0.py --toolchain-bin /path/to/lean-4.24.0/bin \
  --output /tmp/checked-progress-check \
  --cache /path/to/matching/source:/path/to/matching/lib \
  --package-lib .lake/packages/lamping/.lake/build/lib/lean \
  --target S8S10.CompleteKeyCheckedProgress --timeout 120
```

The new module is exact source in this profile, not projected or import-remapped.
The target adds six scoped transitive axiom checks. This does not certify the
legacy aggregate or full library.
