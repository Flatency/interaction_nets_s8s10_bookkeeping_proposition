# Original D0: checked progress reduced to residual states

`S8S10.OriginalD0CheckedProgress` specializes `CompleteKeyCheckedProgress`
to the unchanged `CompleteKeyReference.lift GeneralPortReference.meaning`.
`coherent t` holds for every source, including open sources: the old-key
lookup is functional, and confirmation against the entire original raw union
makes selected answers unique. This proves uniqueness, not report existence.

For every placement and closed source, `certified_halt_read` takes one real
public trace to an ordinary `ReadsRoot`, physically no-active halt. It constructs
a certified real public halt with the same length and ordinary read, using the
existing generic bounded-progress theorem. `ordinary_sound` additionally consumes
the supplied certificate's `ReadSound`, yielding beta-quotient equality for the
original halt's result. Neither theorem requires the original halt's trace to
carry the certificate.

The new scheduler reduction uses three classes of actual active sites:

- LAM/APP when the current root is ordinarily readable by
  `DemandTransparentRead.readAt` (arbitrary finite fuel, empty lexical environment).
- LAM/DUP- when a supplied `Nonfront r negativeId` predicate holds.
- All native pairs other than LAM/APP, LAM/DUP-, and DUP+/DUP- (`Routine`).

`Nonfront` is deliberately an abstract adapter. A retained-record client can
instantiate it with actual successful negative-record decoding and a fork whose
front bit is false; no key guess or report is silently substituted for that
condition. The theorem itself does not certify any particular such adapter.

`nonfan_step` constructs an actual `RefFire` at the specified ports and proves
it is an original public `Fires`. All three classes are non-fan interactions,
so their frames have no pairing decision and no report premise is needed. The
constant oracle used for that construction licenses no fan decision.

`Preserves` remains an explicit certificate-preservation obligation for these
classes at real certified prefixes. `preserves_of_classes` allows three separate
proofs: routine rules, ordinary beta, and non-front lambda copying. Each adapter
receives the actual public edge and old-state condition. No target read or whole
trace readiness predicate is included. Ordinary beta and retained lambda results
from another PR may supply those adapters without being imported here.

With those adapters, `priority_step` may choose any available site in these
classes ahead of the residual cases. It imposes no ordering within the three
classes and no preservation requirement on other available edges.
`remaining_iff` says exactly that none of these sites is available iff every
actual active pair is one of:

- LAM/APP with no current ordinary root read;
- LAM/DUP- without the supplied non-front evidence;
- DUP+/DUP-.

`progress_iff_residual` then reduces existential checked progress exactly to a
nonempty certified public extension at certified nonterminal states satisfying
that classification. Such an extension can have length one. This does not say
these states cannot be solved by other single-step adapters (for example a fan
certificate, a retained-binder front-copy lemma, or an exterior beta lemma).
The classification is relative to the chosen classes, not a reachability or
unprovability claim.

Still required for an application: an initial certificate, the class adapters,
residual macro progress, and certificate ordinary-read soundness. No progress
instance, global `Determined`, report totality, or universal `Ready` is proved or
assumed implicitly. The generic induction and graph-read transport are reused,
not restated. No source fixture or schedule is enumerated.

Verification uses the existing standalone entry point:

```sh
python3 scripts/verify_d0.py --toolchain-bin /path/to/lean-4.24.0/bin \
  --output /tmp/fresh-d0-priority-check \
  --cache /path/to/verified-profile/source:/path/to/verified-profile/lib \
  --package-lib /path/to/lamping/.lake/build/lib/lean \
  --target S8S10.OriginalD0CheckedProgress
```

The scoped manifest adds eight public theorems. This is a standalone D0-profile
check: the current dependency closure still uses the repository's existing
literal declaration projections and import remaps. The new module is compiled
unchanged. This does not assert an old aggregate or full-library build.
