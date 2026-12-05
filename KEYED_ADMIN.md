# Keyed preservation for actual administrative control

`NativeKeyedAdmin.fire_root_equiv` proves finite keyed root-read equivalence
for every actual `RefFire` whose tag pair satisfies the existing
`AffineAdminPatch.administrative`. This covers all eight pairs:

- LAM x FRC, LAM x NFRC-;
- LAPP x APP, LAPP x FRC, LAPP x NFRC-;
- NFRC+ x APP, NFRC+ x FRC, NFRC+ x NFRC-.

The term and the entire incoming keyed context are preserved. Reader fuel may
change; no fixed fuel or physical runtime bound is claimed. Neither ordinary
old/new reading, a desired target read, nor an anticipated graph is a premise.
The requested first/third/fourth pairs also have a direct `requested_rules`
entry. These rules do not include syntax copying, erasure, beta, ANN or COMM.

There is one common finite read-tree proof, not one per rule:

1. `NativeKeyedSkeletonTransport` extends the real
   `DemandSkeletonRead.Simulation` to `NativeBalancedFanRead.rawRead`.
   Physical unary `DemandWirePaths.Path`s become existing `Skip` corridors;
   each unary hop keeps the whole incoming stack. No semantic result is
   assumed for a corridor.
2. The simulation maps actual APP/LAPP logical sockets and lambda owners.
   `positions_map` proves singleton indexed lookup is unchanged under the
   simulation's injectivity on resident binders, including repeated owner
   IDs. All environment entries must be resident lambdas for the local
   theorem; at a root that condition is empty and recursive lambdas provide it.
   No physical-owner freshness or nodup premise is introduced.
3. Negative fans push the same actual key; positive fans inspect/pop that
   key and choose corresponding physical branches. This is where actual
   fan-key equality, not merely ordinary syntax equivalence, is required.
4. For the listed administrative events, `old_fan_away` proves no old fan
   is consumed, and `new_fan_old` proves no new fan is created. Every fan
   remains at its literal physical ID. Its real retained producer key is
   therefore stable by `NativeRetainedFanNames.retained_labelKeys`.
5. The forward and reverse skeleton simulations come directly from the
   existing actual patch incidence, inventory and cut theorems in
   `DemandSkeletonTransport`. The keyed proof imports those interfaces;
   it does not replicate them or assume their desired readback conclusion.

The local shared interface `readsAt_transport` transports the entire lexical
environment through the actual node map. `root_transport` starts at pin 0.
The actual-event `fire_root_equiv` discharges fan-key agreement and both
physical simulations. It accepts every initial key stack; no ordinary-read
premise occurs anywhere in its keyed transfer path.

`NativeKeyedAdminTrace` widens the previous beta/NFRC `SupportedFire` control
alternative to this administrative class. It reuses `BodyReady` unchanged,
provides `of_nfrc` and `forget`, and preserves the old finite-source-count
composition. Controls contribute zero logical beta steps. Each non-direct
beta contributes its actual old frontier count, possibly zero or multiple.
Only beta needs the existing old body residual support (for every successful
old read/fuel); no target semantic result is in that predicate. The separate
`controls` theorem gives equivalence for arbitrary finite administrative
corridors with no body or ordinary-read premise.

Regressions:

- The prior five actual NFRC propagation events from the copied checkpoint
  now get their final keyed read from `controls`, rather than its previously
  computed final read. The original all-fuel ordinary obstruction remains.
- The same closed `NativeAnnLastWitness.source` is compiled with exactly the
  application at [body,body,body,fn,body,fn] marked LAPP. The original beta
  (5,4), LAM-copy (11,10), then LAPP/APP (7,6) are all actual checked RefFire
  events. Ordinary reading is blocked for all pre-fuels/environments and
  remains impossible at the post-root. The old keyed read uses the actual
  retained keys; the post-read is derived by fire_root_equiv, not computed.
- A small well-formed hand-built LAM/FRC net checks binder 1 being reallocated
  to fresh ID 2. It is explicitly NOT claimed compiler-reachable. Its output
  read is again derived by the generic theorem.

The compiled example retains the original constant-true oracle; this proves
RefFire reachability, not public source-report admission. No arbitrary term
enumeration or expected post-read certificate is used.

Still missing: general automatic beta body support, fan-consuming control
rules and syntax copying/ANN/COMM preservation, public source-report admission
and the full four-port simulation. The administrative class can run inside
ordinary-unreadable/keyed-readable intervals, but is not a complete reference
obligation ② proof. Original covered, default entry and default audit remain
unchanged. No normal-form, terminal-net or physical-one/logical-one claim.

Replay with pinned Lean 4.24.0:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedSkeletonTransport S8S10.NativeKeyedAdmin S8S10.NativeKeyedAdminTrace S8S10.NativeKeyedAdminRegression --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-admin.json --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
```

This scoped audit checks 35 declarations; it does not replace the default
audit or a full-library build.

## From a keyed trace to an ordinary endpoint

`NativeKeyedOrdinaryRead.of_ordinary` embeds any successful ordinary read
with an initially empty environment into the keyed reader at the original
fuel, for every key function and incoming context. The corresponding result
for demand-transparent reading also holds. Repeated lambda ancestry is not
an assumption: a repeated body cursor would have a fixed finite syntax size,
but would simultaneously be a proper descendant of itself. This argument
does not apply to arbitrary keyed cursor reentry after a change of stack.

`NativeKeyedAdminEndpoint.compiled_conversion` derives the source-to-output
beta quotient equality for the existing supported traces. The keyed start
is derived from compilation and the final ordinary term is identified by
uniqueness of finite keyed decoding. No intermediate ordinary read is a
premise. The only added end observation is the original ordinary
`ReadsRoot`; this does not treat a demand-transparent read as ordinary.
No whole-net halt, general copying, or public-report admission theorem is
claimed. Recheck using the same toolchain with modules
`S8S10.NativeKeyedOrdinaryRead` and `S8S10.NativeKeyedAdminEndpoint`.

## Direct identity beta

`NativeKeyedIdentity.fire_develop` handles the actual direct binder-to-body
wire in any well-formed residual. It uses retained actual producer keys on
every retained layer and the installed identity seam at the selected APP.
The source redex's body must read as variable 0, since its binder is the
newest lexical frame and the keyed read succeeded. The selected argument
is developed recursively, including any finite keyed reentry. The physical
operation contributes exactly the count of these visited source redexes
(zero, one, or multiple); the target is read at the original fuel. There is
no ordinary-read premise or BodyReady assumption for this direct case.

`NativeKeyedIdentityTrace.compiled_conversion` adds direct β to the
supported endpoint-conversion class while retaining BodyReady for non-direct
β. In a real compiled regression the inner β and LAM-copy of a closed
argument leave the ordinary reader stuck at a positive fan. The untouched
outer identity β fires there; its newly derived keyed read succeeds even
though ordinary reading remains impossible at all fuels. The fixed oracle
is not a public source-report proof. Modules: `NativeKeyedIdentity`,
`NativeKeyedIdentityTrace`, `NativeKeyedIdentityRegression`.
