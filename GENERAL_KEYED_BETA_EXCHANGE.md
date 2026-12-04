# Arbitrary APP-beta corridors through early ANN

This update follows the genuine merge `c87adc8eba9e4a3f9edd03e2fd2a8d8b606a39c5` (tree `f7d76075e233afd6024df11bdcdb88806378d2db`). Its first parent is remote #19 head `4dfe657abcf5805e2d8be9c0d4a7c80b2522b6bd`; its second parent is merged main #14 `703b0b2f2c98e4186175f0b069726f36c2373797`. The actual #14 readable-beta modules are inherited through that merge, not copied into this update as substitute dependencies. The three new Lean adapters/witnesses preserve their previously checked blobs from `74e11360b05c2fb49dcaf17ac91d35bb4ad39894`. #15's head is unchanged.

`NativeReadableBetaAdapter.Law` is the strong ordinary-reader interface: any well-formed real APP `RefFire`, with any pairing oracle and a successful old ordinary root read, produces a term, a logical count, `Steps Term.Beta count`, and a new ordinary root read. `complete` proves the law by exhaustive cases on the old binder/body wire: the existing `identity_at` handles the direct case; #14's actual `fire` handles its complement. Neither case receives the desired term or target reading.

`NativeAnnGeneralBetaExchange.ordinary_trace` parameterizes the exchange induction by this law. `keyed_trace` instantiates it with `complete`. Its physical trace is `Trace (RefFire (Lineage.oracle I)) fs r s` and `OnlyBeta fs`: every frame is LAM×APP, with no identity, support, non-directness, or intermediate-read condition. There is no fixed-term enumeration.

The unchanged starting assumptions are a well-formed root net, active waiting ANN, `Lineage.answer I r p n = some true`, equality of the actual optional retained keys, an actual keyed root read of `t`, and existence of some ordinary root read after early ANN. The latter does not prescribe a term. The ANN reader equivalence and successful-reader agreement determine that term from `t`.

The output includes the original beta run and final ANN justified by the same source-row policy, the same source answer and both branch reports, and a list `counts` with `counts.length = fs.length`, `Steps Term.Beta counts.sum t w`, and ordinary root reading of the actual ANN-last endpoint. The induction constructs one count at each physical beta; its contribution may be zero, one, or multiple source contractions. Physical length is not substituted for logical count.

## Exactly what is transported

- Well-formedness and both initially active pairs yield disjointness automatically: beta and ANN have different tags. `Lineage.Orders` preserves the waiting principal wire and tags.
- `Ordered.sameAnswer`, `sameAction`, and `sameRhs` retain the actual source-selected ANN at the same addresses. The beta's action/RHS is independent of the pairing bit. No arbitrary history-sensitive oracle is assumed to commute.
- `ContractSquare.commutes` compares the two double contractions as native graphs. `NativeDemandGraphRead.root_graph` transports only the successful ordinary root observation across this graph equality. It does not identify the two frame histories.
- The strong reader law derives a post-beta read after early ANN. The square then derives the next early-ANN read. No anticipated reading is supplied at a later prefix.
- The original physical frames and histories remain in the induction. `Lineage.waiting` transfers the exact existing `atPort` reports (target, side, request/copy ancestry) and answer along those original frames, for arbitrary fixed `I` and its rows.
- Actual retained-key equality is needed only at the starting ANN reader bridge. Surviving-key transport for that firing comes from the existing actual ANN adapter. No new global key invariant is assumed for the beta induction.

The existing real two-beta ANN-last trajectory is exercised by `NativeAnnGeneralBetaWitness.inferred` without passing the old branch-identity checks. It returns the count list and derived endpoint through the unrestricted interface. This regression does not claim that a particular physical count is always the logical count.

## Scope and checking

Only APP beta runs with a coinitial, source-resolved waiting ANN and an ordinary-readable early endpoint are covered. LAM-copy, COMM, non-coinitial ANN, and a still-unreadable early endpoint remain outside this slice. Lineage reports are not the general CompleteKeyReference public-report contract or a four-port/control-path simulation. Relating the initial keyed term to a compiled source across other native rules remains a separate obligation. Original `covered` and the default entry are unchanged; the audit retains all 68 merged entries and adds only `NativeAnnGeneralBetaExchange.keyed_trace` and `NativeAnnGeneralBetaWitness.inferred` (70 total); no whole-obligation-② or full-library claim is made. The old heavy component entry remains unverified.

This merged candidate reuses the existing incremental cache. It does not copy/delete caches, clone worktrees, or rebuild the heavy component entry. Fixed Lean 4.24.0 commands:

```sh
python3 scripts/verify.py modules S8S10.NativeAnnGeneralBetaWitness --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
PATH=/path/to/lean-4.24.0-linux/bin:$PATH lake env lean -DwarningAsError=true /tmp/general-keyed-beta-merge/Whitelist.lean
```
