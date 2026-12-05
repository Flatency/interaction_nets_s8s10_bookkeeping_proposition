# Keyed beta through proof-side early ANN

Stacked on PR #15, exact baseline `4763ce86bb94e5097b794a813d6433247d8d46ee` (tree `81848cad4c14395df7c11f3a312eb573a578eb4d`). This candidate does not include or depend on `NativeRelationalRead`. All seven Lean source blobs match the independently checked research commit `da07c1925e7c9dbed4125adc3d666a68d1456429`.

`NativeAnnBetaExchange.keyed_corridor` handles arbitrary finite `Corridor I p n r s k`, not an enumeration of lambda terms. The physical run remains beta(s), then ANN. ANN is moved only in the proof, using the actual `Lineage.Orders` source-justified orders and `ContractSquare.commutes`.

Inputs:

- a well-formed native state, a waiting active ANN, and `Lineage.answer I r p n = some true`;
- equality of the two actual optional retained producer keys (independent of the source selection); this inherits the ANN adapter's `none` case, while the regression supplies one named nonempty origin;
- a successful actual retained-key root read of `t`, and existence of some ordinary root read after early ANN, without prescribing its value;
- a finite sequence of actual APP beta pairs, each becoming directly wired identity after that same ANN. `branch_step` derives this condition from two old wires: body to negative-fan branch b, positive-fan branch b to binder. It uses the real installed ANN splice.

The theorem constructs the source-justified beta run and final ANN, a term `w`, a number `count`, `Steps Term.Beta count t w`, and an ordinary root read of the actual ANN-last endpoint. No target read, target term, or source reduction is assumed. `count` is inferred by the existing `identity_at` traversal: one physical beta can represent zero, one, or multiple source contractions through sharing; it is not identified with the physical length `k`.

`reports` reuses `Lineage.waiting` to preserve the exact source-port reports on both branches and the source answer. The source input and row population stay fixed; both orders retain their actual frame histories. This is the existing Lineage interface, not a new proof of the general CompleteKeyReference report contract or four-port/control-path simulation.

`NativeAnnBetaExchangeWitness` checks the existing compiled ANN-last run, with actual retained keys and source rows. Both beta steps use `branch_step`; `inferred` obtains the output without its readback as a premise. Only afterward, `source_reduces` compares it with the independently checked final read. `early_replay` verifies the alternative schedule under the same source-row selector. The original copied/intermediate states remain ordinarily unreadable.

Dependencies are real interfaces: `native_view` is moved verbatim into `NativeOrdinaryView`; the entire identity proof is unchanged, with its imports narrowed to actual lightweight dependencies. `NativeDemandGraphRead.root_graph` supplies the missing presentation transport for the demand-transparent reader. `NativeKeyedOrdinaryAgreement.agrees` compares successful reads, including the unique keyed binder index; it does not assert that arbitrary ordinary reads succeed in the keyed reader.

Fixed Lean 4.24.0 verification:

```sh
python3 scripts/verify.py modules S8S10.NativeAnnBetaExchangeWitness --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
PATH=/path/to/lean-4.24.0-linux/bin:$PATH lake env lean -DwarningAsError=true /path/to/delivery/Whitelist.lean
```

This does not handle nonidentity substitution, COMM, LAM-copy preservation, unreadable early-ANN endpoints, or ANN that is not coinitial. It does not establish all of obligation ② or enlarge `NativeCheckpointCoverage.covered`. The old heavy component entry was interrupted after entering upstream Lamping dependencies; full-library and old-entry compatibility are not claimed. The default entry is unchanged. The default audit adds only `keyed_corridor` and the real two-beta `inferred` witness (65 entries total). The original 15-theorem specialist audit and whitelist are retained in the delivery bundle.
