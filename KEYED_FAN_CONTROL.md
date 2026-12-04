# A reallocated fan crossing unary control

This slice extends the finite keyed-reader result beyond the fan-free
administrative rules of `c1564ebd35e1a3006ab451fc6aa250e413fb2d8a`.
It imports that implementation, including the actual incidence/inventory
transport and the shared finite read-tree induction; it does not copy it.

`remaining_fan_controls` checks the exact `AffineAdminPatch` classification:
the shape-preserving, non-administrative cases consuming a fan are
NFRC+ / DUP-, DUP+ / FRC, and DUP+ / NFRC-. This slice handles **NFRC+ / DUP-**.
LAPP / DUP- copies syntax and is outside the skeleton-preserving class.
No preservation or failure claim is made for those other rules.

The main entry is `NativeKeyedFanControl.compiled_nfrc_dup`: after **any**
actual `RefStep o` prefix from an arbitrary closed term and placement,
an actual NFRC+ / DUP- firing preserves, in both directions, existence of a
finite root `rawRead` of any term, with the genuine `labelKey` and **any**
incoming keyed context. Reader fuel can change. Neither an ordinary read,
a target read, a target term equality, nor a key-equality hypothesis is
required. On general states `nfrc_dup_equiv` instead requires well-formedness
and complete producer records, which `compiled_recorded` derives for every
compiled prefix, independently of the oracle and of all read success.

The physical patch has two NFRC+ copies (slots 0,1) and one DUP- front
(slot 2). `record_output` follows the actual history extractor.
`nfrc_dup_key` proves that the new front's interpreted key equals the
consumed DUP-'s key, including `none`; its full producer record changes,
and the fork interpreter sets its front flag to true. This uses the
non-fan parent's complete record too, supplied by compiled reachability.
All other fan keys follow `retained_labelKeys`. Negative fan arm traversal
therefore pushes the same key/bit; subsequent positive fan traversal sees
the same per-key stack and pops the same bit. Unary corridors do not alter
stacks. `shape_root_equiv` transports all finite read trees with the actual
syntax predecessor names, including binder renaming and repeated binder
IDs, by `NativeKeyedSkeletonTransport.root_transport` in both directions.
It adds no new read-tree induction or assumed whole-read adapter.

The directed compiled client uses
`λf.λa.λb.(λx. (f (x a)) (f (x b))) (λq.q)` with all APP placements.
The actual pairs are `(LAM 5, APP 4)`, `(LAM 12, DUP- 11)`,
`(LAM 1, NFRC- 0)`, then `(NFRC+ 19, DUP- 13)`.
The last step reallocates the negative fan at ID 23; old/new keys both
come from the outer f binder. Both last-step endpoints are ordinarily
unreadable for every fuel, but the old keyed read succeeds and the post
keyed read is **derived** from the universal theorem. A separate source
beta proof establishes the read term. All four steps are actual RefFire;
there is no fan/fan oracle decision in this prefix. This is not an added
public source-report/Lineage replay theorem, a full simulation, a terminal
normalization theorem, or an extension of NativeCheckpointCoverage.covered.

For composition, `compiled_nfrc_dup` can be applied at each compiled
prefix to give this control zero source beta steps, with the read witness
passed to existing beta body/frontier results. It does not discharge beta
body support or assert one logical beta per physical beta. It works across
ordinary-unreadable intervals whenever a finite keyed root read exists.

Reproduce (Lean 4.24.0):

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedFanControl S8S10.NativeKeyedFanControlRegression --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-fan-control.json --toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin --timeout 120
```

Only these scoped targets and the 17-declaration axiom audit were checked.
They do not replace a full-library or public-scheduler compatibility build.


The mixed-trace adapter `NativeKeyedFanControlTrace` (also build this
module to check the adapter) carries the literal compiled prefix into each
step. The new control adds zero source beta steps. The composed endpoint
conversion uses original `ReadsRoot` and derives both the initial keyed
read and the final agreement. The previously stated non-direct beta body
premises remain, and the class does not encompass arbitrary copying or
fan/fan firing.
