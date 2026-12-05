# Conditional LAM-copy transfer with dynamic lexical frames

`NativeLamDynamicRead.boundary_forward` proves one-way readback preservation
for a real LAM-copy after a `RefStep` run from a closed compiled source.
It uses the actual old and new `NativeRetainedFanNames.labelKey` functions
and the original `NativeBalancedFanRead.rawRead` at the same public boundary
pin, empty outer environment and arbitrary common initial context.

The inputs are the real run and firing, successful old reading at fuel F,
and `NativeLamDynamicCheck.Check r f F [] (pin,ctx)`. The conclusion is a
successful actual post-state read of the same term at some new fuel. There
is no front flag, NoReentry, finite Shape, supplied target read, static owner
renaming or supplied index equality in this statement. This is a conditional
preservation theorem, not a proof that Check holds for every reachable run.

The check traverses the actual old finite read tree:

- A retained lambda n adds frame `(n,n)`.
- A visit to the copied old lambda p records the request-key head b and adds
  `(p,base+b)`. Different visits to p may record different new owners.
  The actual request-then-lambda geometry supplies that head; the checker
  rejects an absent head rather than silently choosing a branch.
- A retained variable adds no condition. Real old residency and allocation
  freshness automatically preserve its membership in the paired frames.
- Only a variable query for p checks `Choice`: the current key head must
  choose the new partner of p's binding frame.
- A follow step checks only its actual selected successor. An application
  checks both children using their common returned context.

`Check` and old success use the same fuel. The permissive fuel-zero and
stuck cases cannot bypass a needed layer of a successful read. The frame
stack in the relation is the entire lexical environment, not an omitted
prefix plus an untracked outer environment. The more general `forward_checked`
accepts a valid paired stack and a defined actual endpoint route explicitly.

The local proof is grounded in physical installation. A request auxiliary
routes to the corresponding new lambda, so its push moves from before the
old lambda to after the selected new lambda. Direct reading of the consumed
old principal is excluded by unique mates and its undefined route. Every
retained action has the same actual mate, label and retained key; transparent
native tags are included. The existing `NativeRelationalRead.forward`
performs the final recursive read transfer; no new reader induction is used.

`actual_binder_frame_split` derives a unique copied-owner occurrence and its
exact index from successful old variable reading alone. `choice_unique_frame`
then reduces Choice to the branch equation for that one frame. Thus the
universal-looking Choice predicate does not impose global owner uniqueness
or a function mapping physical IDs. `successful_leaf_check` combines these
facts: uniqueness/index come from old success; agreement of the actual stack
head with the new branch still comes from Check.

## What changed relative to the earlier sufficient conditions

| Earlier non-front forward | Dynamic forward |
| --- | --- |
| Request decoder flag must be false | No decoder-flag condition |
| No re-entry of the copied physical lambda | Repeated visits create separate dynamic frames |
| One fixed old/new copied owner replacement | A frame pair for each actual lambda visit |
| Selected request bit derived using non-front path isolation | Branch agreement checked only at copied-binder leaves |
| Exterior selected copy-branch entrance | Public boundary pin, or a general explicitly routed cursor |

Actual selected-fan traversal and deriving old-binder uniqueness from old
success were already available in the earlier observed-read theorem. They
are retained here; uniqueness is now exposed as a full paired-frame split.

This table describes the changed theorem interfaces. It is not a separately
proved implication converting every earlier certificate into Check.

## Real front=true consumers and the remaining boundary

`NativeLamDynamicWitness.deltaK_transferred` applies the generic boundary
theorem to the actual repeated-owner delta-K run from the preserved front-copy
candidate. Its finite check reduces to True: the terminal binder is retained
owner9, while old6 is entered twice with new partners12 and13. The copied
binder branch condition is never needed on that execution.

`identity_transferred` uses the fixed closed source
`(lambda h. h h) (lambda u. lambda v. v)`. Its real pending front=true event
is again LAM6 x DUP-11. The old body really reads binder6; the old-tree check
computes `Choice [(6,12)] false`. Generic transfer uses only old success and
this check. Independently, exact execution reads lambda.var0 at old fuel4
and new fuel5 for every initial context. No known new read is passed to the
generic theorem.

`wrong_head_fails` identifies the precise local confusion left to exclude:
the actual installed binder front pops the current request-key bit and
selects a new physical binder. If a frame paired with branch b is presented
with !b, the selected new owner is absent from that paired environment, so
the new local read fails for every fuel. The identity fixture realizes this
physical local corridor: old binder6 reads under [6], but a manually supplied
true head at new front15 selects binder13 under [12]. The wrong local Check
is rejected. This local stack is not proved reachable from the successful
public-root trace; no whole-root counterexample is claimed.

The remaining general obligation is to derive terminal branch agreement
from arbitrary actual successful root paths or from a sufficient production
history invariant. This delivery does not eliminate it. It does not prove
unconditional front-copy preservation, reverse preservation, a uniform fuel
bound, or per-fuel equality. Public report integration is unchanged.

Validation uses fixed Lean4.24.0, fresh elaboration of the new modules,
strict transitive-axiom checks and actual public-pin examples. Existing exact
lightweight dependencies are reused through links; no old heavy target,
Lake build, default audit workflow or full library is rerun.
