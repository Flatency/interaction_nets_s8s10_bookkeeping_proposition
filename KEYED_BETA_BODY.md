# Finite keyed body substitution

This extends the keyed leaf proof in the same pull request. The library
entry is unchanged; twelve declarations from this extension are included
in the default axiom audit.

`NativeKeyedBetaBody.read_substitute` handles an arbitrary finite successful
old `NativeKeyedReadCore.decode` body tree. Its conclusion is an existential
successful read in `IdentityBetaContext.after`, of the old term's existing
capture-avoiding `substitute (replacement a depth)`. Induction follows lambda,
application, transparent follow and binder rules. Different subtree fuels are
joined using the existing reader monotonicity theorem. No target term, target
reading, physical-owner freshness or whole sharing invariant is a hypothesis.

`firing_body_instantiate` uses actual `RefFire` and retained `labelKey` names,
and derives the moved body entry from the real beta result seam.
`firing_occurrence` additionally decomposes one old visible APP/LAM occurrence
and returns a derived term `u`, its actual post-fire reading, and `Term.Beta t u`.
This is a theorem about that expanded occurrence; it is not a global count for
one physical firing. Zero, one and multiple expanded occurrences remain possible.

The old-only, finite `Supported` predicate carries these sufficient obligations:

- At each nonselected layer, the physical head is retained by beta. Recursive
  entry retention is checked explicitly, but `children_away` proves it already
  follows from retained-head geometry, for every incoming fan stack.
- At each selected leaf, its entry survives. Its owner and actual binder wire
  are derived from the old singleton index and actual raw layer (`cut_owner`,
  `binder_wire`), not supplied by the caller.
- The argument's old move tree at its original cursor and at this use's stack
  has `Compatible` layers. This predicate compares old views and recursively
  follows both actual successor stacks, without comparing terms or reading the
  post-net. `compatible_read` transports the single original argument read.
  Identical stacks satisfy `compatible_refl`; unequal stacks may also satisfy it.
- The old argument traversal at the use's stack is `ReadSafe` through beta,
  and its successful singleton lookups satisfy `RenameSafe` from Γ to
  `locals ++ Γ`, lifting the renaming at every argument lambda.

The nonselected branch has no extra lookup premise: `lookup_delete` proves
singleton-index deletion for arbitrary lists, including repeated binder IDs.
Local indices stay fixed and indices above the deleted frame decrease by one.
The selected branch reuses the actual seam and open-argument replacement of
`NativeKeyedBetaLeaf`. These conditions are sufficient, not claimed necessary.

The general `read_substitute` has one local installed-wire `RootLink`. For the
actual body/RefFire interfaces, that link is derived from the old result wire,
a surviving output entry and a nonselected body root. The last condition excludes
the direct identity root at the consumed LAM body port; existing identity beta
coverage already handles that complementary case. This is not a new semantic
counterexample or global gap.

`NativeKeyedBetaBodyCheck` supplies finite, kernel-reducible decision procedures
and `check_iff` for Supported. The checker has no target net, target key map,
argument term or target term input. It inspects only old moves, wires, stacks
and singleton indices. It does not claim to infer support from reachability.

`NativeKeyedBetaBodyRegression` reuses both existing compiler trajectories from
`NativeBetaEnvironmentWitness`, with the actual retained producer names. Their
open variable / open lambda arguments exercise shifting under the body lambda,
argument-local index preservation, ambient lowering, repeated selected uses,
applications and transparent fan hops. Kernel computation proves only old reads
and support; one general body invocation derives each post-read. No body tree is
manually reassembled. The unchanged outer lambda/demand wrapper yields root reads
and the existing compiled trace/source development is retained.

Still unproved from arbitrary compilation/history: retained nonselected heads,
surviving selected uses, per-use argument support, old cross-stack compatibility,
and exact weakening lookups. Repeated-owner freshness is deliberately absent;
the prior raw-reader counterexample rules out importing that ordinary invariant
without additional history. A future history proof can target this old-only
checker/predicate directly. Global root occurrence accounting, unreadable intervals,
four-port κ simulation and reference obligation ② remain open. Original covered
and default coverage entry are unchanged.

Recheck with fixed Lean 4.24.0 and the repository's actual verification entry:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedBetaBodyRegression --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

The scoped checks do not constitute a full-library or legacy-entry build.
