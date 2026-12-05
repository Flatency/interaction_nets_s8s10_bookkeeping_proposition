# Contextual cut dependencies in a real unreadable interval

Baseline: published #19 `a267183301e9454a613ab5f98afc2f8e619f17de`.
This slice removes ordinary readability from **dependency extraction**, not
from the entire general beta support theorem. It also proves a concrete
obstruction to forgetting the dependency's arriving stack.

`NativeKeyedCutDependency.Needs move owner depth ctx e` is one actual finite
keyed path to the specified binder, without rebinding that owner. Each step
retains its real successor stack. An application chooses one child; the
relation supplies no whole reading tree or putative post-state observation.
`Needs.mem` forces the owner into the scope of any successful old reading
at that same cursor/context, regardless of reading fuel. `Needs.transfer`
reuses existing Compatible at the finite path budget; its conclusion transports
only the chosen dependency. The generic compatibility premise is sufficient,
not claimed to be the minimal per-path prefix condition.

The main new derivation is `path_dependencies` / `cut_dependencies`:

* An actual `Descends` path to a selected binder, with that owner already in
  the initial environment, supplies a dependency at the initial stack.
* The selected owner's singleton `positions` lookup implies its list count
  is exactly one. Environment inclusion along Descends then excludes any
  lambda on that path rebinding this owner. No ordinary Tree or global
  environment Nodup is needed; other owner IDs may repeat.
* Every endpoint owner absent from the initial environment but present at
  the cut has a dependency of its physical body. The theorem returns BOTH
  the actual ancestor path to that body and the dependency at its actual
  entry stack. This is not an arbitrary guessed context.
* The fresh-to-initial-environment qualifier is explicit. This theorem does
  not prove other repeated-frame/free-owner collisions impossible.

The existing compiled fixture is reused unchanged:
`λh.(λx.(h x) x)(λz.(λu.u u) z)`, all APP, outer beta `(3,2)`, then LAM-copy
`(7,6)`. In the resulting actual reachable r2, copied z owners are 12 and 13,
positive front 14 and negative front 15 share the actual producer key.
Both operand visits at physical `8.1` are actual root descendants, with scopes
`[12,1]` / `[13,1]` and corresponding branch stacks.

The new regression proves:

* `dependency`: the two-layer pop/binder path needs owner 12 on the false
  branch and owner 13 on the true branch.
* `every_body_cursor`: the existing REAL compiler/producer barrier transfers
  that branch's dependency to every actual body descendant. This uses the
  actual key-separation theorem, not a whole body Core supplied by hand.
* `copied_body_dependency`: a dependency through the copied lambda's negative
  push, APP branch and positive pop is derived from actual Descends and strict
  owner multiplicity. `selected_cut_dependency` directly uses the cut adapter.
* `opposite_branch`: for EVERY proposed path budget, the true branch cannot
  Need owner 12, because its successful old read has scope `[13,1]`.
  Therefore a physical-address-only/uniform-stack dependency invariant fails
  in a real compiled graph. The older ordinary Needs relation also cannot
  represent the valid false-branch dependency: its all-stack membership lemma
  would contradict that true-branch observation.
* `ordinary_root_impossible`: every ordinary root fuel fails. An ordinary root
  would yield a semantic operand Tree and therefore an empty-stack keyed read,
  contradicting the actual positive-front obstruction. The old keyed root
  succeeds, and the public prefix is admitted for any Reader because these
  two actual frames have no report pairing choice.

This is NOT a beta semantic counterexample. `existing_development` explicitly
reuses the already-proved compiler-derived frontier and actual RefFire theorem
to construct two source beta steps and the final keyed read. It does not use
the older computed `supported` fixture, but it is also not a new Residual
coverage theorem. No desired post-read is evaluated or assumed.

The remaining general support obligation is now precise: for each body-local
owner that could be entered as an internal operand lambda, transport its
extracted dependency from its actual ancestor stack to that operand-lambda
entry stack. Existing finite-demand/stack-effect tools can express sufficient
compatibility, but no theorem here derives it for arbitrary copied histories.
The counterexample rules out unconditional transport, not the possibility
that the particular internal-collision contexts satisfy the needed relation.
Free-owner/other repeated-frame checks also remain. Existing covered, public
contracts, default entry point and default audit list are unchanged.

Reproduction with Lean 4.24.0:

```sh
python3 scripts/verify.py --toolchain-bin /path/to/lean-4.24.0/bin modules S8S10.NativeKeyedCutDependency S8S10.NativeKeyedDependencyAncestry S8S10.NativeKeyedCutDependencyRegression
python3 scripts/verify.py --toolchain-bin /path/to/lean-4.24.0/bin --manifest scripts/axioms-native-keyed-cut-dependency.json audit
```

Module evidence: `20261205T022549Z-fpw9oqmd`; finite audit of all 19 new public
theorems: `20261205T022631Z-qi452raj`. The independent whitelist allows only
`propext`, `Classical.choice`, `Quot.sound`. Delivery contains exact patches,
blob identities and logs. No heavy/full/default broad suite, large cache
copy/move/deletion, modification of another worktree, or push was performed.
