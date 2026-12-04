# One physical beta, a finite keyed root frontier

This extends the keyed body and observed-key results in the same pull request.
It adds two Lean modules and thirteen declarations to the default axiom audit.
The default library entry is unchanged.

`NativeKeyedBetaFrontier.develop` proves the following for any well-formed
native pre-net, actual `RefFire` with LAM/APP beta action, finite successful old
keyed read at a surviving entry, and its `SupportedFrontier`:

```
∃ u outFuel,
  Schedule.Steps Term.Beta (count oldNet oldKey appId fuel ctx entry) oldTerm u ∧
  rawRead newNet newKey outFuel env ctx entry = some u
```

Both key maps are the actual retained producer `labelKey` functions.
`root_develop` specializes the entry to native pin 0 and empty lexical scope;
the root pin automatically survives. The fan stack can be arbitrary. The new
term and post-reading are conclusions, never supplied as a certificate.

The old-only `count` follows actual rawMove successor stacks. At an entry wired
to the selected APP's result it returns 1 and stops descending. Unselected
binders/stuck layers count 0, lambda/follow inherit their child count, and
applications add both counts. Fuel makes the frontier finite. These are logical
source steps along this chosen frontier, not a claim of minimal reduction length,
normalization cost, or equality with the number of physical steps.

`SupportedFrontier` and its executable `check` have only old graph, old key map,
consumed IDs, fuel, lexical environment, fan stack and entry as inputs:

- Unselected layers require `headKept`; recursion follows the real old layer.
  Actual RefFire key stability plus `retained_move` preserves the layer and stack.
  `children_away` supplies recursive entry survival automatically.
- A selected occurrence must have fuel for its APP/LAM decomposition and satisfy
  the existing finite-body `Supported` plus nonselected body-root condition.
  Those old conditions are passed directly to the actual proved
  `NativeKeyedBetaBody.firing_occurrence`.
- Selected body support still includes surviving selected uses, argument ReadSafe,
  exact weakening lookup relations, and old cross-stack Compatible. The prior
  observed-key/ordinary-local-operand lemmas can discharge Compatible in their
  proved scopes. This candidate does not infer all these facts from history.

Why selected inner occurrences are not also counted: the existing local theorem
already proves that one source `Term.Beta` at this outer occurrence produces the
entire actual installed subtree. That theorem reads the old body and operand
without recursively developing them. Its body support excludes consulted consumed
heads; used argument traversals are protected by ReadSafe. An unused argument
need not be developed: ordinary source beta discards it. We therefore count the
outer contraction alone, and use the proved local subtree result. We do not
assume that all physical APP occurrences are nonnested. The syntactic frontier
is formed by stopping at selected occurrences; support is a strict sufficient
check and may reject other valid executions. Direct visible identity roots are
excluded by this body-seam interface and have existing separate coverage.

Pure relation-level `steps_map` and `steps_append` are public generic lemmas.
They perform the lambda/application context lifting and count addition used by
the root induction. The graph-specific ordinary `develop` is not copied or
claimed as a keyed interface; the new proof uses actual keyed layers and the
actual local firing theorem.

## Existing-history regressions

`NativeKeyedBetaFrontierRegression` reuses both original compiled multiplicity
trajectories with their real retained keys. Kernel computation checks only the
old root read, old support and old frontier count. The single second physical
beta has count `copies b`, namely 0 or 2. `second_develops` gets the output term
and post-reading from the general theorem. `zero_read` then identifies the
unchanged term by the nil source path; `two_read` leaves the derived endpoint
existential, without assuming or computing a desired final reading. `reachable`
records their actual two-frame compiled trace. No additional connectivity claim
about the zero example is needed or introduced.

The same theorem also applies directly to existing `NativeAnnLastWitness.s2 → s3`:
its keyed frontier count is 1. Its ordinary root is known to fail at every fuel
(`NativeAnnLastWitness.unreadable_root .copied`), yet the actual keyed old root and
frontier succeed. `copied_develops` uses actual fire2 and retained-key checkpoint
reading. It does not anticipate ANN, permute the original schedule, compute the
post-root reading, or invoke an assumed beta law. This is a directed regression
on the existing LAM-copy history, not a new fixed-ANN construction.

## Remaining boundary

This is a general conditional whole-root theorem, not inferred coverage for all
compiled histories. Still needed: derive SupportedFrontier for arbitrary reachable
keyed roots, in particular retained exterior heads and all selected body/argument
conditions. Empty-root owner freshness is not assumed or inferred. Nothing here
crosses intervals where the keyed old root itself is unreadable. General control
simulation, arbitrary trace support propagation, four-port κ and reference
obligation ② remain open. Original `covered` and global entry are unchanged.

Recheck with Lean 4.24.0 through the actual repository entry:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedBetaFrontierRegression --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

A local transparency restriction avoids expanding the large support predicate
during one regression adaptation; kernel checking remains unchanged and the
guard computations use `decide +kernel`. These scoped checks do not constitute
a full-library or legacy-entry build.
