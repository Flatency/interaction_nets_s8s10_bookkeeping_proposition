# Old-key observations and compilation history

This extends the finite keyed body proof. The default library entry is
unchanged; fifteen declarations are added to the default axiom audit.

`NativeKeyedObservedKeys.observed` follows the real old `rawMove` tree, with
its actual successor stacks. It records only keys at positive fan principals.
Negative fans write a bit but do not inspect the incoming stack. A stuck
positive principal still counts as an observation.

`compatible_of_observed` proves that incoming stacks equal on these old observed
keys satisfy the existing `NativeKeyedBetaBody.Compatible`. It assumes no term,
new graph or successful target read. The single-layer proof tracks preservation
of agreement through both push and pop. `compatible_push` permits a changed
stack at any unobserved key. This is conservative: it compares full initial
stacks at observed keys; some tails or initial contents masked by prior pushes
could also be irrelevant. No necessity/minimality claim is made.

`NativeKeyedLexicalFootprint.ordinary_unobserved` proves a stronger useful case:
any successful ordinary *local* operand read yields an empty observed footprint
for every incoming keyed stack. Hence `compatible_of_ordinary` supplies the
cross-stack condition for **all** pairs of stacks. It needs no ordinarily readable
root, no global absence of positive fans, no physical-owner freshness, and no
lookup equivalence between ordinary first-index and keyed singleton semantics.
It uses ordinary readability only to identify a finite physical shape with no
positive-principal test; it does not identify ordinary and keyed term values.

`syntax_compatible` calls the existing `Compiler.SyntaxAt.read` and ordinary
transparency lemmas. Thus the compiler's physical syntax/lexical-edge certificate
in any containing well-formed graph automatically supplies this condition, even
with positive fans elsewhere. `compiled_compatible` uses the real
`DemandTransparentRead.compile_at_bound` for every closed source and APP/LAPP
placement. No replacement reader or compiler model is introduced.

The history checks reuse existing trajectories, not new term enumeration:

- In `NativeBetaEnvironmentWitness.once b`, the actual retained x-fork key is
  recovered as `some (.input (.site [.body,.arg,.fn] (.fork [])))`. Both real
  lexical entrances push their branch bit before reaching the selected x at
  index one. These use stacks are proved different from the argument's empty
  stack. Existing old operand reads then imply Compatible through the general
  theorem, for both the open variable and open lambda arguments. No post-beta
  reading or source contractum is assumed or recomputed.
- At the already-existing `NativeAnnLastWitness.s2` after actual LAM-copy, both
  pending operands have ordinary local variable reads. Their actual public
  labelKey cursors are therefore compatible at arbitrary stacks. The same
  reachable checkpoint has a positive/negative fan pair with recovered common
  producer key, while its ordinary root fails for every fuel and environment.
  This establishes applicability beyond an ordinary-readable-root premise;
  it does not newly establish the whole beta transition there or a new ANN rule.

What this does not infer from arbitrary history: whether a general residual
operand still has a lexical SyntaxAt certificate or an ordinary local read;
if it contains positive tests, whether the actual use/original stacks agree on
its observed keys. Producer-origin freshness alone has not been proved to supply
that agreement. Nor are the remaining body head/use retention, argument ReadSafe
or RenameSafe conditions derived here. The existing stack-sensitive counterexample
still prohibits silently importing physical-sink-only size/freshness invariants.

## Precise root-count reuse boundary and next interface (design, not a theorem)

`NativeBetaReadableDevelopment.develop/root_develop` consume the ordinary
`DemandTransparentRead.readAt`, with ordinary `Ancestors` and its support
inference. They cannot be called on a keyed read by substituting rawMove.
The actual `NativeReadableBetaAdapter.complete` combines that non-direct theorem
with the existing identity theorem. It can still be used unchanged after the
already-proved early-ANN exchange obtains an ordinary readable root; the
`NativeAnnGeneralBetaExchange.keyed_trace` route already sums its returned counts.
This candidate does not add another such adapter or assume a desired beta law.

For arbitrary keyed roots, the minimal next structural interface is a finite
old-cursor root-support predicate and development recursion:

1. At a selected APP occurrence, call the actual
   `NativeKeyedBetaBody.firing_occurrence` using its body Supported/notCut and
   surviving entry. Return the derived contractum with count 1 and stop descending
   this selected occurrence (a syntactic frontier, not an assumed theorem that
   physical APP occurrences never nest).
2. At an unselected layer, require old retained-head geometry. Use
   `NativeKeyedBetaBody.retained_move` and `children_away` to preserve the layer;
   recurse with the actual successor stack. Binder count is 0, lambda/follow
   inherit count, application adds child counts.
3. Reuse `Schedule.Steps Term.Beta`, `Term.Beta.body/fn/arg` and count addition.
   The ordinary module's `context` and `append_steps` are private, so directly
   calling those names is not an available public interface. A small public
   relation-level lifting/concatenation lemma (or a narrow extraction of those
   exact proofs) is needed; no duplicated ordinary graph proof is needed.
4. Prove the new root-support predicate from history separately. An empty
   selected frontier yields 0; shared multiple frontier occurrences yield their
   summed counts. Trace composition adds those counts, not physical trace length.

The ordinary `develop` has already inferred its stronger old-root conditions;
the proposed keyed recursion does not yet do so. No new whole-root coverage,
original covered expansion, unreadable-interval simulation or completion of
reference obligation ② is claimed by this slice.

## Recheck

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedObservedHistory --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

These scoped checks do not constitute a full-library or legacy-entry build.
