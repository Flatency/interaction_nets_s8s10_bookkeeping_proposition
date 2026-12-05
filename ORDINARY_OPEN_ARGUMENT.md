# Open ordinary arguments from real ancestor scopes

Baseline: published #19 `7e1721a5619377206f94ce9395c4e616d1fa74ee`.
This slice adds an infinite structural class to the unchanged `BodyReady`
interface: any finite ordinary-readable **lambda-free** open argument tree
(variables/applications), with arbitrary ordinary-transparent physical seams.
It is not restricted to a direct variable wire or to the regression term.
No default entry point, default audit list, public report contract, or existing
`NativeCheckpointCoverage.covered` definition is changed.

`NativeOrdinaryOpenArgument.compiled_ready` assumes closed source compilation
with arbitrary APP/LAPP annotation, a real `RefFire` prefix whose frames satisfy
existing `NativeKeyedHistorySupport.Allowed` (beta or shape-preserving control),
a current actual LAM/APP pair, and one actual keyed root-descendant path to its
operand. At that path's actual lexical environment it requires one successful
OLD ordinary operand observation whose term is lambda-free. It derives the
existing all-fuel `NativeKeyedBetaNfrcTrace.BodyReady`. No local Tree, cut checker,
Core, future term, future read, or source-beta conclusion is supplied.

The proof uses actual imported interfaces, not replicas:

* `NativeOrdinaryLexicalAncestry.compiled` supplies the entire old lexical Tree
  from closed compilation and history. `Tree.descendant` supplies the operand
  Tree at the real ancestor frames; ordinary uniqueness aligns its value with
  the supplied old observation. Every selected shared occurrence obtains its
  own body Tree from the same old root.
* `outer_queries` proves that all actual finite operand queries belong to the
  successful read's outer environment. It permits a different template
  environment and arbitrary input stacks. Induction follows the semantic Tree,
  including transparent follow edges; lambda-free syntax prevents introduction
  of internal lexical owners.
* `operand_safe` is stronger in a different direction: it accepts **any**
  ordinary semantic operand Tree, including lambdas. Compatibility transports
  its actual old finite read to empty and use stacks. The real installation
  theorem `NativeKeyedBetaEmptySupport.argument_safe` then proves `ReadSafe`
  against both consumed heads. The only lexical side condition is `i ∉ Γ`;
  no seam or retained-port safety is guessed.
* `sites` derives this freshness from the body's actual visited cut environment
  being duplicate-free, and derives every queried-owner exclusion from
  `cut_outer_absent`. Body reentry compatibility also follows from its Tree.
  `residual` feeds these facts to the existing frontier theorem, preserving its
  zero/multiple logical contraction count.

The regression compiles, all APP,
`λh.(λx.(h x) x)(λz.(λu.u u)(h z))`.
Actual beta `(3,2)` shares the lambda argument. Actual LAM×NFRC− `(1,0)` moves
root demand, producing lambda 14, positive demand 15, negative demand 16.
The selected nonidentity beta is `(9,8)`. Its operand port `8.1` is wired to
APP `12.2`, and reads `h z` as `app (var 1) (var 0)` at actual scope `[7,14]`.
The explicit root path crosses demand 16 and negative fan 6, with its actual
producer key pushed. The h leaf additionally crosses fan 13 and demand 15.
`ready` derives support from that old path/observation, without using a computed
whole-root value or count. `supported_suffix` plugs into the existing mixed
trace. `two_logical_betas` constructs the final keyed read and two source beta
steps through `root_develop`; only the OLD root read and frontier count are
kernel evaluated, never the desired post-read.

The no-capture proof is deliberately narrower than `operand_safe`.
`query_owner_need_not_be_outer` checks in this same reachable graph that the
larger ordinary-readable lambda subtree at `5.1`, scope `[14]`, queries internal
owner 7. Thus `queried ⊆ Γ` cannot simply be asserted for arbitrary lambda
arguments. This is an obstruction to that intermediate lemma, not a beta
semantic counterexample. A next generalization must distinguish internal
operand binders and justify their separation from body insertion frames.
The current theorem also does not cover local ordinary-unreadable/copied-front
operands, arbitrary copy histories, future four-port simulation, or general
public scheduling admission. Reference obligation ② remains open.

Validation uses Lean 4.24.0 and the user-facing scoped entry point:

```sh
python3 scripts/verify.py --toolchain-bin /path/to/lean-4.24.0/bin modules S8S10.NativeOrdinaryOpenArgument S8S10.NativeOrdinaryOpenArgumentRegression
python3 scripts/verify.py --toolchain-bin /path/to/lean-4.24.0/bin --manifest scripts/axioms-native-open-argument.json audit
```

The finite manifest audits all 23 new public theorems; the independent whitelist
rejects all transitive axioms except `propext`, `Classical.choice`, `Quot.sound`.
Module evidence: `20261205T015536Z-wu4h42dz`; audit evidence:
`20261205T015617Z-o6uzcmnb`. Delivery includes exact patches, source blob manifest,
these logs and the whitelist. No heavy entry point/full-library/default broad
suite was run; no large caches were copied, moved or deleted; no push.
