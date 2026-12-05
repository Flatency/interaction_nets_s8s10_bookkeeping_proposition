# Ordinary ancestry supplies lexical Trees and variable-argument readiness

Exact base: draft PR #19 commit
`40b7ac2e70d2cfef849165a5ec96d51c82068e95`. This slice adds three light Lean
modules and this document; no existing source, public contract, default
entry or default audit manifest is modified. No LAM-copy or D0 case is
reproved. The dependency is the actual integrated code, not module copies.

`NativeOrdinaryLexicalAncestry.of_read` constructs `NativeSemanticLexical.Tree`
from a finite **old ordinary** read, initial environment `Nodup`, and the
existing `NativeBetaScopeHistory.Ancestors` at that term's tree size. Each
ancestor supplies a successful read of its physical body in the same old
graph with a size lower bound. The existing `lambda_fresh` theorem excludes
a repeated lambda frame: its body cannot be both the same size as an
ancestor and strictly smaller. Transparent follows are handled by fuel
induction. No new freshness invariant or target reading is assumed.
`of_root` discharges both lexical premises from the empty environment;
`at_descendant` then derives the exact Tree at every actual keyed descendant.
An arbitrary open read still needs justified ancestry and initial Nodup.

`compiled` / `compiled_local` use the actual existing
`NativeKeyedHistorySupport` theorem for arbitrary finite beta / shape-
preserving control histories from closed compilation. They infer the old
root/local Trees automatically, retaining the source beta development.
`Allowed` is the existing structural action class, not a new read/check
predicate. These results cover shared syntax after substitution, even
where compiler `SyntaxAt` no longer exists.

`NativeBinderArgumentReady` discharges an existing support obligation for
a reusable current geometry: APP.argument is actually wired to a lambda's
binder port. Its owner must be in the actual caller environment because
the old operand read succeeds. A semantic body Tree proves that this owner
is absent from inserted body locals and differs from the consumed lambda;
node tags exclude the consumed APP. The operand has no stack demand.
`sites`, `core`, and `residual` derive the existing predicates, not new
variants. `compiled_ready` concludes the unchanged all-fuel
`NativeKeyedBetaNfrcTrace.BodyReady` directly from closed compilation,
the real allowed prefix, the active pair and the current operand wire/tag.
It assumes no local read, Tree, Core, Residual, per-cut condition or desired
post-read. All outermost shared occurrences use their own actual lexical
environment and remaining reader fuel.

The directed regression reuses the existing closed source
`λh.(λx.(h x) x)(λz.(λu.u u) z)`, all APP. It performs real outer beta
`(3,2)`, then real `LAM×NFRC− (1,0)`, and selects beta `(9,8)` inside the
now-shared argument. Its operand `8.1--7.1` is the variable z. The new
`ready` proof depends only on closed source, actual mixed prefix and this
geometry. It does **not** use the computed old read/count or a manually
assembled body certificate. `supported_suffix` plugs it directly into the
existing `NativeKeyedAdminTrace.SupportedFire` interface.
`two_logical_betas` applies the actual existing `NativeKeyedUseFrontier.root_develop`
and constructs a successor root read with exactly two source beta steps.
Only the selected step's old read at fuel 40 and old occurrence count 2
are evaluated; the successor term/read is not computed or supplied.

Limits: readiness is proved for a directly wired variable operand, not
an arbitrary open term or a positive-fan-selected operand. The parent's
two-layer copied-operand theorem remains separate. General open-argument
read safety and capture avoidance still need source/history support.
The automatic compiled Tree theorem uses ordinary-readable prefixes;
it cannot be carried through a genuinely ordinary-unreadable interval
without additional reasoning. No enlarged legacy `covered`, complete
obligation II, public-scheduler admission or one-to-one physical/logical
beta claim is made. The regression is RefFire-reachable, with its actual
pairing oracle; no new public-report contract is imposed.

Reproduce from the worktree with the existing light cache:

```sh
python3 scripts/verify.py modules S8S10.NativeOrdinaryLexicalAncestry S8S10.NativeBinderArgumentReady S8S10.NativeOrdinaryLexicalRegression --toolchain-bin /path/to/lean-4.24.0/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-native-ordinary-lexical.json --toolchain-bin /path/to/lean-4.24.0/bin --timeout 120
```

Delivery contains exact commit/tree/blob evidence, patches, scoped entry-
point logs, and a separate transitive axiom whitelist allowing only
`propext`, `Classical.choice`, `Quot.sound`. Lean is pinned to 4.24.0.
No full build, old heavy entry or default broad audit is run; no push.
