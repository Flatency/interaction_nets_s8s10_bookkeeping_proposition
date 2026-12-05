# Non-direct beta: support from empty-stack reads and lexical queries

The exact context demand theorem gives a source-independent proof of two
parts of old beta support. If a physical body cursor reads from empty
stacks, revisiting the selected APP would contain a smaller read at the
same body cursor. It cannot do so: the fixed view tree is compatible at
every context, and has one size even when the lexical environment differs.
The same argument, using the APP's operand child, proves `argument_safe`
whenever that old operand also reads from empty stacks and the lexical
environment excludes the retiring lambda. At a surviving entry the only
possible read of that lambda would otherwise query its absent binder.
These are deductions from reads of the actual old graph, not no-reentry
hypotheses.

`NativeKeyedBetaScopeDemand.queried` collects the binding owners actually
queried by the finite old operand in its real keyed context. If the
inserted body frames do not contain any of these owners, the checked
lexical renaming follows. Unused owners may repeat. Together the old
empty-stack reads and actual query noncollision derive the local support
and its installed read. `NativeKeyedBetaEmptyFrontier.root_develop`
applies the same criteria to every selected occurrence in the old root
read, deriving the existing counted source development. There is no
supplied post-read or target state.

The real copied ANN-last trajectory supplies a non-direct β whose
**local body**, not just its root, is unreadable for every ordinary fuel
and environment. A match to the physical negative/positive fan corridor
makes the empty-stack keyed body succeed. The old operand and actual body
spine supply the remaining conditions; the Lean theorem derives the
installed argument at the real post-β socket.

This slice is not a claim that both empty-stack reads or query
noncollision come automatically from every compiled public trace.
Nested beta reentry with relevant stack prefixes and other dynamic
binding cases remain distinct. No coverage predicate or standard
semantics is changed.

Exact lexical boundary: once the old, fixed view tree is successfully
read, `rename_safe_iff` proves the lexical support iff inserted frames have
no queried owner. `rename_read_iff` returns the usual raised de Bruijn term
when the condition holds; `rename_read_blocked_all` proves failure at
every fuel when it doesn't. The actual old argument fixture succeeds
after inserting a duplicate **unqueried** owner, but fails after inserting
the **queried** owner. These added environments are diagnostics on real
old geometry, not purported reachable erroneous beta contexts.

Verify with pinned Lean 4.24.0:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedBetaEmptySupport S8S10.NativeKeyedBetaScopeDemand S8S10.NativeKeyedBetaEmptyFrontier S8S10.NativeKeyedBetaEmptyRegression --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-beta-empty.json --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```

Four module checks and nineteen scoped transitive-axiom checks were run.
This is not a default, legacy aggregate or full-library audit.
