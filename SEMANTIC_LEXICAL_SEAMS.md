# Lexical certificates across shared β seams

`NativeSemanticLexical.Tree` gives ordinary syntax over the actual wires.
Unlike compiler `SyntaxAt`, it allows a transparent follow before any
subtree. Its variable leaves certify a lexical index and a `Nodup`
environment. It supplies both ordinary reading and a strict keyed
reading at one fuel for all incoming stacks, and is compatible with
any pair of body stacks at any budget.

`NativeSemanticLastWrite` shows that every path in this class has no
positive-principal pops. Its exact head equation includes the last
push in the **whole** descent, including pushes before a λ or APP.
`NativeSemanticCutCore.core_iff_last_write` plugs this into the
existing substitution Core for the physically installed two-layer
copied binder operand: at each actual cut, if its path wrote the
producer bit, the arriving bit must agree. The lexical exclusions
needed for capture avoidance come from the old tree, not an assumption
about the new read.

The regression uses the real closed source
`λh.(λx.(h x) x)(λz.(λu.u u) z)`.
The initial compiler certificate and actual port installation construct
the substituted argument tree: it is ordinarily and strictly keyed
readable, but no `SyntaxAt` exists there. Its path pushes at a negative
fan **before** reaching a λ; the final variable corridor has no push.
Thus testing only the final corridor misses the observed bit.

Checked with Lean 4.24.0. The targeted modules and transitive axiom
checks pass; the full library and legacy aggregate were not rerun.
No general source theorem produces this certificate after every
physical β; positive-principal pops and ordinary-unreadable local
bodies remain outside this class. The public all-schedule statement
of obligation ② is unchanged.
