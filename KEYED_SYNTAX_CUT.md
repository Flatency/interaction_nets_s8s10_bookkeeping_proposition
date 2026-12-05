# Complete selected β support in the one-copy syntax class

The previous result protected the nonempty operand's inspected producer
key along all body paths. It did not supply body reentry exclusion,
wire survival, or capture-avoiding lexical reindexing.

`NativeKeyedSyntaxCut.compiled_core` now supplies the complete old
`Core` for this selected β:

1. Compiler syntax at the old body gives replay in any stack context and
   at any fuel. This discharges the body reentry check.
2. The original binder-use corridor preserves the syntax certificate's
   lexical distinctness through negative-fan steps. At a selected cut,
   its lexical context is literally `locals ++ i :: Γ` and is distinct.
3. The retained two-layer copied operand queries only an owner in Γ,
   by its old successful read. That owner is therefore absent from the
   new locals. Distinctness also excludes the retired λ from Γ.
   The old wire, stack and lexical support follow without extra cut guards.

The theorem is for arbitrary closed terms/placement and literal finite
beta-only prefixes followed by the stated actual lambda copy. It still
requires the specified APP/operand physical geometry, a decoded request,
successful old local reads, and `SyntaxAt` at the **actual** lexical
environment, not just a graph shape at an arbitrary environment. Deriving
these hypotheses for arbitrary shared histories remains open.

A genuine two-branch regression instantiates the theorem with the actual
caller environments and derives both local Core certificates, the full
old root Residual, and the exact two source beta contractions. No
target-read premise or blanket evaluation of the support predicate is
used. Lean 4.24.0; 11 scoped axiom checks.
