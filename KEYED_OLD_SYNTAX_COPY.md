# Deriving post-copy syntax from old compiler routes

Base `7b014a07435e01e73c8b06a975348e470145bb0a`, tree
`d7fee593e404d688a7fd258d639c773c5469c73e`, is preserved unchanged.
Only three new Lean modules and this note are added. No default entry or audit
list changes, publishing, or cache copies/deletions are involved.

## Removed premise

`NativeKeyedOldSyntaxCopy.syntax_retained` proves, for the actual LAM×DUP−
installation on any regular active graph:

* old `Compiler.SyntaxAt g env e t`;
* retained root endpoint `e.away p n`;
* copied owner `p ∉ env`;

imply `Compiler.SyntaxAt (output g p n) env e t` with exactly the same term,
environment, and endpoint. No post-copy read or syntax certificate, per-node
retention predicate, per-fan key inequality, or target term is assumed.

The proof uses the real `FanNativeWires.wire_iff`. A binder-use route cannot
start at a principal port. In particular it cannot traverse the consumed
request fan, whose principal is wired to the copied lambda principal.
Every inner lambda head is also retained: otherwise its incoming syntax
socket would have to be the consumed request's principal, contradicting
retention of that socket. APP/LAPP nodes and binder owners survive by their
tags and the old lexical scope. Structural induction then transports all
variable routes, nodes and wires, including arbitrary finite nested syntax.
The environment condition concerns the chosen local certificate, not global
physical-owner freshness or uniqueness of actual reader environments. An
arbitrary certificate environment is enough for stack shape, but is not
interchangeable with the actual reader environment required by lexical Core
checks. The fresh-frame construction below supplies that missing link.

`fire_syntax` adapts this to actual RefFire. `compiled_body_compatible`
replaces the previous one-copy class's post-copy syntax premise with the old
certificate and its local entry/scope facts. The specialized
`compiled_beta_body_compatible` additionally derives both body and operand
entry-retention facts from the selected old beta's active tags and scope.
It composes the preceding real producer-history and StackEffects proofs;
no empty-stack operand or desired post-read is introduced.

## Actual client and exact boundary

The client reuses `λh.(λx.(h x) x)(λz.(λu.u u) z)` and its verified outer
beta followed by LAM-copy. Its old `u u` certificate is obtained with the
actual `Compiler.emit_syntax` and `bindTree_read_path` implementations:
local emission starts at 10, binder layout at 11, and their nodes/wires are
kernel-checked as contained in the real pre-copy net, using the local
environment `[9,1]` (u and h, excluding copied z). No post-copy syntax
tree or root read tree is manually reconstructed. `derived_body_syntax`
then follows from `fire_syntax`; `derived_compatible` covers every actual
finite body descendant and every operand fuel at least two.

`NativeSyntaxFreshFrames.insert_fresh` inserts any distinct list of IDs
at least `g.nextId` between `pre` and `tail` in an old certificate whose
old environment IDs are below that bound. It proves SyntaxAt at the enlarged
environment with the exact renaming `if idx < pre.length then idx else
extra.length + idx`. Lambda induction lifts this renaming; local variables
remain local and outer variables shift. Every nested old binder is below
the allocation bound, so no per-nested-binder freshness certificate is needed.

`fire_with_copy_frame` inserts the actual new owner `f.before.nextId+b.toNat`
and transports the certificate through the real copy; allocation proves its
freshness. The regression's `actual_lexical_certificate b` pairs the actual
root-to-body Descends path with SyntaxAt at precisely `9 :: [12+b.toNat,1]`.
Thus it supplies the real `i::Γ` certificate, not only a shape certificate
at a separate environment. It composes the previously checked occurrence
path and two syntax edges. No Core proof is duplicated here.

The same real history shows why unrestricted old-syntax transport is false:
`old_copied_owner_syntax` gives the retained operand `8.1` an old certificate
under `[7]`, where owner 7 is about to be copied. Afterward that endpoint
reaches the new positive fan principal. `no_post_operand_syntax` proves that
it has **no** SyntaxAt certificate for any environment or term. It remains
keyed-readable from its actual branch contexts, as already proved. This is
a boundary of ordinary compiler-syntax retention, not a beta/② counterexample.
It does not claim that absence of p from the entire environment is necessary
when p is present but never queried.

The geometric syntax theorem can be applied after any history when its old
local certificate and scope facts hold. The compiled compatibility adapter
still uses the preceding **beta-only prefix plus one copy** producer class.
We have not shown that every arbitrary beta prefix supplies the old local
certificate, nor extended InputFans isolation through earlier copies/COMM.
Old request decoding, local APP/use geometry, old operand success, and the
remaining beta scope/ReadSafe conditions retain their earlier status. This
slice does not duplicate body/cut separation, prove an ordinary halt, complete
arbitrary beta substitution, or enlarge `covered`.

## Reproduction

Use pinned Lean 4.24.0 with the existing lightweight dependency cache:

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedOldSyntaxCopy S8S10.NativeSyntaxFreshFrames S8S10.NativeKeyedOldSyntaxCopyRegression --toolchain-bin "$LEAN424_BIN" --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-old-syntax-copy.json --toolchain-bin "$LEAN424_BIN" --timeout 120
```

The scoped audit and independent transitive whitelist cover all 18 public
new theorems; the whitelist allows only propext, Classical.choice and
Quot.sound. Exact commit/tree, patch, file blobs, logs and JSON evidence are
in the delivery directory. No old heavy entry, default audit or whole-library
check is claimed.
