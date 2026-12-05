# COMM readback with distinct recovered front keys

This update stacks on #18 at
`ff22f5a6aec93da851a905292b5ad2f64ff1d562` (tree
`40bda27c2507084ba7ea7ac21c33c2ac262b8189`). It adds the opt-in modules
`S8S10.NativeRelationalRead` and `S8S10.NativeCommFrontAlignment`.
Both Lean blobs are unchanged from verified candidate
`ce55c22a45479422f206bab5ed1ac74a4fd0dadd`; the relational interface is the
original shared implementation. The default import entry is unchanged.

## General actual COMM theorem

`NativeCommFrontAlignment.root_equiv` proves equivalence of successful
finite executable root reads before and after an actual COMM, for every
result term and incoming context. Its hypotheses are:

- an old native net well formed at boundary `[.neg]` and a genuine COMM
  `RefFire`;
- successful retained producer-record and `fork` decoding at both old fans;
- distinct recovered keys `p` and `q`, with the negative decoded front bit
  `true` (the positive decoded front bit is unrestricted).

The result covers arbitrary auxiliary matching, including internal
feedback. It assumes neither a matching final read nor survivor-key
agreement: actual native firing preserves retained-node keys.

`normalize` obtains physical mates from polarity, unique incidence and the
actual installer, including the grid and its recovered row/column keys.
An internal crossing pops one p bit and pushes the distinct q key, so
induction on the remaining p-stack length handles repeated feedback.
At an exterior mate, the actual retained reader layers and recursive
children agree. With empty p, the old side takes one negative push hop,
then both layers are stuck; failure contexts need not agree.

`alignment` instantiates `NativeRelationalRead.Alignment` on equal
incoming environments/contexts and actual routed endpoints. The interface
permits independent finite transparent paths and compares binder lexical
indices exactly. `iff_readable` supplies the whole-root equivalence without
a uniform hop bound or fuel ratio. COMM does not use ANN's four-hop bound.

## Local certificates retained

`NativeCommFrontRead.crossing` proves the actual push-q/pop-p versus
pop-p/push-q exchange. `NativeCommFrontFeedback.feedback_crossing` handles
P0--N0 feedback from N1: p stack `0^n1 ++ tail` takes `2*(n+1)` hops to
corresponding P1 interfaces with the same complete final stack.
Its `outcome` classifies every finite p stack for that single-loop shape.
Old/new exit handles differ; actual routing relates their interfaces.

## Boundaries and verification

The result is finite readback equivalence for the stated recovered-key
class, not termination, universal decoding coverage, compiler adequacy,
a rule-selection theorem, or source-reduction projection. It does not
cover `front=false`, equal-key COMM, or LAM-copy. The larger bridge from
`ResidualRequests.requestAt.front` to the decoded bit is not rebuilt here.

Use pinned Lean 4.24.0 through the public verification entry:

```bash
python3 scripts/verify.py modules S8S10.NativeRelationalRead S8S10.NativeCommFrontAlignment
python3 scripts/verify.py audit
```

Append `--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin` if needed.
The default audit preserves the prior 66 declarations and adds
`NativeCommFrontAlignment.root_equiv`, `.normalize`, and
`NativeRelationalRead.iff_readable`. These checks cover the requested
modules and default audit, not the full library.
