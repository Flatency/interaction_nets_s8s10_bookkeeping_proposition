# Root read preservation from non-front producer history

This extends `cb6593a` to the copied-binder case for actual LAM-copy requests
whose retained producer record decodes as `(q, false)`. Here `false` is the
front flag returned by `LampingReadbackConstruction.fork`; it is not a test
label supplied in place of the real history.

`NativeLamNonfrontRead.boundary_forward` takes a closed compiled source,
an actual reachable prefix, the real LAM-copy firing, the actual request
record and its non-front decode, and one successful finite old public-root
read. It produces a successful read of the same term in the actual new net,
using its actual retained keys, for every incoming fan context.

There is no `Shape`, `OnlyRetainedBinders`, `Check`, `Marked`, no-reentry,
leaf-head, new-path or target-reading premise. Both application children,
transparent fan steps, copied-binder queries and repeated visits to the
physical copied lambda are covered. The proof is one-way; it does not
assert reverse preservation, a uniform fuel bound or termination.

The source-history link is `NativeLamNonfrontKeys.other_labelKey_ne`.
Its actual producer-record uniqueness theorem excludes the selected key
from every other node's annotation. The new `nonfront_isolated` wrapper
turns that result into preservation of the request stack at every retained
physical inspection. It does not assume successful key recovery for all
nodes or a public same-key report.

`NativeLamLatestCopiedFrame.Tracked` records only the latest copied lexical
frame and its current branch head. A real request push followed by the old
lambda supplies a new latest frame. Older frames may have the same physical
old owner and different new partners. Retained lambda frames and actions on
other keys preserve this local invariant.

At a copied-binder query, old read success forces the copied owner to occur
exactly once in the current lexical environment. Only at that leaf does
latest-frame tracking therefore imply `Choice` for the uniquely queried
frame. The current request head is the selected frame's branch; neither
this head nor its index was a premise. The ordinary retained-binder case
continues to use actual frame validity and allocator freshness. The existing
relational reader proof supplies post-copy layers and finite read transfer;
this change proves the needed dynamic Check instead of assuming it.

The generic `boundary_of_isolated` exposes a stronger static isolation
premise for other applications. The public non-front theorem derives that
premise from the retained record, so callers of `boundary_forward` do not
provide a new old-tree predicate equivalent to Check.

`NativeLamNonfrontBoundaryWitness` uses the existing closed delta-delta
execution, after one actual beta and before LAM5 / request4 is copied.
Its real request still has the source input-fork record in the function
site. The old root reads in seven layers, and all four combinations of the
two copy entrances and two internal APP children reach copied binder5.

For each of those four actual paths, source-history key isolation proves
that internal fan7 cannot overwrite the request bit. `whole_word_match`
extracts the actual full event word and proves that its final request stack
is the entered branch bit followed by the original stack. The word adds an
entry bit; it is not required to be balanced or Marked. `paired_entry`
uses the actual installer to identify the fresh lambda as `8+b` and its
singleton binder index as zero. `root_transferred` then invokes the general
non-front boundary theorem, with no hand-built body certificate, leaf check,
frame correspondence or new read supplied.

The decoder-flag premise is essential to the history argument used here.
Previously proved real front=true producer examples have multiple live
fronts sharing the same key, so their intervening pops and restoring pushes
need additional branch-preserving history evidence. This candidate does
not generalize isolation to front=true, and makes no claim that those
examples violate semantics.

The coordinating thread's `NativeCopiedBinderLeaf.installed_leaf` already
provides negative-corridor installation geometry. That proof is not
reimplemented or imported into this exact-cache candidate. For a non-front
request, corridor nodes are distinct from the request and cannot write its
key; this is the no-last-write case of that interface. For general
front=true history, relating a last write to the selected dynamic frame
remains a separate obligation.

Only these three modules and this scope note are added. Earlier sources,
entry points and default audits remain unchanged. Validation uses fixed
Lean 4.24.0 and the matched lightweight dependency cache, without rebuilding
old heavy entry points or claiming a full-library/default-audit pass.
