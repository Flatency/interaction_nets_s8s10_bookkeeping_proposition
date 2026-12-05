# Residual request effects after first contact

This extends exact first-contact tree `35bccdb`. The first request block
may leave a pending bit or consume an earlier bit. Its actual residual
stack is passed to the remaining path; it is not required to equal the
incoming stack and is not required to satisfy `Marked` on its own.

`NativeLamRequestResidual` provides exact finite stack calculations:

* `Cut.residual_run` factors the complete old word at the extracted cut,
  using the actual prefix's stack effect.
* `Cut.body_suffix_stack_eq_of_run_eq` compares actual old/new continuations
  from the pushed body stack, even when their event words differ. A finite
  word-execution equality supplies the terminal selected-key equality.
* `eraseIdle` removes only inert events. Push bits and pop order are kept;
  this suffices for the real old/new lambda/push reorderings in the example.
* `Events.head_of_run` and the complete-word variants derive an actual
  terminal head from a finite event-word calculation. The complete-word
  marker bit is not assumed to equal the first request's branch.

These results concern one actual retained request key. They require actual
continuation paths; a word equation alone does not install or construct a
new physical suffix. They do not establish agreement on every other key.

`NativeLamResidualLeaf.copied_leaf` follows a real old suffix from the
spliced body point to the copied binder. Old read success supplies uniqueness
of the selected lexical frame. Running the **whole** physical word supplies
the final head, which must select that frame's branch. This proves `Choice`
and the leaf `Check 1`; the installed variant connects to the actual binder
front without assuming a target read. Dynamic frame validity, the old wire
and route remain explicit in the installed variant. A whole-word head
certificate is still a substantive condition, not a consequence of old
success alone. In particular the two predicates “head restored to an
incoming bit” and “head selects this copied frame” must not be confused.

There are three complete-read classes beyond the local leaf:

* `NativeLamRetainedBinderRead.boundary_forward` is an automatic whole-boundary
  class. `OnlyRetainedBinders` checks the actual finite old read tree:
  each variable leaf queries an owner other than the copied lambda. It
  permits copied-lambda revisits, arbitrary successful fan steps and both
  application children. Old success at the same fuel excludes truncation
  and stuck nodes. Real principal/request geometry makes each copied-lambda
  frame setup receive the actual just-pushed bit, so the predicate implies
  the complete dynamic Check. Actual post-copy reading then follows from
  the existing relational theorem. No new path, frame relation at the root,
  complete Check or Marked premise is supplied. Copied-binder queries are
  explicitly excluded, so this is not unrestricted LAM-copy preservation.
* `NativeLamResidualBody.ordinary_body_from_path` handles the existing
  structural ordinary `BodyTree`, including both application children. Old
  success at the original path start gives success at the cut; actual request
  pushing and allocator freshness then discharge the existing body-read
  interface. It concludes equality of the complete **cut subterm**, not the
  full original term. This structural class excludes internal fan/force
  nodes and consumed-owner/request re-entry.
* `NativeLamReadSpine` handles actual finite lambda/follow paths, including
  arbitrary transparent fan traversals and repeated physical lambda owners,
  ending at one binder. `NativeLamResidualSpine.paired_forward` compares such
  paths by their terminal dynamic frames. Initial depths, terminal frame
  correspondence and query-specific membership imply equal lambda counts
  and binder positions. For a retained binder, `retained_forward` derives
  query membership from the actual firing, resident owner and valid frames.
  New spine and terminal-layer geometry are explicit conditions; no target
  read, complete Check, index-equality premise or global owner renaming is
  used. This unary path class has no application node.

The real closed-source delta-K regression in `NativeLamDeltaKResidual`
executes the pending LAM6 / request11 firing. Its first request pushes false,
so `[idle,push false]` is not `Marked`. The old body suffix
`[pop,idle,push true,idle,pop]` and new suffix
`[pop,idle,idle,push true,pop]` both consume the pending false bit and return
the older stack. `new_full_events_from_cut` calls the generic real
`Cut.splice` and then joins the actual new suffix. Thus the complete new
root path is physically witnessed despite the un-restored first block.

The old terminal environment `[6,9,6]` and new `[13,9,12]` both query retained
binder9 at index1. Its positional agreement is derived using the actual
fire, resident binder and valid dynamic frames. `root_forward` instantiates
the general retained-spine theorem on the two actual paths and old read
success, producing the new complete root read. It does not call the previous
dynamic-Check root proof or assume the new read. The residual stack equation
is separately established from the real path words; it is not presented as
sufficient by itself to prove binder alignment.

`NativeLamRetainedBinderWitness` also applies that old-tree-only boundary class
on the same delta-K root: the finite old predicate reduces to `9 != 6` for
every incoming context. The new root result follows using only actual old
success, that predicate, and the real compiled firing. This proof does not
need the hand-constructed new spine or a supplied dynamic frame relation.

Outside the retained-binder-only class, the remaining general obligation
is physical and lexical suffix coverage:
construct the new continuation for every required old branch, and at every
copied-binder query show that the final request bit selects the unique old
bound occurrence's paired new owner. A single Events path does not cover
both children of an application. This change does not claim unrestricted
whole-root LAM-copy preservation or infer suffix scope from stack balance.
The new negative-only compiler Binder corridor result from the coordinating
thread is not duplicated or imported here; this candidate stays independent
of its newer dependency profile.

No prior source, heavy entry point or default audit is changed. Validation
uses the fixed Lean 4.24.0 executable and existing exact-source lightweight
artifacts. Full-library and default audits are outside this candidate check.
