import S8S10.LampingResidualBinding
import S8S10.LampingNamedBindingExamples

namespace S8S10.PortOrigin.LampingPortAncestry

open Lamping Lambda.Labelled
open LampingProjection (encode direction address)
open FiniteSourceHistory (initial)
open LampingResidualOrigins (wire)
open LampingReferencePaths (SourceView)
open LampingResidualBinding (fromSource fromSource_iff)

/-- Look up the two parents independently. Mismatched pairs can have
    perfectly good parents, so this lookup does not certify binding. -/
def parents (s image : Development.Marked) (v b : Source.Addr) := do
  return (← LampingResidualOrigins.parent s image v, ← LampingResidualOrigins.parent s image b)

private theorem wire_eq (ran : FiniteSourceHistory.run (initial s.erase) cuts = some image)
    (bound : Source.binderAt image.erase v = some b) :
    wire s cuts v b = parents s image v b := by simp [wire,parents,ran,bound,guard]

/-- The positive and negative producer filters access their own marked
    snapshots. The sole final binding test can be replaced by source
    binding and the two residual threads' scope at every step. -/
theorem producer_cell (hist : History ps src dst) (closed : Lambda.Closed src.erase) (endAt : dst.erase = encode a.erase)
    (events : LampingJoinedPorts.events g s key = some ((p,u),(q,z)))
    (left : FiniteSourceHistory.run (initial u.erase) l = some a)
    (right : FiniteSourceHistory.run (initial z.erase) h = some c) (join : c.erase = a.erase) :
    (∃ ws, LampingJoinedPorts.table g s key l h i j = some ws ∧ (v,b) ∈ ws) ↔
      fromSource hist v b ∧ ∃ pos neg first second,
        LampingProducerPorts.positive g u key.1 i = some pos ∧ LampingProducerPorts.negative g s z key.2 j = some neg ∧
        parents u a v b = some first ∧ parents z c v b = some second ∧
        pos.admits s u first.1.1 first.2.1 = true ∧ neg.admits s z second.1.1 second.2.1 = true := by
  rw [LampingJoinedPorts.table_mem_of_runs events left right join,fromSource_iff hist closed endAt]
  apply and_congr_right
  intro bound
  rw [wire_eq left bound,wire_eq right (join ▸ bound)]

/-- At an original negative fork, its own selected use is recovered from
    the variable's copy history. Its proposed owner is an independent input. -/
theorem fork_cell {st : LampingPrefixObservation.Stage} (hist : History ps src dst)
    (closed : Lambda.Closed src.erase) (endAt : dst.erase = encode a.erase)
    (left : FiniteSourceHistory.run (initial st.left.erase) st.leftTail = some a)
    (right : FiniteSourceHistory.run (initial st.right.erase) st.rightTail = some c) (join : c.erase = a.erase) :
    (∃ ws, LampingForkSourceSquare.forkCells g key st i j = some ws ∧ (v,b) ∈ ws) ↔
      fromSource hist v b ∧ ∃ fork pos use first second old,
        DynamicBinderPorts.decode g key.2 = some (.fork fork) ∧
        LampingProducerPorts.positive g st.left key.1 i = some pos ∧
        LampingProducerPorts.variableAddress st.before (fork.uses.get j) = some use ∧
        parents st.left a v b = some first ∧ parents st.right c v b = some second ∧
        pos.admits st.before st.left first.1.1 first.2.1 = true ∧
        SourceEventOrigins.read st.before st.right second.1.1 = some [use,old] := by
  have endpoint : st.endpoint = some a.erase := by simp [LampingPrefixObservation.Stage.endpoint,left,right,join,guard]
  rw [fromSource_iff hist closed endAt]
  cases dec : DynamicBinderPorts.decode g key.2 with
  | none => simp [LampingForkSourceSquare.forkCells,dec]
  | some tag =>
    cases tag with
    | fork fork =>
      cases focus : LampingProducerPorts.positive g st.left key.1 i <;>
        cases socket : LampingProducerPorts.variableAddress st.before (fork.uses.get j) <;>
        simp [-Prod.exists,LampingForkSourceSquare.forkCells,dec,focus,socket,endpoint,LampingJoinedPorts.mem_boundRows]
      intro bound
      simp only [LampingJoinedPorts.accepts,LampingForkSourceSquare.sourceUse,wire_eq left bound,wire_eq right (join ▸ bound)]
      cases first : parents st.left a v b <;> cases second : parents st.right c v b <;> simp [-Prod.exists]
      rename_i pair
      cases h : SourceEventOrigins.read st.before st.right pair.1.1 with
      | none => simp
      | some ls => cases ls with
        | nil => simp
        | cons use rest => cases rest with
          | nil => simp
          | cons old tail => cases tail <;> simp <;> grind
    | _ => simp [LampingForkSourceSquare.forkCells,dec]

private theorem prefix_labels {orig : Lambda.Term} (seed : LTerm) (start : seed.erase = orig)
    (closed : Lambda.Closed orig) {g : AG.ActualNet (AG.Boundary orig)}
    (pre : AG.GraphTrace (AG.ActualNet.initial orig) g fs) :
    ∃ ps lab, History ps seed lab ∧ AG.RootInputs g.net (.inl ()) ∧ AG.Matches g.net (.inl ()) lab.erase := by
  subst orig
  obtain ⟨lab,h,_,labels,inputs,matchAt⟩ := AG.initial_labelled_trace_projection seed closed g _ pre
  exact ⟨_,lab,labels,inputs,matchAt⟩

/-- Pick any checkpoint on any actual Lamping trace to the joined term of
    the native contact. All sampled ports use the same projected suffix.
    No level reading or earlier port table is required at the checkpoint. -/
theorem four_ports {t : Term} (ct : t.Closed) (view : SourceView t r p n xs u)
    {g z : AG.ActualNet (AG.Boundary (encode t))}
    (pre : AG.GraphTrace (AG.ActualNet.initial (encode t)) g fs)
    (suffix : AG.GraphTrace g z gs) (finalMatch : AG.Matches z.net (.inl ()) (encode u)) :
    ∃ m ps, ∃ mid last : LTerm, ∃ proj : Lambda.ParallelHistory mid.erase last.erase,
      History ps (initLabels (encode t)) mid ∧ mid.erase = encode m ∧ last.erase = encode u ∧
      AG.LabelledGraphProjection g z (.inl ()) gs mid last proj ∧
      ∃ tail : History proj.derivation.paths mid last, ∀ x y ws, xs x y = some ws →
        ∀ v b, (v,b) ∈ ws → ∃ mv mb : Source.Addr × Development.Mark,
          wire (initial m) (proj.derivation.paths.map address) v b = some (mv,mb) ∧
          BetaNodeHistoryPreimage tail (v.map direction) (mv.1.map direction) ∧
          BetaNodeHistoryPreimage tail (b.map direction) (mb.1.map direction) ∧
          (∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) mv.1 mb.1 edges) ∧
          ∃ a c, LampingNamedBindings.namePair mid (mv.1,mb.1) = some (a,c) ∧
            LampingNamedBindings.owner m mid a = some c := by
  have closed := (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨ps,mid,head,inputs,matchAt⟩ := prefix_labels _ (erase_initLabels _) closed pre
  obtain ⟨s,_,e⟩ := LampingProjection.replay_history (s := initial t) head.betaHistory
    (by rw [FiniteSourceHistory.initial_erase,erase_initLabels])
  obtain ⟨oldFlow⟩ := AG.encode_flowBalance (encode t) 0
  obtain ⟨oldBalance⟩ := AG.encode_indexed_balance (encode t) 0
  obtain ⟨flow⟩ := pre.flowBalance oldFlow
  obtain ⟨balance⟩ := pre.indexed_balance oldBalance
  obtain ⟨_,red,_,firstMatch⟩ := AG.initial_trace_soundness _ closed g _ pre
  classical
  have before := LampingBindingCursor.trace_domain closed pre
  have same := (AG.Readback.readback_eq_of_matches before firstMatch).symm.trans
    (AG.Readback.readback_eq_of_matches before matchAt)
  obtain ⟨last,proj,align,tail,_,lastMatch⟩ := suffix.labelled_projection flow rfl balance rfl inputs
    before.2.1 matchAt (same ▸ red.scoped closed)
  have after_ := LampingBindingCursor.trace_domain closed (pre.trans suffix)
  have endAt := (AG.Readback.readback_eq_of_matches after_ lastMatch).symm.trans
    (AG.Readback.readback_eq_of_matches after_ finalMatch)
  refine ⟨s.erase,ps,mid,last,proj,head,e.symm,endAt,align,tail,?_⟩
  intro x y ws cell v b mem
  obtain ⟨mv,mb,found,ov,ob,bound⟩ := LampingWirePreimages.trace_wire (s := initial s.erase) tail
    (by rw [FiniteSourceHistory.initial_erase,e]) endAt (LampingNamedBindings.row_bound ct view cell mem)
  rw [FiniteSourceHistory.initial_erase] at bound
  exact ⟨mv,mb,found,ov,ob,(LampingBindingCursor.binding_iff (e.symm ▸ matchAt)).mp bound,
    LampingNamedBindings.bound_named head e.symm bound⟩

namespace Repeated
open RepeatedSource (source binderPath variablePath inputI innerAfter beforeInner)
open LampingNamedBindingExamples.Repeated (cuts)

private def coordinates (s : Development.Marked) (ps : List Source.Addr) (i j : Bool) :=
  (wire s ps (variablePath i j) (binderPath i j)).map fun (v,b) => (v.1,b.1)

/-- Both orders recover the original I binding, but at the checkpoint
    before the two inner betas the owner still distinguishes the two calls. -/
theorem two_checkpoints (order i j : Bool) :
    coordinates (initial source) ((cuts order).map address) i j = some (inputI ++ [.body],inputI) ∧
    coordinates beforeInner [innerAfter order,innerAfter (!order)] i j =
      some (innerAfter i ++ [.arg,.body],innerAfter i ++ [.arg]) := by
  cases order <;> cases i <;> cases j <;> decide +kernel

/-- Both dynamic choices are required, for every history exposing the
    developed repeated call, including histories with other labels. -/
theorem ownership (history : History ps seed dst) (start : seed.erase = encode source)
    (endAt : dst.erase = encode RepeatedSource.afterInner.erase) (i j k l : Bool) :
    fromSource history (variablePath i j) (binderPath k l) ↔ i = k ∧ j = l :=
  (fromSource_iff history (start ▸ (LampingProjection.index_scoped _ 0).mpr RepeatedCoverageFrontier.closed) endAt).trans
    (RepeatedSource.lexical_iff i j k l)

end Repeated

theorem open_ownership (history : History ps seed dst) (start : seed.erase = encode Source.openSource)
    (endAt : dst.erase = encode Source.developed) (i j k : Bool) :
    fromSource history (Source.openOccurrence i j) (Source.copyY k) ↔ i = k := by
  rw [fromSource_iff history (start ▸ (LampingProjection.index_scoped _ 0).mpr OpenPlacementResult.closed) endAt]
  cases i <;> cases j <;> cases k <;> decide +kernel

namespace Nested

-- (λf. f (f I)) (λx. λy. x y)
def source : Term := .app (.lam (.app (.var 0) (.app (.var 0) Source.idTerm)))
  (.lam (.lam (.app (.var 1) (.var 0))))

def order (innerFirst : Bool) : List Lambda.Path :=
  if innerFirst then [[],[.arg],[]] else [[],[],[.body,.fn]]

def last (innerFirst : Bool) := ((initLabels (encode source)).replay (order innerFirst)).get
  (by cases innerFirst <;> decide +kernel)

def hist (i : Bool) : History (order i) (initLabels (encode source)) (last i) :=
  replay_history (Option.some_get _).symm

private def leaf : Lambda.Path := [.body,.fn,.body,.arg]
private def inner : Lambda.Path := [.body,.fn]
private def original : Lambda.Path := [.arg,.body]
private def use : Lambda.Path := [.arg,.body,.body,.arg]

/-- Immediately after duplicating f, the rival lambda is in the function;
    the chosen variable and its owner are both in the argument. -/
theorem split_after_first (i : Bool) :
    let checkpoint := (FiniteSourceHistory.step (initial source) []).get (by decide +kernel)
    let result := FiniteSourceHistory.run (initial checkpoint.erase) (((order i).drop 1).map address)
    (result.bind (fun t => LampingResidualOrigins.originAt t (address leaf))) =
      some [.arg,.fn,.body,.body,.arg] ∧
    (result.bind (fun t => LampingResidualOrigins.originAt t (address inner))) =
      some [.arg,.fn,.body] ∧
    (result.bind (fun t => LampingResidualOrigins.originAt t [])) = some [.fn,.body] := by
  cases i <;> decide +kernel

/-- The two final lambdas genuinely enclose this very variable and have
    the same original binder. Its own preimage was bound by that binder.
    Checking containment only at the end would accept both proposals. -/
theorem same_ancestor (i : Bool) :
    BetaNodeHistoryPreimage (hist i) leaf use ∧
    BetaNodeHistoryPreimage (hist i) inner original ∧ BetaNodeHistoryPreimage (hist i) [] original ∧
    LampingWirePreimages.Binds (initLabels (encode source)) use original ∧ inner <+: leaf ∧ [] <+: leaf := by
  let image := (FiniteSourceHistory.run (initial source) ((order i).map address)).get (by cases i <;> decide +kernel)
  have ran : FiniteSourceHistory.run (initial source) ((order i).map address) = some image := (Option.some_get _).symm
  have traceAt (p q : Lambda.Path) (existsNode : ((last i).subterm p).isSome)
      (read : LampingResidualOrigins.originAt image (address p) = some (address q)) :
      BetaNodeHistoryPreimage (hist i) p q :=
    (LampingWirePreimages.coordinate_iff (hist i) (erase_initLabels _) ran (Option.some_get existsNode).symm).mpr read
  refine ⟨traceAt _ _ ?_ ?_,traceAt _ _ ?_ ?_,traceAt _ _ ?_ ?_,?_,by decide,by simp⟩
  all_goals first | (cases i <;> decide +kernel) | skip
  change LampingWirePreimages.Binds _ (([.arg,.body,.body,.arg] : Source.Addr).map direction)
    (([.arg,.body] : Source.Addr).map direction)
  exact (LampingWirePreimages.binds_iff (erase_initLabels _)).mpr (by decide +kernel)

/-- Both source orders distinguish the actual inner owner from its
    enclosing rival despite the identical original coordinates. -/
theorem distinguished (i : Bool) :
    fromSource (hist i) [.body,.fn,.body,.arg] [.body,.fn] ∧
    ¬ fromSource (hist i) [.body,.fn,.body,.arg] [] := by
  let result : Term := .lam (.app (.lam (.app Source.idTerm (.var 0))) (.var 0))
  have endAt : (last i).erase = encode result := by cases i <;> decide +kernel
  have closed : Lambda.Closed (initLabels (encode source)).erase := by
    rw [erase_initLabels]
    exact (LampingProjection.index_scoped source 0).mpr (by simp [source, Source.idTerm, Term.Scoped])
  rw [fromSource_iff (hist i) closed endAt,fromSource_iff (hist i) closed endAt]
  decide +kernel

end Nested
end S8S10.PortOrigin.LampingPortAncestry
