import S8S10.DynamicBinderAncestry
import S8S10.NestedSpreadReplay

namespace S8S10.PortOrigin.DynamicBinderMeeting

open DynamicBinderContact (Description)
open DynamicBinderAncestry (Derives parse)
open SocketCausality (atNode)
open FrontCopyFanHistory (compareRequests)
open FiniteSourceHistory (initial run reach_of_run)
open Schedule (Steps)

private instance (r : RefState) (p n : Nat) : Decidable (HistoryOracle.LiveFan r p n) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

def locate (r : RefState) (p n : Nat) : Option Description := do
  guard (decide (HistoryOracle.LiveFan r p n))
  let x ← atNode r p .dupPos
  let y ← atNode r n .dupNeg
  let ⟨.front m rows,_⟩ ← parse r.initialNet x | none
  let ⟨.fork cols,_⟩ ← parse r.initialNet y | none
  return ⟨m,rows,cols⟩

structure Tracks (r : RefState) (p n : Nat) (d : Description) : Prop where
  live : HistoryOracle.LiveFan r p n
  positive : ∃ x, atNode r p .dupPos = some x ∧ Derives r.initialNet x (.front d.target d.rows)
  negative : ∃ y, atNode r n .dupNeg = some y ∧ Derives r.initialNet y (.fork d.cols)

theorem locate_iff : locate r p n = some d ↔ Tracks r p n d := by
  constructor
  · intro hit
    obtain ⟨_,live,rest⟩ := Option.bind_eq_some_iff.mp hit
    have active : HistoryOracle.LiveFan r p n := by
      by_cases h : HistoryOracle.LiveFan r p n
      · exact h
      · simp [guard,h] at live
    obtain ⟨x,a,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨y,b,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨xl,dx⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases xl with
    | front m rows =>
      obtain ⟨⟨yl,dy⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      cases yl <;> cases rest
      exact ⟨active,⟨x,a,dx⟩,⟨y,b,dy⟩⟩
    | _ => contradiction
  · rintro ⟨live,⟨x,hx,dx⟩,⟨y,hy,dy⟩⟩
    simp [locate,live,hx,hy,DynamicBinderAncestry.parse_complete dx,DynamicBinderAncestry.parse_complete dy,guard]

def Evidence (t : Term) (r : RefState) (p n : Nat) (moves : List Source.Addr) : Prop :=
  ∃ d s, Tracks r p n d ∧ run (initial t) moves = some s ∧ d.Exposed s

/-- The proof-side query only needs a source script. It recovers both
    beta-window locations and all four variable/binder wires itself. -/
def query (r : RefState) (p n : Nat) (moves : List Source.Addr) := do
  let d ← locate r p n
  let t ← r.source?
  let s ← run (initial t) moves
  BindingChoice.select (d.cell s)

theorem query_iff (src : r.source? = some t) :
    query r p n moves = some bit ↔ Evidence t r p n moves ∧ bit = false := by
  constructor
  · intro hit
    obtain ⟨d,loc,rest⟩ := Option.bind_eq_some_iff.mp hit
    simp only [src] at rest
    change (run (initial t) moves >>= _) = some bit at rest
    obtain ⟨s,legal,pick⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨vis,bit⟩ := (DynamicBinderContact.answer_iff (reach_of_run legal) d).mp pick
    exact ⟨⟨d,s,locate_iff.mp loc,legal,vis⟩,bit⟩
  · rintro ⟨⟨d,s,site,legal,vis⟩,rfl⟩
    simp [query,locate_iff.mpr site,src,legal,(DynamicBinderContact.answer_iff (reach_of_run legal) d).mpr ⟨vis,rfl⟩]

theorem Tracks.models (site : Tracks r p n d) (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    DynamicBinderAncestry.Models (FrontCopyReplay.records r p .dupPos) (.front d.target d.rows) ∧
    DynamicBinderAncestry.Models (FrontCopyReplay.records r n .dupNeg) (.fork d.cols) := by
  obtain ⟨x,hx,dx⟩ := site.positive
  obtain ⟨y,hy,dy⟩ := site.negative
  rw [SocketCausality.records hx,SocketCausality.records hy]
  exact ⟨DynamicBinderAncestry.physical_models ct pre dx (SocketCausality.feasible_of_extract hx),
    DynamicBinderAncestry.physical_models ct pre dy (SocketCausality.feasible_of_extract hy)⟩

/-- All four successful cells are different lexical wires. Even when the
    two lambdas have the same static origin, the occurrence recovers the
    argument arm and its binder recovers the substitution arm. -/
theorem distinguish (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (site : Tracks r p n d) (legal : run (initial t) moves = some s) (vis : d.Exposed s) :
    d.cell s i j = d.cell s i' j' ↔ i = i' ∧ j = j' := by
  obtain ⟨⟨_,_,_,_,_,rows⟩,⟨_,_,_,_,cols⟩⟩ := site.models ct pre
  have cell := DynamicBinderContact.cells (reach_of_run legal) vis
  rw [cell,cell]
  constructor
  · intro same
    have pair := Prod.mk.inj (List.cons.inj (Option.some.inj same)).1
    have row := congrArg Development.Mark.origin ((CopiedSourceBinder.inserted_injective ..).mp pair.2)
    have col := congrArg Development.Mark.origin pair.1
    change (d.cols.uses.get j).origin = (d.cols.uses.get j').origin at col
    exact ⟨by cases i <;> cases i' <;> simp_all [Branches.get],by cases j <;> cases j' <;> simp_all [Branches.get]⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The candidate's two records are reconstructed independently from their
    producers. Distinct dynamic owners follow from the disjoint positions of
    the function lambda and the argument lambda in the legal source window. -/
theorem physical (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (site : Tracks r p n d) (legal : run (initial t) moves = some s) (vis : d.Exposed s) :
    DynamicBinderRecords.physicalPorts (FrontCopyReplay.decode r) p n = some (d.target,d.rows,d.cols) ∧
      compareRequests r p n = false := by
  obtain ⟨⟨q,obj,a,rows,target,_⟩,⟨z,b,cols,_⟩⟩ := site.models ct pre
  constructor
  · unfold DynamicBinderRecords.physicalPorts
    rw [ForkChainPhysical.lookup_node ct pre site.live.2.1,ForkChainPhysical.lookup_node ct pre site.live.2.2.1,a,b]
    simp [target,DynamicBinderRecords.unpack_eq rows,DynamicBinderRecords.unpack_eq cols]
  · obtain ⟨c,_⟩ := vis
    have neq : q.owner ≠ z.owner := by
      intro same
      have marks := rows.marks.symm.trans ((congrArg GroupedRequestOrigins.History.marks same).trans cols.marks)
      exact DynamicBinderContact.distinct_binders (reach_of_run legal) c.window (List.cons.inj marks).1
    rw [FrontCopyFanHistory.compare_eq ct pre site.live,FrontCopyReplay.oracle,a,b]
    change (((q.owner == z.owner) && _) = false)
    simp [neq]

theorem cross (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (hit : query r p n moves = some bit) :
    NestedSpreadReplay.Crosses r p n bit (fun fallback u a b => (query u a b moves).getD (fallback u a b)) := by
  obtain ⟨⟨d,s,site,legal,vis⟩,rfl⟩ := (query_iff (RefState.source_of_steps ct pre)).mp hit
  exact NestedSpreadReplay.cross_of_answer ct pre site.live (physical ct pre site legal vis).2 (fun _ => by simp [hit])

/-- Histories and concrete handles may differ. Compare the two producer
    trees at both polarities, then read the four marked lexical wires. -/
theorem same_bindings (left : Tracks r p n d) (right : Tracks v a b e) (base : r.initialNet = v.initialNet)
    (pos : atNode r p .dupPos = atNode v a .dupPos) (neg : atNode r n .dupNeg = atNode v b .dupNeg)
    (l : run (initial t) moves = some s) (h : d.Exposed s)
    (l' : run (initial t) other = some s') (h' : e.Exposed s') :
    d.cell s = e.cell s' := by
  obtain ⟨x,hx,dx⟩ := left.positive
  obtain ⟨y,hy,dy⟩ := left.negative
  obtain ⟨x',hx',dx'⟩ := right.positive
  obtain ⟨y',hy',dy'⟩ := right.negative
  obtain rfl := Option.some.inj (hx.symm.trans (pos.trans hx'))
  obtain rfl := Option.some.inj (hy.symm.trans (neg.trans hy'))
  rw [base] at dx dy
  have f := DynamicBinderPorts.Label.front.inj (Option.some.inj
    ((DynamicBinderAncestry.decoded dx).symm.trans (DynamicBinderAncestry.decoded dx')))
  have z := DynamicBinderPorts.Label.fork.inj (Option.some.inj
    ((DynamicBinderAncestry.decoded dy).symm.trans (DynamicBinderAncestry.decoded dy')))
  funext i j
  rw [DynamicBinderContact.cells (reach_of_run l) h,DynamicBinderContact.cells (reach_of_run l') h',f.1,f.2,z]

end S8S10.PortOrigin.DynamicBinderMeeting
