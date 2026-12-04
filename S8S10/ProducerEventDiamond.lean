import S8S10.PhysicalCosts

namespace S8S10.ProducerEventDiamond

open Schedule (Trace Terminal)
open ResidualAllocation (PairPatch)

/-- Keep the two principal-node labels before the contraction, including all
    records stored in those labels, together with its ordinary charge. -/
structure Event (R M : Type) where
  pos : Cell R M
  neg : Cell R M
  charge : Charge

inductive Edge (B : Machine R M) : Graph (Cell R M) → Event R M → Graph (Cell R M) → Prop where
  | fire {g i j a b patch} (active : ActiveAt (cellSignature R M) g i j a b)
      (chosen : B.rule a b = some patch) :
      Edge B (graphOf g) ⟨a,b,⟨patch.commit,managerCount patch.rhs⟩⟩
        (graphOf (contract (cellSignature R M) g i j a b patch.rhs))

theorem Edge.forget (edge : Edge B g e h) : Fire B g e.charge h := by
  cases edge with | fire active chosen => exact .fire active chosen

theorem detail (edge : Fire B g c h) : ∃ e, Edge B g e h ∧ e.charge = c := by
  cases edge with | fire active chosen => exact ⟨_,.fire active chosen,rfl⟩

/-- Restrict the local table to one ordered pair of labels. Lifting the
    restricted firing to a representative then preserves both records. -/
private noncomputable def restrict (B : Machine R M) (x y : Cell R M) : Machine R M := by
  classical
  exact {
    rule := fun a b => if a = x ∧ b = y then B.rule a b else none
    typed := by
      intro a b p h
      split at h
      · exact B.typed _ _ _ h
      · contradiction }

theorem lift {B : Machine R M} {g : Net (Cell R M)}
    (decl : RepresentativeFire.PortsDeclared g) (edge : Edge B (graphOf g) e target) :
    ∃ i j patch, ActiveAt (cellSignature R M) g i j e.pos e.neg ∧
      B.rule e.pos e.neg = some patch ∧ e.charge = ⟨patch.commit,managerCount patch.rhs⟩ ∧
      graphOf (contract (cellSignature R M) g i j e.pos e.neg patch.rhs) = target := by
  have filtered {s t v} (h : Edge B s v t) : Fire (restrict B v.pos v.neg) s v.charge t := by
    cases h with
    | fire active chosen => exact .fire active (by simpa [restrict] using chosen)
  obtain ⟨_,witness,same⟩ := RepresentativeLift.lift_step decl (filtered edge)
  generalize hc : e.charge = c at witness
  cases witness with
  | @fire i j a b patch active chosen =>
    classical
    by_cases ok : a = e.pos ∧ b = e.neg
    · obtain ⟨rfl,rfl⟩ := ok
      exact ⟨i,j,patch,active,by simpa [restrict] using chosen,rfl,same⟩
    · simp [restrict,ok] at chosen

/-- Quotient-level square on any well-formed input representative. Both
    residual edges carry their original ordered labels as well as their charge. -/
theorem square {B : Machine R M} {g : Net (Cell R M)} (wf : g.WellFormed (cellSignature R M) boundary)
    (left : Edge B (graphOf g) e x) (right : Edge B (graphOf g) f y) :
    (x = y ∧ e = f) ∨ ∃ z, Edge B x f z ∧ Edge B y e z := by
  cases e with | mk a b ca =>
  cases f with | mk c d cb =>
  obtain ⟨i,j,p,ab,chosen,rfl,rfl⟩ := lift (.of_wellFormed wf) left
  obtain ⟨k,l,q,cd,other,rfl,rfl⟩ := lift (.of_wellFormed wf) right
  rcases ab.eq_or_disjoint wf cd with ⟨rfl,rfl,rfl,rfl⟩ | apart
  · obtain rfl := Option.some.inj (chosen.symm.trans other)
    exact .inl ⟨rfl,rfl⟩
  · let sig := cellSignature R M
    let P : PairPatch (Cell R M) := ⟨i,j,a,b,p.rhs⟩
    let Q : PairPatch (Cell R M) := ⟨k,l,c,d,q.rhs⟩
    have eq := ContractSquare.commutes sig boundary g P Q wf ab cd apart
      (B.typed _ _ _ chosen) (B.typed _ _ _ other)
    have back : DisjointPair k l i j := ⟨apart.1.symm,apart.2.2.1.symm,apart.2.1.symm,apart.2.2.2.symm⟩
    exact .inr ⟨_,.fire (cd.after_disjoint apart) other,eq.symm ▸ Edge.fire (ab.after_disjoint back) chosen⟩

def Formed (boundary : List Polarity) (s : Graph (Cell R M)) : Prop :=
  ∃ g, graphOf g = s ∧ g.WellFormed (cellSignature R M) boundary

private theorem Edge.preserves {B : Machine R M} (edge : Edge B s e t) (formed : Formed boundary s) :
    Formed boundary t := by
  obtain ⟨g,rfl,wf⟩ := formed
  obtain ⟨_,_,_,active,chosen,_,eq⟩ := lift (.of_wellFormed wf) edge
  exact ⟨_,eq,contract_wellFormed wf active (B.typed _ _ _ chosen)⟩

abbrev FormedEdge (B : Machine R M) (boundary : List Polarity)
    (s : {g // Formed boundary g}) (e : Event R M) (t : {g // Formed boundary g}) :=
  Edge B s.val e t.val

theorem formedDiamond (B : Machine R M) (boundary : List Polarity) :
    Schedule.LabelDiamond (FormedEdge B boundary) := by
  intro s x y e f left right
  obtain ⟨g,rep,wf⟩ := s.property
  change Edge _ s.val e x.val at left
  change Edge _ s.val f y.val at right
  rcases square wf (rep.symm ▸ left) (rep.symm ▸ right) with ⟨same,labels⟩ | ⟨v,afterX,afterY⟩
  · exact .inl ⟨Subtype.ext same,labels⟩
  · exact .inr ⟨⟨v,afterX.preserves x.property⟩,afterX,afterY⟩

theorem formedTrace {B : Machine R M} (tr : Trace (Edge B) es s t) (hs : Formed boundary s) :
    ∃ ht : Formed boundary t, Trace (FormedEdge B boundary) es ⟨s,hs⟩ ⟨t,ht⟩ := by
  induction tr with
  | nil => exact ⟨hs,.nil⟩
  | cons edge _ ih =>
    obtain ⟨ht,tail⟩ := ih (edge.preserves hs)
    exact ⟨ht,.cons edge tail⟩

theorem forgetFormed {B : Machine R M} (tr : Trace (FormedEdge B boundary) es s t) :
    Trace (Edge B) es s.val t.val := by
  induction tr with
  | nil => exact .nil
  | cons edge _ ih => exact .cons edge ih

/-- Every detailed prefix extends to the known terminal graph. Its exact
    residual event list completes the original multiset, with multiplicity. -/
theorem machine_prefix {B : Machine R M} (initial : Formed boundary s)
    (full : Trace (Edge B) xs s t) (stop : Terminal (PhysStep B) t) (pre : Trace (Edge B) ys s u) :
    ∃ rest, Trace (Edge B) rest u t ∧ xs.Perm (ys ++ rest) := by
  obtain ⟨_,whole⟩ := formedTrace full initial
  obtain ⟨_,part⟩ := formedTrace pre initial
  obtain ⟨rest,tail,perm⟩ := Schedule.LabelDiamond.completePrefix (formedDiamond B boundary) whole
    (fun _ ⟨_,edge⟩ => stop _ ⟨_,edge.forget⟩) part
  exact ⟨rest,forgetFormed tail,perm⟩

/-- An arbitrary machine can start at any well-formed graph with any
    boundary. Neither a compiler nor an implementation is needed. -/
theorem machine_completed {B : Machine R M} (initial : Formed boundary s)
    (left : Trace (Edge B) xs s x) (right : Trace (Edge B) ys s y)
    (hx : Terminal (PhysStep B) x) (hy : Terminal (PhysStep B) y) : x = y ∧ xs.Perm ys := by
  obtain ⟨_,a⟩ := formedTrace left initial
  obtain ⟨_,b⟩ := formedTrace right initial
  obtain ⟨same,perm⟩ := Schedule.LabelDiamond.agrees (formedDiamond B boundary) a b
    (fun _ ⟨_,edge⟩ => hx _ ⟨_,edge.forget⟩) (fun _ ⟨_,edge⟩ => hy _ ⟨_,edge.forget⟩)
  exact ⟨congrArg Subtype.val same,perm⟩

abbrev LiveEdge (B : Implementation R M) (s : Live B) (e : Event R M) (t : Live B) :=
  Edge B.toMachine s.val e t.val

theorem labelDiamond (B : Implementation R M) : Schedule.LabelDiamond (LiveEdge B) := by
  intro s x y e f left right
  obtain ⟨g,rep,wf⟩ := s.has_wellFormed
  change Edge _ s.val e x.val at left
  change Edge _ s.val f y.val at right
  rcases square wf (rep.symm ▸ left) (rep.symm ▸ right) with ⟨same,labels⟩ | ⟨v,afterLeft,afterRight⟩
  · exact .inl ⟨Subtype.ext same,labels⟩
  · obtain ⟨z,target,_⟩ := live_admits (s := x) afterLeft.forget
    exact .inr ⟨z,show Edge _ x.val f z.val by rw [target]; exact afterLeft,
      show Edge _ y.val e z.val by rw [target]; exact afterRight⟩

theorem detail_trace {B : Implementation R M} {s t : Live B}
    (tr : Trace (LiveFire B) cs s t) :
    ∃ es, Trace (LiveEdge B) es s t ∧ es.map Event.charge = cs := by
  induction tr with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons edge _ ih =>
    obtain ⟨e,step,rfl⟩ := detail edge
    obtain ⟨es,tail,rfl⟩ := ih
    exact ⟨e :: es,.cons step tail,rfl⟩

/-- Any completed traces have the same detailed events with multiplicity,
    even when identical charges were produced by different active labels. -/
theorem completed {B : Implementation R M} {s x y : Live B} (left : Trace (LiveEdge B) xs s x)
    (right : Trace (LiveEdge B) ys s y) (hx : Terminal (RunStep B) x) (hy : Terminal (RunStep B) y) :
    x = y ∧ xs.Perm ys :=
  Schedule.LabelDiamond.agrees (labelDiamond B) left right
    (fun _ ⟨_,edge⟩ => hx _ ⟨_,edge.forget⟩) (fun _ ⟨_,edge⟩ => hy _ ⟨_,edge.forget⟩)

end S8S10.ProducerEventDiamond
