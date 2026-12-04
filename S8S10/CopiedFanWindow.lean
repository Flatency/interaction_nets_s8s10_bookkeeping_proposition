import S8S10.CopiedFanSpecification

namespace S8S10.PortOrigin.CopiedFanWindow

open Source (Addr)
open Development (Marked)
open CopiedFanReports (site restrict groups)
open CommResidualPorts (candidates)
open CommForkReport (table)
open FiniteSourceHistory (run initial)
open SourceReportSchedules (Reports reader)
open VariablePortReference (owner)

/-- Only the parent's selected column is tested. The two rows are obtained
    from its native producers; each proposed mark must resolve to its actual
    binder in this source snapshot. No child cell or decision is queried. -/
def covers (g : Net Tag) (par : ProducerBindingTransport.Key) (side : Bool) (s : Marked) : Bool :=
  [false,true].all fun i => (candidates g par.1 par.2 i side).any fun row =>
    row.all fun pair => owner s pair.1 == some pair.2

theorem covers_iff : covers g par side s = true ↔
    ∀ i, ∃ row, candidates g par.1 par.2 i side = some row ∧ ∀ w ∈ row, owner s w.1 = some w.2 := by
  simp only [covers,List.all_eq_true,Option.any_eq_true,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h i; exact h i (by cases i <;> simp)
  · intro h i _; exact h i

/-- The selected parent column is validated at a prefix of a legal finite history.
    A later suffix, including erasure, need not keep those marks alive. -/
def Window (t : Term) (g : Net Tag) (par : ProducerBindingTransport.Key) (side : Bool)
    (xs : List Addr) (s : Marked) : Prop :=
  ∃ pre tail fin, xs = pre ++ tail ∧ run (initial t) pre = some s ∧ run s tail = some fin ∧ covers g par side s = true

def reports : Reports := fun t g k xs w => ∃ par side s,
  site g k = some (par,side) ∧ Window t g par side xs s ∧ w = table g k s

theorem row (found : covers g par side s = true) (i : Bool) :
    table g par s i side = candidates g par.1 par.2 i side := by
  obtain ⟨xs,atRow,all⟩ := covers_iff.mp found i
  simp only [table,CommResidualPorts.read,atRow,Option.map_some]
  exact congrArg some (List.filter_eq_self.mpr (fun w h => beq_iff_eq.mpr (all w h)))

theorem determined (A : Placement) (ct : t.Closed) (hit : site (compileRoot A t) k = some (par,side))
    (win : Window t (compileRoot A t) par side xs s) :
    table (compileRoot A t) k s = candidates (compileRoot A t) k.1 k.2 := by
  obtain ⟨_,_,_,_,_,_,covered⟩ := win
  obtain ⟨arms,found,eq⟩ := CopiedFanReports.source A ct hit
  obtain ⟨arms',other,_,cand⟩ := CopiedFanReports.candidates_eq A ct hit
  cases Option.some.inj (found.symm.trans other)
  rw [eq s,cand]
  funext i j
  simp only [restrict,row covered]

theorem reports_iff (A : Placement) (ct : t.Closed) (hit : site (compileRoot A t) k = some (par,side)) :
    reports t (compileRoot A t) k xs w ↔
      (∃ s, Window t (compileRoot A t) par side xs s) ∧ w = candidates (compileRoot A t) k.1 k.2 := by
  constructor
  · rintro ⟨p,b,s,atSite,win,rfl⟩
    cases Option.some.inj (atSite.symm.trans hit)
    exact ⟨⟨s,win⟩,determined A ct hit win⟩
  · rintro ⟨⟨s,win⟩,rfl⟩
    exact ⟨par,side,s,hit,win,(determined A ct hit win).symm⟩

/-- All covered finite source histories agree across all physical prefixes
    that expose the same producers. No choices or schedules are compared. -/
theorem schedules (ct : t.Closed)
    (pre : Schedule.Steps (RefStep o) m (refInit A t) r)
    (alt : Schedule.Steps (RefStep o') n (refInit A t) z)
    (same : ProducerBindingTransport.Same r p q z a b)
    (one : reader reports t r p q xs v) (two : reader reports t z a b ys w) : v = w := by
  obtain ⟨k,h₁,h₂⟩ := same
  obtain ⟨l,hl,left⟩ := one
  obtain ⟨j,hj,right⟩ := two
  cases Option.some.inj (hl.symm.trans h₁)
  cases Option.some.inj (hj.symm.trans h₂)
  rw [RefState.initialNet_of_steps pre] at left
  rw [RefState.initialNet_of_steps alt] at right
  have exists_ := left
  obtain ⟨par,side,_,hit,_⟩ := exists_
  exact ((reports_iff A ct hit).mp left).2.trans ((reports_iff A ct hit).mp right).2.symm

/-- Source coverage descends to both columns. No additional source step
    is required when the next copied fan only subdivides the current arm. -/
theorem next_covered (A : Placement) (ct : t.Closed) (hit : site (compileRoot A t) k = some (par,side))
    (parent : covers (compileRoot A t) par side s = true) (j : Bool) :
    covers (compileRoot A t) k j s = true := by
  obtain ⟨arms,_,_,eq⟩ := CopiedFanReports.candidates_eq A ct hit
  apply covers_iff.mpr
  intro i
  obtain ⟨row,raw,all⟩ := covers_iff.mp parent i
  have cand := congrFun (congrFun eq i) j
  simp only [restrict,raw,Option.map_some] at cand
  exact ⟨_,cand,fun x hx => all x (List.mem_filter.mp hx).1⟩

/-- Each link uses a producer key decoded independently at that meeting.
    Every negative edge may itself have been copied finitely often. -/
inductive Chain (g : Net Tag) (root : ProducerBindingTransport.Key) (side : Bool) :
    ProducerBindingTransport.Key → Prop where
  | first (hit : site g k = some (root,side)) : Chain g root side k
  | next (earlier : Chain g root side p) (hit : site g k = some (p,b)) : Chain g root side k

theorem chain_window (A : Placement) (ct : t.Closed) (path : Chain (compileRoot A t) root side k)
    (win : Window t (compileRoot A t) root side xs s) :
    let g := compileRoot A t
    reports t g k xs (candidates g k.1 k.2) ∧ ∀ j, Window t g k j xs s := by
  have more {p k j} (w : Window t (compileRoot A t) p j xs s)
      (hit : site (compileRoot A t) k = some (p,j)) :
      reports t (compileRoot A t) k xs (candidates (compileRoot A t) k.1 k.2) ∧ ∀ b, Window t (compileRoot A t) k b xs s := by
    refine ⟨(reports_iff A ct hit).mpr ⟨⟨s,w⟩,rfl⟩,fun b => ?_⟩
    obtain ⟨pre,tail,u,len,ran,fin,covered⟩ := w
    exact ⟨pre,tail,u,len,ran,fin,next_covered A ct hit covered b⟩
  induction path with
  | first hit => exact more win hit
  | next _ hit ih => exact more (ih.2 _) hit

open Lamping
open LampingProjection (encode AccessBinds)
open LampingCheckpointWires (seed)

/-- One matching graph at one covered checkpoint tests all reports at the
    same native key, even those supplied by other finite source histories. -/
theorem audit (A : Placement) (ct : t.Closed) (hit : site (compileRoot A t) k = some (par,side))
    (win : Window t (compileRoot A t) par side xs s) {z : AG.ActualNet (AG.Boundary (encode t))}
    (matching : AG.Matches z.net (.inl ()) (encode s.erase))
    (other : reports t (compileRoot A t) k ys w) :
    w = CommForkSpecification.graphTable (compileRoot A t) k s (AccessBinds z.net (.inl ())) ∧
      ∀ i j ws, w i j = some ws → ∀ x b, (x,b) ∈ ws → ∀ rival,
        seed s (AccessBinds z.net (.inl ())) x rival ↔ rival = b := by
  have eq := ((reports_iff A ct hit).mp other).2.trans (determined A ct hit win).symm
  obtain ⟨_,_,_,_,ran,_⟩ := win
  refine ⟨eq.trans (CommForkSpecification.table_eq matching ran).symm,?_⟩
  intro i j ws atRow x b member rival
  rw [eq] at atRow
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp atRow
  have bound : owner s x = some b := beq_iff_eq.mp (List.mem_filter.mp member).2
  have coherent : seed s (AccessBinds z.net (.inl ())) x rival ↔ owner s x = some rival := by
    simp only [seed,LampingProjection.accessBinds_iff _ _ matching,VariablePortReference.owner_iff ran]
  rw [coherent,bound,Option.some.injEq,eq_comm]

/-- Instantiate the public equivalence with the executable coverage test
    and the finite source windows above. Other contacts and all costs are
    treated identically on the two sides. -/
theorem specification_iff (other : Reports) (o : Oracle) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    let D := reader (DescendantWindowSpec.add (CopiedFanSpecification.onInput reports) other)
    let R := reader (DescendantWindowSpec.add (CopiedFanSpecification.onInput
      (CopiedFanReports.inherited (CopiedFanReports.atWindow Window))) other)
    (ReachableSourceReference.Represents D ReachableSourceReference.closedInputs o ∧ MeetsSpec (SourceTableReference.paired D) o B I phys F obs) ↔
    (ReachableSourceReference.Represents R ReachableSourceReference.closedInputs o ∧ MeetsSpec (SourceTableReference.paired R) o B I phys F obs) :=
  CopiedFanSpecification.specification_iff Window other o B I phys F obs

end S8S10.PortOrigin.CopiedFanWindow
