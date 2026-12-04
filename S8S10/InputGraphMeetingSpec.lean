import S8S10.GroupedInputGraphRead
import S8S10.CopiedFanInputRead

namespace S8S10.PortOrigin.InputGraphMeetingSpec

open Source (Addr)
open ProducerBindingTransport (Key)
open GroupedLambdaSockets (fromKey At)
open CopiedFanReports (site)
open VariableHistorySeed (roots entries)
open FanJointWitness (Cells)
open SourceReportSchedules (reader Reports)
open ReachableSourceReference (Represents closedInputs)
open DescendantWindowSpec (add)

def chart (base : Addr → Option Addr) (need : List Addr) :=
  (roots need).filterMap (fun p => (base p).map (p,·))

def residual (base : Addr → Option Addr) (t : Term) (g : Net Tag) (k : Key) (xs : List Addr) :
    Option (List Cells) := do
  let (parent,side) ← site g k
  let q := CopiedFanInputRead.query g k parent side
  FiniteBindingQuery.scanWith t q (chart base (FiniteBindingQuery.needs q)) xs

theorem residual_eq (ct : t.Closed) : residual (InputGraphBindingLookup.input t ct) t g k xs =
    CopiedFanInputRead.check t g k xs := by
  have base := funext (InputGraphBindingLookup.input_eq ct)
  simp only [residual,base,CopiedFanInputRead.check,FiniteBindingQuery.scan,chart,entries]

/-- A negative compiler splitter (including its residuals) and a negative
    lambda body front cannot be the same decoded native producer. -/
theorem disjoint (ct : t.Closed) (hit : site (compileRoot A t) k = some (p,b)) :
    fromKey (compileRoot A t) k = none := by
  obtain ⟨arms,group,_,_⟩ := CopiedFanReports.candidates_eq A ct hit
  unfold CopiedFanReports.groups at group
  cases e : FrozenSocketOrigins.locate (compileRoot A t) k.2 with
  | none => simp [e] at group
  | some orig =>
    cases orig with
    | front obj aux req => simp [e] at group
    | object obj =>
      have no : GroupedLambdaSockets.front (compileRoot A t) k.2 1 = none := by
        simp [GroupedLambdaSockets.front,e]
      unfold fromKey
      cases GroupedLambdaSockets.front (compileRoot A t) k.1 0 <;> simp [no]

def merge : Option (List α) → Option (List α) → Option (List α)
  | none, y => y
  | some l, y => some (l ++ y.getD [])

private theorem mem_merge {a b : Option (List α)} {w : α} :
    (∃ ws, merge a b = some ws ∧ w ∈ ws) ↔
    (∃ ws, a = some ws ∧ w ∈ ws) ∨ (∃ ws, b = some ws ∧ w ∈ ws) := by
  cases a <;> cases b <;> simp [merge]

/-- One graph-derived owner lookup for both port readings. No table and no
    choice is issued by default when neither decoder can locate the site. -/
def tables (t : Term) (ct : t.Closed) (g : Net Tag) (k : Key) (xs : List Addr) : Option (List Cells) :=
  let base := InputGraphBindingLookup.input t ct
  merge (GroupedInputGraphRead.tables base t g k xs) (residual base t g k xs)

def computed : Reports := fun t g k xs w => ∃ (ct : t.Closed) (ls : List Cells),
  tables t ct g k xs = some ls ∧ w ∈ ls

def source : Reports := add (GroupedLambdaSockets.reports At) CopiedFanWindow.reports

theorem reports_iff (ct : t.Closed) : computed t g k xs w ↔ source t g k xs w := by
  have group : (∃ rows, GroupedInputGraphRead.tables (InputGraphBindingLookup.input t ct) t g k xs = some rows ∧ w ∈ rows) ↔
      GroupedLambdaSockets.reports At t g k xs w := by
    refine Iff.trans ?_ (GroupedInputGraphRead.computed_iff ct)
    exact ⟨fun r => ⟨ct,r⟩,fun ⟨_,r⟩ => r⟩
  have child : (∃ rows, residual (InputGraphBindingLookup.input t ct) t g k xs = some rows ∧ w ∈ rows) ↔
      CopiedFanWindow.reports t g k xs w := by
    rw [residual_eq ct]
    exact CopiedFanInputRead.computed_iff ct
  have both := (mem_merge (a := GroupedInputGraphRead.tables (InputGraphBindingLookup.input t ct) t g k xs)
    (b := residual (InputGraphBindingLookup.input t ct) t g k xs) (w := w)).trans (or_congr group child)
  exact ⟨fun ⟨_,r⟩ => both.mp r,fun r => ⟨ct,both.mpr r⟩⟩

theorem on_fronts (ct : t.Closed) (hit : fromKey (compileRoot A t) k = some caps) :
    computed t (compileRoot A t) k xs w ↔ GroupedLambdaSockets.reports At t (compileRoot A t) k xs w := by
  rw [reports_iff ct]
  refine ⟨?_,Or.inl⟩
  rintro (h | ⟨_,_,_,e,_⟩)
  · exact h
  · rw [disjoint ct e] at hit; contradiction

theorem on_residual (ct : t.Closed) (hit : site (compileRoot A t) k = some (p,b)) :
    computed t (compileRoot A t) k xs w ↔ CopiedFanWindow.reports t (compileRoot A t) k xs w := by
  rw [reports_iff ct]
  refine ⟨?_,Or.inr⟩
  rintro (⟨_,_,_,e,_⟩ | h)
  · rw [disjoint ct hit] at e; contradiction
  · exact h

theorem specification_iff (other : Reports) (o : Oracle) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) (obs : ReferenceObservation) :
    let R := reader (add computed other)
    let S := reader (add source other)
    (Represents R closedInputs o ∧ MeetsSpec (SourceTableReference.paired R) o B I phys F obs) ↔
      (Represents S closedInputs o ∧ MeetsSpec (SourceTableReference.paired S) o B I phys F obs) := by
  have eq {t : Term} (ct : t.Closed) : reader (add computed other) t = reader (add source other) t := by
    funext r p n xs w
    simp only [reader,add,reports_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => eq ct),
    LampingCheckpointWires.transfer_closed (fun ct => (eq ct).symm)⟩

end S8S10.PortOrigin.InputGraphMeetingSpec
