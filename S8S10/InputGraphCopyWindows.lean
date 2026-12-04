import S8S10.SharedInputGraphSpec

namespace S8S10.PortOrigin.InputGraphCopyWindows

open CopyScopeHistory (Pins Window developed)
open Development (Mark Marked)
open Source (Addr)
open VariableHistorySearch (State Valid advance)
open FiniteSourceHistory (initial run step)
open InputGraphSocketBindings (dynamicAt)
open SourceReportSchedules (Reports Selects reader)
open DescendantWindowSpec (add)

/-- Probe the candidate lambda independently of the variable using the
    input graph and the history up to and including this beta. -/
def sample (w : Window p before cut) (u : Marked) (ownerAt : Addr → Option Addr)
    (probe : Mark × Mark × Mark) : Option (Mark × Mark) := do
  let (m,v,x) := probe
  let variableAt := w.varAt v x
  let candidate := w.ownerAt m
  guard (ownerAt variableAt = some candidate)
  LampingSourceTableReader.markedPair u (variableAt,candidate)

def read (w : Window p s cut) (base : Addr → Option Addr) (st : State) (i j : Bool) :=
  some ((p.probes i j).filterMap (sample w st.term (dynamicAt base st)))

theorem read_eq (ct : t.Closed) (valid : Valid t ps st) (w : Window p s cut) :
    read w (InputGraphBindingLookup.input t ct) st = w.observe st.term := by
  have eq : dynamicAt (InputGraphBindingLookup.input t ct) st = Source.binderAt st.term.erase :=
    funext (fun v => InputGraphSocketBindings.dynamicAt_eq (v := v) ct valid)
  funext i j
  unfold read
  rw [eq]
  rfl

abbrev Decoder := FamilyWitnessReference.Decoder

def source (locate : Decoder) : Reports := fun t g k xs w => ∃ p, locate t g k = some p ∧ developed p t xs w

/-- The state must be obtainable by following the actual finite prefix.
    Source syntax at the cut and the physical pins locate the observation;
    no equality of the two schedules or selected bits occurs here. -/
def computed (locate : Decoder) : Reports := fun t g k xs rows =>
  ∃ (ct : t.Closed) (p : Pins), locate t g k = some p ∧
  ∃ (pre : List Addr) (cut : Addr) (st : State) (u : Marked) (w : Window p st.term cut), VariableHistorySearch.walk (VariableHistorySearch.start t) pre = some st ∧
    step st.term cut = some u ∧ xs = pre ++ [cut] ∧
    rows = read w (InputGraphBindingLookup.input t ct) (advance st cut u)

private theorem walked (valid : Valid t ps s) (hit : VariableHistorySearch.walk s xs = some st) : Valid t (ps ++ xs) st := by
  induction xs generalizing s ps with
  | nil => cases Option.some.inj hit; simpa using valid
  | cons x xs ih =>
    obtain ⟨u,fire,rest⟩ := Option.bind_eq_some_iff.mp hit
    simpa only [List.append_assoc,List.singleton_append] using ih (VariableHistorySearch.at_next valid fire) rest

theorem reports_iff (ct : t.Closed) : computed locate t g k xs w ↔ source locate t g k xs w := by
  constructor
  · rintro ⟨_,p,pins,pre,cut,st,u,win,walk,fire,rfl,rfl⟩
    have valid : Valid t pre st := walked (ps := []) (VariableHistorySearch.at_start t) walk
    exact ⟨p,pins,pre,st.term,cut,u,win,valid.ran,fire,rfl,read_eq ct (VariableHistorySearch.at_next valid fire) win⟩
  · rintro ⟨p,pins,pre,s,cut,u,win,ran,fire,rfl,rfl⟩
    obtain ⟨st,walk,eq,valid⟩ := VariableHistorySearch.replay ran
    subst s
    exact ⟨ct,p,pins,pre,cut,st,u,win,walk,fire,rfl,(read_eq ct (VariableHistorySearch.at_next valid fire) win).symm⟩

theorem value (ct : t.Closed) (pins : locate t g k = some p) (obs : computed locate t g k xs w) : w = p.cells := by
  obtain ⟨q,h,dev⟩ := (reports_iff ct).mp obs
  cases Option.some.inj (h.symm.trans pins)
  exact CopyScopeHistory.value dev

/-- A copied lambda mark cannot head a redex in the initial marked term.
    Any acceptable script for these pins has a genuine earlier source step. -/
theorem copied_min (pins : locate t g k = some p) (copied : p.funBinder.copies ≠ [])
    (ct : t.Closed) (obs : computed locate t g k xs w) : 2 ≤ xs.length := by
  obtain ⟨q,found,pre,s,cut,u,win,ran,_,rfl,_⟩ := (reports_iff ct).mp obs
  cases Option.some.inj (found.symm.trans pins)
  cases pre with
  | cons => simp
  | nil =>
    obtain rfl := Option.some.inj ran
    have fm : RepeatedSource.markAt (initial t) (cut ++ [.fn]) = some p.funBinder :=
      (DynamicBinderPorts.under win.redex [.fn]).trans rfl
    have syntax_ : Source.subtermAt t cut = some (.app (.lam win.body.erase) win.arg.erase) := by
      simpa [FiniteSourceHistory.initial_erase,win.redex,Marked.erase] using CompiledIdentityWindows.erased_subtree (initial t) cut
    have leaf : Source.subtermAt t (cut ++ [.fn]) = some (.lam win.body.erase) := LampingProjection.descend syntax_ [.fn]
    exact (copied (congrArg Mark.copies (Option.some.inj (fm.symm.trans (SourceVariableHistory.at_source leaf))))).elim

def allReports := add SharedInputGraphSpec.computed (computed FrozenSocketOrigins.pins)
def allSource := add SharedInputGraphSpec.source (source FrozenSocketOrigins.pins)

theorem all_iff (ct : t.Closed) : allReports t g k xs w ↔ allSource t g k xs w :=
  or_congr (SharedInputGraphSpec.reports_iff ct) (reports_iff ct)

theorem acceptance_iff (other : Reports) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    let D := add allReports other
    let S := add allSource other
    (∃ o, ReachableSourceReference.Represents (reader D) ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader D)) o B I phys F obs) ↔
      ReportReferenceCriteria.Checks S obs ∧ PhysicalAddressReadback.Structural (SourceReportSchedules.completion S) B I ∧
      ReportBookkeepingProblem.Measured S B phys F := by
  dsimp only
  apply Iff.trans _ (ReportBookkeepingProblem.specification_iff _ obs B I phys F)
  apply exists_congr
  intro o
  have eq {t : Term} (ct : t.Closed) : reader (add allReports other) t = reader (add allSource other) t := by
    funext r p n xs w
    simp only [reader,add,all_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => eq ct),
    LampingCheckpointWires.transfer_closed (fun ct => (eq ct).symm)⟩

end S8S10.PortOrigin.InputGraphCopyWindows
