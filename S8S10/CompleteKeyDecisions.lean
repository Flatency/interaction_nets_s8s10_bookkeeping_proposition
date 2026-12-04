import S8S10.CompleteKeyReference

namespace S8S10.PortOrigin.CompleteKeyDecisions

open CompleteKeyReference (Reports reader)
open CompleteMeetingKeys (Key key vertex)
open SourceTableSemantics (Justifies Fires)
open ReachableSourceReference (Determined closedInputs)
open Schedule (Trace)

def Selects (D : Reports) (t : Term) (g : Net Tag) (k : Key) (d : Bool) : Prop :=
  ∃ xs w, D t g k xs w ∧ BindingChoice.select w = some d

theorem at_key (id : key t r p n = some k) :
    Justifies (reader D) t r p n d ↔ Selects D t r.initialNet k d := by
  simp only [Justifies,reader,Selects,id,Option.some.injEq,exists_eq_left']

/-- This comparison belongs to the reference specification. Checking an
    arbitrary proof-side reporting relation is not a local BK algorithm. -/
noncomputable def choose (D : Reports) (t : Term) (g : Net Tag) :
    Option (TotalProducerHistory.Tree CompiledSiteNames.Name) → Option (TotalProducerHistory.Tree CompiledSiteNames.Name) → Bool := by
  classical
  exact fun a b => match a,b with
    | some p,some n => decide (Selects D t g (p,n) true)
    | _,_ => false

noncomputable def fixed (D : Reports) (A : Placement) (t : Term) : Oracle := fun r p n =>
  let g := compileRoot A t
  let seed := CompiledSiteNames.seed (SourcePlacementRecovery.fromGraph g) t
  choose D t g (TotalProducerHistory.extract seed g r.past p .dupPos)
    (TotalProducerHistory.extract seed g r.past n .dupNeg)

/-- Only reachable-site determinacy is used to obtain a policy on the two
    immutable producer trees. Missing reports at unreachable keys need no
    convention beyond the irrelevant default in choose. -/
theorem at_site (determined : Determined (reader D) closedInputs)
    (s : SourceDecisionView.Site (reader D) closedInputs) (d : Bool) :
    s.allows d ↔ fixed D s.placement s.term s.state s.positive s.negative = d := by
  classical
  obtain ⟨nm,named⟩ := CompleteKeyReference.names s
  have on (b : Bool) : s.allows b ↔ Selects D s.term s.state.initialNet nm b := at_key named
  obtain ⟨ans,law⟩ := determined s
  obtain ⟨_,actual⟩ := FiniteNativeReplay.fixed s.path
  have seed := RefState.initialNet_of_steps actual.steps
  rw [law]
  suffices fixed D s.placement s.term s.state s.positive s.negative = ans by rw [this]
  unfold fixed
  rw [← seed]
  change choose _ _ _ (vertex _ _ _ _) (vertex _ _ _ _) = ans
  obtain ⟨p,n⟩ := CompleteMeetingKeys.key_iff.mp named
  simp only [p,n,choose]
  have decide_ : Selects D s.term s.state.initialNet nm true ↔ ans = true := (on true).symm.trans (law true)
  cases ans <;> simp_all

theorem agrees (ct : t.Closed) (determined : Determined (reader D) closedInputs) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (RefFire (fixed D A t)) (Fires (reader D) t) := by
  intro k r pre f u
  obtain ⟨fs,path,_⟩ := pre.labels
  have admit {p n} (live : HistoryOracle.LiveFan r p n) (bit : Bool) :
      Justifies (reader D) t r p n bit ↔ fixed D A t r p n = bit :=
    at_site determined ⟨A,t,ct,fs,r,p,n,path,live⟩ bit
  constructor
  · intro fire
    exact SourceTableSemantics.of_justified fire (fun b pick =>
      (admit (SourcePrefixReplay.fan_active fire pick) b).mpr (SourceTableReference.recorded fire pick))
  · rintro ⟨⟨_,native⟩,allowed⟩
    exact SourcePrefixReplay.switch_step native (fun b select =>
      (admit (SourcePrefixReplay.fan_active native select) b).mp (allowed b select))

end S8S10.PortOrigin.CompleteKeyDecisions
