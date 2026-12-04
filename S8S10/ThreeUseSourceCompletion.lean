import S8S10.SourceHistoryTrace
import S8S10.GroupedThreeUseReference

namespace S8S10.PortOrigin.ThreeUseSourceCompletion

open Schedule (Steps Trace Terminal)
open ThreeUseLocalDomain (source closed)
abbrev initial := GroupedThreeUseReference.start
open ThreeUseResidualBindings (classifyEncounter readAtEncounter)
open FrontCopyFanHistory (compareRequests)

/-- The residual query is scoped to its verified compilation and reads the
    actual producer's four lexical cells. Other inputs retain their fallback. -/
def residual (r : RefState) (p n : Nat) : Option Bool := do
  guard (r.initialNet = initial.net)
  let _ ← classifyEncounter r.past p n
  BindingChoice.select (readAtEncounter r.past p n)

def withResidual (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (fallback : Oracle) : Oracle :=
  IdentityForkReplay.oracle provide (fun r p n => (residual r p n).getD (fallback r p n))

def Evidence (r : RefState) (p n : Nat) (bit : Bool) : Prop :=
  r.initialNet = initial.net ∧ ∃ child moves last, classifyEncounter r.past p n = some child ∧
    moves ≠ [] ∧ FiniteSourceHistory.run (FiniteSourceHistory.initial source) moves = some last ∧
    PreservesBinding (BindingChoice.binding
      (ThreeUseResidualBindings.readEncounterWindow (ThreeUseResidualBindings.savedFirst moves) r.past p n)) bit

theorem residual_iff : residual r p n = some bit ↔ Evidence r p n bit := by
  by_cases input : r.initialNet = initial.net
  · cases h : classifyEncounter r.past p n with
    | none => simp [residual,Evidence,input,h,guard]
    | some child =>
      have selected := ThreeUseResidualBindings.selected_classified h
      have unique := ((BindingChoice.select_eq_some_iff _ _).mp selected).2
      have answer : residual r p n = some true := by simp [residual,input,guard,h,selected]
      rw [answer,Option.some.injEq]
      constructor
      · rintro rfl
        have ok : (FiniteSourceHistory.run (FiniteSourceHistory.initial source) [[]]).isSome := by decide +kernel
        obtain ⟨last,legal⟩ := Option.isSome_iff_exists.mp ok
        refine ⟨input,child,[[]],last,h,by decide,legal,?_⟩
        rw [ThreeUseResidualBindings.savedFirst_eq _ (by decide) legal]
        exact (unique true).mpr rfl
      · rintro ⟨_,_,moves,last,_,nonempty,legal,keeps⟩
        rw [ThreeUseResidualBindings.savedFirst_eq moves nonempty legal] at keeps
        exact ((unique bit).mp keeps).symm
  · simp [residual,Evidence,input,guard,failure]

private theorem siblings (found : (ThreeUseResidualBindings.pairBirth p n past).isSome) :
    SiblingRequests.Siblings p n past := by
  induction past with
  | nil => contradiction
  | cons f past ih =>
    unfold ThreeUseResidualBindings.pairBirth at found
    split at found
    · exact .birth (by assumption)
    · split at found
      · exact .keep (by assumption) (ih found)
      · contradiction

theorem residual_sound (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) (hit : residual r p n = some bit) :
    bit = true ∧ compareRequests r p n = bit ∧
      PreservesBinding (BindingChoice.binding (readAtEncounter r.past p n)) bit := by
  unfold residual at hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨child,seen,picked⟩ := Option.bind_eq_some_iff.mp rest
  have ann := ThreeUseResidualBindings.selected_classified seen
  cases Option.some.inj (picked.symm.trans ann)
  exact ⟨rfl,FrontCopySourceChoices.siblings ct pre live (siblings (ThreeUseResidualBindings.classified_birth seen)),
    (((BindingChoice.select_eq_some_iff _ _).mp ann).2 true).mpr rfl⟩

/-- Classify any live cut, before the scheduler has chosen an ANN or COMM
    frame. A nonempty legal source development can then be chosen freely. -/
theorem at_pair (pre : Steps (RefStep GroupedThreeUseReference.oracle) k initial r)
    (live : HistoryOracle.LiveFan r p n) :
    ∃ child, classifyEncounter r.past p n = some child ∧
      residual r p n = some true ∧ compareRequests r p n = true ∧
      ∀ moves, moves ≠ [] → ∀ last,
        FiniteSourceHistory.run (FiniteSourceHistory.initial source) moves = some last →
        BindingChoice.select (ThreeUseResidualBindings.readEncounterWindow (ThreeUseResidualBindings.savedFirst moves)
          r.past p n) = some true := by
  have initialEq := RefState.initialNet_of_steps pre
  obtain ⟨fs,path,_⟩ := pre.labels
  obtain ⟨g,framed,_,rfl⟩ := GroupedThreeUseReference.replay_reference path
  let r := RefState.mk (GroupedRequestMachine.erase g) fs.reverse
  let o := GroupedThreeUseReference.oracle
  obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl (o r p n))
  have edge := RefFire.fire (oracle := o) live rule
  obtain ⟨_,step,_⟩ := GroupedThreeUseReference.replay_step framed edge
  obtain ⟨child,hit,_⟩ := GroupedThreeUseRuns.every_fan_read framed step rfl rfl
  change classifyEncounter fs.reverse p n = some child at hit
  have pick := ThreeUseResidualBindings.selected_classified hit
  refine ⟨child,hit,?_,FrontCopySourceChoices.siblings (A := allLAPP) closed pre live
    (siblings (ThreeUseResidualBindings.classified_birth hit)),?_⟩
  · simp [residual,initialEq,hit,pick,guard]
  · intro moves nonempty last legal
    rw [ThreeUseResidualBindings.savedFirst_eq moves nonempty legal]
    exact pick

private theorem no_old (pre : Steps (RefStep o) k initial r) : HistoryOracle.locate r p n = none := by
  cases h : HistoryOracle.locate r p n with
  | none => rfl
  | some site =>
    obtain ⟨⟨_,_,other⟩,_⟩ := (HistoryOracle.locate_iff pre).mp h
    have diff : initial.net ≠ site.start.net := by
      cases site with
      | repeated b | useGrid b => cases b <;> decide +kernel
      | binderCross | openCut | outerIdentity => decide +kernel
    exact False.elim (diff ((RefState.initialNet_of_steps pre).symm.trans (by
      cases site <;> exact RefState.initialNet_of_steps other)))

/-- A residual hit can overlap the generic identity-fork observation. Both
    select the same bit on any compiled history, regardless of its oracle. -/
theorem compatible (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (hit : Evidence r p n b) (known : SourceHistoryCompletion.Supported t r p n c) : b = c := by
  have chosen := residual_iff.mpr hit
  obtain ⟨input,child,moves,last,seen,_⟩ := hit
  have ann : residual r p n = some true := by
    simp [residual,input,guard,seen,ThreeUseResidualBindings.selected_classified seen]
  have startEq : refInit A t = initial :=
    congrArg (fun net => RefState.mk net []) ((RefState.initialNet_of_steps pre).symm.trans input)
  have old := no_old (p := p) (n := n) (startEq ▸ pre)
  have noneOld : HistoryOracle.queryWith HistoryOracle.witness r p n = none := by simp [HistoryOracle.queryWith,old]
  have fresh : IdentityForkOracle.query r p n = some c := by
    simpa [IdentityForkOracle.combined,noneOld] using
      (SourceHistoryCompletion.combined_iff HistoryOracle.witness ct pre).mpr known
  obtain ⟨⟨cut,d⟩,atFork,_⟩ := Option.bind_eq_some_iff.mp fresh
  exact (Option.some.inj (chosen.symm.trans ann)).trans
    (Option.some.inj ((IdentityForkOracle.classified ct pre atFork).2.2.1.symm.trans fresh))

private theorem agree (pre : Steps (RefStep GroupedThreeUseReference.oracle) k initial r)
    (live : HistoryOracle.LiveFan r p n) (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (fallback : Oracle) :
    GroupedThreeUseReference.oracle r p n = true ∧ compareRequests r p n = true ∧
      withResidual provide fallback r p n = true := by
  obtain ⟨_,hit,selected,physical,_⟩ := at_pair pre live
  have pick := ThreeUseResidualBindings.selected_classified hit
  refine ⟨by simp [GroupedThreeUseReference.oracle,pick],physical,?_⟩
  have old := no_old (p := p) (n := n) pre
  have rest : HistoryOracle.queryWith provide r p n = none := by simp [HistoryOracle.queryWith,old]
  cases fresh : IdentityForkRecognition.locate r p n with
  | none => simp [withResidual,IdentityForkReplay.oracle,IdentityForkOracle.combined,rest,
      IdentityForkOracle.query,fresh,selected]
  | some data =>
    obtain ⟨cut,d⟩ := data
    have extra := (IdentityForkOracle.classified (A := allLAPP) closed pre fresh).2.2.1
    simp [withResidual,IdentityForkReplay.oracle,IdentityForkOracle.combined,rest,extra]

private theorem transport
    (atSite : ∀ {k r p n}, Steps (RefStep GroupedThreeUseReference.oracle) k initial r →
      HistoryOracle.LiveFan r p n → other r p n = GroupedThreeUseReference.oracle r p n)
    (pre : Steps (RefStep GroupedThreeUseReference.oracle) k initial r) :
    Trace (RefFire GroupedThreeUseReference.oracle) fs r u ↔ Trace (RefFire other) fs r u := by
  constructor
  · exact fun path => OracleTransport.trace path pre (fun run _ _ live => atSite run live)
  · intro path
    induction path generalizing k with
    | nil => exact .nil
    | cons edge _ ih =>
      have e := OracleTransport.fire edge _ (fun _ _ live => (atSite pre live).symm)
      exact .cons e (ih (pre.snoc ⟨_,e⟩))

theorem candidate_traces :
    Trace (RefFire GroupedThreeUseReference.oracle) fs initial r ↔ Trace (RefFire compareRequests) fs initial r :=
  transport (fun pre live => by
    have eq := agree pre live HistoryOracle.witness (fun _ _ _ => false)
    exact eq.2.1.trans eq.1.symm) .nil

/-- The generic query with the residual-source extension has exactly the
    native frame traces of the front-copy implementation on this input. -/
theorem traces (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (fallback : Oracle) :
    Trace (RefFire (withResidual provide fallback)) fs initial r ↔ Trace (RefFire compareRequests) fs initial r := by
  have localEq {k u p n} (pre : Steps (RefStep GroupedThreeUseReference.oracle) k initial u)
      (live : HistoryOracle.LiveFan u p n) := agree pre live provide fallback
  exact (transport (fun pre live => (localEq pre live).2.2.trans (localEq pre live).1.symm) .nil).symm.trans
    candidate_traces

theorem driver_finishes : ∃ r, ReferenceDriver.finish? compareRequests 12 initial = some r := by
  apply ReferenceDriver.finish_of_bound
  intro n r run
  obtain ⟨fs,path,len⟩ := run.labels
  exact len ▸ GroupedThreeUseReference.reference_prefix_le_twelve (candidate_traces.mpr path).steps

theorem bounded : FrontCopyFanRefinement.BoundedCopies allLAPP source := by
  obtain ⟨r,done_⟩ := driver_finishes
  exact (FrontCopyFanRefinement.halt_iff_bounded_copies closed allLAPP).mp ⟨12,r,done_⟩

theorem driver_sound (done_ : ReferenceDriver.finish? compareRequests k initial = some r) :
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta source = Quot.mk Term.Beta v := by
  obtain ⟨⟨_,_,steps⟩,stop⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,path,_⟩ := steps.labels
  have native := (candidate_traces.mpr path).steps
  have halt := (ref_terminal_iff GroupedThreeUseReference.oracle r).mpr ((ref_terminal_iff _ r).mp stop)
  obtain ⟨_,_,_,out,_,_,ordinary,_⟩ := GroupedThreeUseReference.every_reference_schedule (.finite native halt)
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj out)
  exact ⟨_,(AmbientCopySpec.of_ordinary ordinary).mpr rfl,
    (Term.churchRosser ..).mpr ⟨_,ThreeUseLocalDomain.normalizes.1,.refl _⟩⟩

theorem all_schedules :
    ∃ h, Steps (RunStep FrontCopyMachine.implementation) 12
        (S8S10.start FrontCopyMachine.implementation allLAPP source closed) h ∧
      Terminal (RunStep FrontCopyMachine.implementation) h ∧
      (∀ out, Schedule.MaximalRun (RunStep FrontCopyMachine.implementation)
        (S8S10.start FrontCopyMachine.implementation allLAPP source closed) out → out = some (12,h)) ∧
      ∀ v, AmbientCopySpec.physical h.val v ↔ GroupedThreeUseRuns.nf = v := by
  obtain ⟨_,fs,_,len,_,path,stop,ordinary,_⟩ := GroupedThreeUseReference.complete
  have native := (candidate_traces.mp path).steps
  have halt := (ref_terminal_iff compareRequests _).mpr ((ref_terminal_iff _ _).mp stop)
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨h,actual,rel⟩ := sim.replay_length (fun e => FrontCopyMachine.commit_visible e)
    (sim.initial allLAPP source closed) native
  have terminal := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  rw [len] at actual
  exact ⟨h,actual,terminal,fun _ => Schedule.maximalOutcome sim.diamond actual terminal,
    fun _ => (sim.observe rel terminal _).trans (AmbientCopySpec.of_ordinary ordinary)⟩

/-- Charge every physical run against an independently scheduled, source-
    completed terminal run. Both counts are exactly twelve. -/
theorem exact_cost (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (fallback : Oracle)
    (reference : Trace (RefFire (withResidual provide fallback)) fs initial r)
    (stopped : Terminal (RefStep (withResidual provide fallback)) r)
    (physical : Trace (LiveFire FrontCopyMachine.implementation) cs
      (S8S10.start FrontCopyMachine.implementation allLAPP source closed) h)
    (halt : Terminal (RunStep FrontCopyMachine.implementation) h) :
    Cost.work (managerCount (FrontCopyMachine.implementation.initial allLAPP source)) cs = fs.length ∧
      fs.length = 12 := by
  have candidate := (traces provide fallback).mp reference
  have empty := (ref_terminal_iff _ r).mp stopped
  obtain ⟨_,_,_,out,_⟩ := GroupedThreeUseReference.every_reference_schedule
    (.finite (candidate_traces.mpr candidate).steps ((ref_terminal_iff _ r).mpr empty))
  exact ⟨FrontCopyFanRefinement.work_eq_reference closed candidate.steps ((ref_terminal_iff _ r).mpr empty)
    physical halt,(Prod.mk.inj (Option.some.inj out)).1⟩

end S8S10.PortOrigin.ThreeUseSourceCompletion
