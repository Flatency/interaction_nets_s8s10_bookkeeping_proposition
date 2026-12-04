import S8S10.SingleScheduleAudit
import S8S10.ErasedOmegaPlacements
import S8S10.OmegaPrefixReplay

namespace S8S10.PortOrigin.ErasedOmegaPlacementAudit

open ErasedOmegaCertificate (source closed)
open ErasedOmegaPlacements (HasLAPP expected)
open FrontCopyFanHistory (compareRequests)
open PublicPrefixReplay (Observers)
open SourceHistoryJoin (Contact)
open TraceSourceJoin (contacts)
open Schedule (Trace Terminal)

/-- Minimum dynamic/frozen search depth among the fourteen terminating
    placements studied here. A missing value denotes a permanent gap. -/
def minimum (A : Placement) : Option Nat :=
  if !A [.arg] then some 0
  else if A [.arg,.fn,.body] then some 1
  else if A [.arg,.arg,.body] then none else some 0

private def marking (outer root left right : Bool) : Placement
  | [] => outer
  | [.arg] => root
  | [.arg,.fn,.body] => left
  | [.arg,.arg,.body] => right
  | _ => false

private def old (c : Contact) := ForkOperandReplay.base OmegaPrefixReplay.observers c.state c.positive c.negative

private def zeroMiss (c : Contact) :=
  (old c).isNone && (FanBindingSearch.answer c.state c.positive c.negative 0).isNone

/-- All three lookups fail before any source history is searched. -/
def blind (c : Contact) :=
  (old c).isNone && (DynamicBinderMeeting.locate c.state c.positive c.negative).isNone &&
    (FrozenFanContact.locate c.state c.positive c.negative).isNone

def coordinates (c : Contact) := (c.state.past.length,c.positive,c.negative,c.answer)

def missingPairs (outer : Bool) : List (Nat × Nat × Nat × Bool) :=
  if outer then [(10,30,18,true),(11,26,29,true)] else [(11,32,20,true),(12,28,31,true)]

def script (d : Nat) : List Source.Addr := List.replicate d [.arg]

private def inspect (required : Option Nat) (outer : Bool) (fs : List Frame) : Bool :=
  let cs := contacts [] fs
  match required with
  | some d =>
    (cs.all fun c => FanBindingPrefix.observe c.state c.positive c.negative (script d) == some (some c.answer)) &&
      (d == 0 || cs.any zeroMiss)
  | none => ((cs.filter blind).map coordinates == missingPairs outer)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fourteen (outer root left right : Bool) :
    let A := marking outer root left right
    HasLAPP A → (ReferenceDriver.finish? compareRequests 27 (refInit A source)).any
      (fun r => inspect (minimum A) (A []) r.past.reverse) = true := by
  unfold HasLAPP
  cases outer <;> cases root <;> cases left <;> cases right <;> decide +kernel

private theorem schedule (A : Placement) (inside : HasLAPP A) :
    ∃ fs r, Trace (RefFire compareRequests) fs (refInit A source) r ∧ Terminal (RefStep compareRequests) r ∧
      fs.length = (expected A).steps ∧ inspect (minimum A) (A []) fs = true := by
  let B := marking (A []) (A [.arg]) (A [.arg,.fn,.body]) (A [.arg,.arg,.body])
  have fits : SourcePlacementRecovery.Agrees B A [] source := by
    simp [B,marking,SourcePlacementRecovery.Agrees,source,ReferenceExamples.idTerm,
      ReferenceExamples.omega,ReferenceExamples.dupTerm]
  have same : refInit B source = refInit A source := by
    simp only [refInit,compileRoot,rootFragment,SourcePlacementRecovery.emit_eq source _ _ _ fits]
  have sample := fourteen (A []) (A [.arg]) (A [.arg,.fn,.body]) (A [.arg,.arg,.body]) inside
  change (ReferenceDriver.finish? compareRequests 27 (refInit B source)).any
    (fun r => inspect (minimum A) (A []) r.past.reverse) = true at sample
  obtain ⟨r,done_,_⟩ := ErasedOmegaPlacements.driver A inside
  rw [same,done_] at sample
  obtain ⟨⟨_,_,pre⟩,stop⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,len⟩ := pre.labels
  have timeline : r.past.reverse = fs := by simp [FixedReference.past_of_trace tr,refInit]
  exact ⟨fs,r,tr,stop,len.trans (ErasedOmegaPlacements.native_complete inside pre stop).2.1,
    by simpa [timeline] using sample⟩

private theorem old_eq (v : Observers) (pre : Schedule.Steps (RefStep compareRequests) k (refInit A source) c.state) :
    ForkOperandReplay.base v c.state c.positive c.negative = old c := by
  simp only [old,ForkOperandReplay.base,ForkChildSearch.base,PublicPrefixReplay.base_eq v OmegaPrefixReplay.observers closed pre]

theorem blind_misses (miss : blind c = true) (m : Nat) :
    FanBindingSearch.answer c.state c.positive c.negative m = none := by
  obtain ⟨⟨_,hd⟩,hf⟩ := (Bool.and_eq_true_iff.mp miss).imp_left Bool.and_eq_true_iff.mp
  simp [FanBindingSearch.answer,DynamicBinderSearch.search,FanBindingSearch.searchFrozen,
    Option.isNone_iff_eq_none.mp hd,Option.isNone_iff_eq_none.mp hf]

/-- At either missed ANN, even unbounded source search together with the
    existing public, operand and child lookups gives no decision. -/
theorem blind_unresolved (v : Observers)
    (pre : Schedule.Steps (RefStep compareRequests) k (refInit A source) c.state) (miss : blind c = true) :
    SourcePrefixReplay.semantic (SourceWindowExtension.base (fun _ _ _ => none) v)
      c.state c.positive c.negative = none := by
  have prior := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp miss).1).1
  have unsupported : FanBindingSearch.support c.state c.positive c.negative = none := by
    cases result : FanBindingSearch.support c.state c.positive c.negative with
    | none => rfl
    | some b =>
      obtain ⟨xs,wit⟩ := FanBindingSearch.support_iff.mp result
      have hit := FanBindingSearch.answer_iff.mpr ⟨xs,Nat.le_refl _,wit⟩
      simp [blind_misses miss] at hit
  simp [SourcePrefixReplay.semantic,SourceWindowExtension.base,old_eq v pre,prior,unsupported]

/-- The two missed ANN contacts on the driver for each of the two affected
    placements. Their search failure is independent of source fuel. -/
theorem missing_ann (inside : HasLAPP A) (missing : minimum A = none) :
    ∃ fs r, Trace (RefFire compareRequests) fs (refInit A source) r ∧ Terminal (RefStep compareRequests) r ∧
      ((contacts [] fs).filter blind).map coordinates = missingPairs (A []) := by
  obtain ⟨fs,r,tr,stop,_,check⟩ := schedule A inside
  exact ⟨fs,r,tr,stop,by simpa [inspect,missing] using check⟩

/-- A single script, empty or one contraction in the argument, supplies
    every live fan pair on every schedule of a covered placement. -/
theorem shared_script (inside : HasLAPP A) (required : minimum A = some d)
    (pre : Schedule.Steps (RefStep compareRequests) k (refInit A source) r)
    (live : HistoryOracle.LiveFan r p n) :
    (⟨r,p,n,compareRequests r p n⟩ : Contact).seen (script d) := by
  obtain ⟨fs,z,tr,stop,_,checked⟩ := schedule A inside
  simp only [inspect,required] at checked
  have all (c : Contact) (mem : c ∈ contacts [] fs) : c.seen (script d) :=
    beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1 c mem)
  obtain ⟨c,mem,same⟩ := ProducerScheduleCoverage.matches_live closed tr stop
    (fun c mem => ProducerBindingTransport.named_of_seen (all c mem)) pre live
  obtain ⟨_,donor⟩ := TraceSourceJoin.reached (.nil (s := refInit A source)) tr c mem
  obtain ⟨table,rows⟩ := (TraceBindingTables.identifies_iff (RefState.source_of_steps closed donor)).mpr (all c mem)
  have base := (RefState.initialNet_steps donor).trans (RefState.initialNet_steps pre).symm
  obtain ⟨bit,kept⟩ := ProducerBindingTransport.transport closed pre base
    (TraceContactCommit.realized tr c mem).1 live same rows
  rw [bit]
  exact (TraceBindingTables.identifies_iff (RefState.source_of_steps closed pre)).mp ⟨table,kept⟩

private theorem possible (inside : HasLAPP A) (required : minimum A = some d) (depth : d ≤ m)
    (lengthBound : (expected A).steps ≤ n) : SingleScheduleAudit.audit m n A source = true := by
  obtain ⟨fs,r,tr,halt,len,checked⟩ := schedule A inside
  simp only [inspect,required] at checked
  have views := (Bool.and_eq_true_iff.mp checked).1
  rw [SingleScheduleAudit.audit_eq closed,NativeCoverageTree.check_iff]
  refine ⟨fun pre => Nat.le_trans (NativeDriverBound.prefix_le_halt closed tr.steps halt pre) (len ▸ lengthBound),
    (SingleScheduleAudit.check_iff closed tr halt).mp ?_⟩
  apply (TraceSourceJoin.accepts_iff_contacts ..).mpr
  intro c mem
  have hit := beq_iff_eq.mp (List.all_eq_true.mp views c mem)
  have src := TraceSourceJoin.source_at closed (.nil (s := refInit A source)) tr c mem
  obtain ⟨_,front,tail,eq,wit⟩ := (FanBindingPrefix.observe_iff src).mp hit
  have bound := congrArg List.length eq
  simp [script] at bound
  exact FanBindingSearch.answer_iff.mpr ⟨front,by omega,wit⟩

/-- Any sound earlier lookup can coexist with a successful dynamic/frozen
    certificate on this input. -/
theorem public_of_dynamic (sound : SourceWindowExtension.Sound q) (v : Observers)
    (passed : SingleScheduleAudit.audit m n A source = true) :
    FinitePublicCoverage.audit q v m n A source = true := by
  rw [SingleScheduleAudit.audit_eq closed,NativeCoverageTree.check_iff] at passed
  rw [FinitePublicCoverage.audit_eq closed,NativeCoverageTree.check_iff]
  refine ⟨passed.1,?_⟩
  intro k r p j pre live
  cases oldHit : SourceWindowExtension.base q v r p j with
  | none => simpa [SourcePrefixReplay.bounded,oldHit] using passed.2 pre live
  | some d =>
    have same := SourceWindowExtension.semantic_sound sound v closed pre live
      (show SourcePrefixReplay.semantic (SourceWindowExtension.base q v) r p j = some d by
        simp [SourcePrefixReplay.semantic,oldHit])
    simp [SourcePrefixReplay.bounded,oldHit,same]

private theorem necessary (inside : HasLAPP A) (v : Observers)
    (passed : FinitePublicCoverage.audit (fun _ _ _ => none) v m n A source = true) :
    (∃ d, minimum A = some d ∧ d ≤ m) ∧ (expected A).steps ≤ n := by
  obtain ⟨fs,r,tr,stop,len,checked⟩ := schedule A inside
  rw [FinitePublicCoverage.audit_eq closed,NativeCoverageTree.check_iff] at passed
  refine ⟨?_,len ▸ passed.1 tr.steps⟩
  have accepted (c : Contact) (mem : c ∈ contacts [] fs) (no : old c = none) :
      (FanBindingSearch.answer c.state c.positive c.negative m).isSome = true := by
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached (.nil (s := refInit A source)) tr c mem
    have hit := passed.2 pre (TraceContactCommit.realized tr c mem).1
    apply Option.isSome_iff_exists.mpr
    exact ⟨_,by simpa [SourcePrefixReplay.bounded,SourceWindowExtension.base,old_eq v pre,no] using hit⟩
  cases h : minimum A with
  | none =>
    have gaps := beq_iff_eq.mp (show _ == _ by simpa only [inspect,h] using checked)
    have nonempty : ((contacts [] fs).filter blind) ≠ [] := by
      intro empty
      cases outer : A [] <;> simp [empty,missingPairs,outer] at gaps
    obtain ⟨c,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨member,miss⟩ := List.mem_filter.mp mem
    have oldMiss := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp miss).1).1
    have impossible := accepted c member oldMiss
    simp [blind_misses miss] at impossible
  | some d =>
    refine ⟨d,rfl,?_⟩
    have lenD : d ≤ 1 := by
      unfold minimum at h
      repeat' split at h
      all_goals simp_all <;> omega
    apply Classical.byContradiction
    intro bad
    have one : d = 1 := by omega
    have zero : m = 0 := by omega
    simp only [inspect,h] at checked
    obtain ⟨_,gap⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨c,member,miss⟩ := List.any_eq_true.mp (show (contacts [] fs).any zeroMiss = true by simpa [one] using gap)
    obtain ⟨no,noneAtZero⟩ := Bool.and_eq_true_iff.mp miss
    have impossible := accepted c member (Option.isNone_iff_eq_none.mp no)
    simp [zero,Option.isNone_iff_eq_none.mp noneAtZero] at impossible

/-- For strictly dynamic/frozen search, these are the exact two budgets.
    When minimum is absent, no finite source or native budget can pass. -/
theorem dynamic_iff (inside : HasLAPP A) :
    SingleScheduleAudit.audit m n A source = true ↔
      (∃ d, minimum A = some d ∧ d ≤ m) ∧ (expected A).steps ≤ n :=
  ⟨fun pass => necessary inside OmegaPrefixReplay.observers
    (public_of_dynamic (fun _ _ _ h => by contradiction) _ pass),
   fun ⟨⟨_,h,depth⟩,bound⟩ => possible inside h depth bound⟩

/-- The earlier public, operand and child-fork lookups do not repair the
    two missing ANN contacts or lower the minimum in the one-step cases. -/
theorem public_iff (inside : HasLAPP A) (v : Observers) :
    FinitePublicCoverage.audit (fun _ _ _ => none) v m n A source = true ↔
      (∃ d, minimum A = some d ∧ d ≤ m) ∧ (expected A).steps ≤ n :=
  ⟨necessary inside v,fun ok => public_of_dynamic (fun _ _ _ h => by contradiction) v ((dynamic_iff inside).mpr ok)⟩

end S8S10.PortOrigin.ErasedOmegaPlacementAudit
