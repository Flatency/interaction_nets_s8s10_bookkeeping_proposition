import S8S10.ErasedEagerSockets
import S8S10.ErasedOmegaPlacementAudit

namespace S8S10.PortOrigin.RepairedErasedOmegaCoverage

open ErasedOmegaCertificate (source closed)
open ErasedOmegaPlacements (HasLAPP expected)
open ErasedOmegaPlacementAudit (minimum)
open ErasedEagerSockets (locate query)
open FrontCopyFanHistory (compareRequests)
open PublicPrefixReplay (Observers)
open SourceHistoryJoin (Contact)
open TraceSourceJoin (contacts)
open Schedule (Trace Steps Terminal)

/-- Additional depth of the dynamic/frozen search. The two propagated-socket
    lookups read a fixed beta at the argument directly in their own query. -/
def depth (A : Placement) : Nat := (minimum A).getD 0

private def directOrEmpty (c : Contact) : Bool :=
  (locate c.state c.positive c.negative).isSome ||
    FanBindingPrefix.observe c.state c.positive c.negative [] == some (some c.answer)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked (outer : Bool) :
    (ReferenceDriver.finish? compareRequests 27 (refInit (ErasedEagerSockets.placement outer) source)).any
      (fun z => (contacts [] z.past.reverse).all directOrEmpty) = true := by
  cases outer <;> decide +kernel

private theorem repaired_trace (inside : HasLAPP A) (gap : minimum A = none) :
    ∃ fs z, Trace (RefFire compareRequests) fs (refInit A source) z ∧ Terminal (RefStep compareRequests) z ∧
      (contacts [] fs).all directOrEmpty = true := by
  have config : A [.arg] = true ∧ A [.arg,.fn,.body] = false ∧ A [.arg,.arg,.body] = true := by
    unfold minimum at gap
    cases h : A [.arg] <;> cases l : A [.arg,.fn,.body] <;> cases v : A [.arg,.arg,.body] <;>
      simp_all
  let B := ErasedEagerSockets.placement (A [])
  have fits : SourcePlacementRecovery.Agrees B A [] source := by
    simp [B,ErasedEagerSockets.placement,SourcePlacementRecovery.Agrees,source,ReferenceExamples.idTerm,
      ReferenceExamples.omega,ReferenceExamples.dupTerm,config]
  have same : refInit B source = refInit A source := by
    simp only [refInit,compileRoot,rootFragment,SourcePlacementRecovery.emit_eq source _ _ _ fits]
  have check := checked (A [])
  obtain ⟨z,done_,_⟩ := ErasedOmegaPlacements.driver A inside
  change (ReferenceDriver.finish? compareRequests 27 (refInit B source)).any _ = true at check
  rw [same,done_] at check
  obtain ⟨⟨_,_,pre⟩,halt⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,_⟩ := pre.labels
  have time : z.past.reverse = fs := by simp [FixedReference.past_of_trace tr,refInit]
  exact ⟨fs,z,tr,halt,by simpa [time] using check⟩

/-- At every live fan of either repaired placement the two producer trees
    identify a propagated socket, or the empty script already supplies its table. -/
theorem repaired_site (inside : HasLAPP A) (gap : minimum A = none)
    (pre : Steps (RefStep compareRequests) k (refInit A source) r) (live : HistoryOracle.LiveFan r p n) :
    (∃ s, locate r p n = some s) ∨ (⟨r,p,n,compareRequests r p n⟩ : Contact).seen [] := by
  obtain ⟨fs,z,tr,halt,check⟩ := repaired_trace inside gap
  have casesAt (c : Contact) (mem : c ∈ contacts [] fs) :
      (∃ s, locate c.state c.positive c.negative = some s) ∨ c.seen [] := by
    simpa [directOrEmpty,Option.isSome_iff_exists,SourceHistoryJoin.Contact.seen] using
      (List.all_eq_true.mp check c mem)
  have named (c : Contact) (mem : c ∈ contacts [] fs) :
      (ProducerBindingTransport.key c.state c.positive c.negative).isSome = true := by
    rcases casesAt c mem with ⟨s,found⟩ | seen
    · exact Option.isSome_iff_exists.mpr ⟨_,(ErasedEagerSockets.located found).2⟩
    · exact ProducerBindingTransport.named_of_seen seen
  obtain ⟨c,mem,same⟩ := ProducerScheduleCoverage.matches_live closed tr halt named pre live
  obtain ⟨_,donor⟩ := TraceSourceJoin.reached (.nil (s := refInit A source)) tr c mem
  have src := RefState.source_of_steps closed pre
  have src' := RefState.source_of_steps closed donor
  rcases casesAt c mem with ⟨s,found⟩ | seen
  · obtain ⟨key,left,right⟩ := same
    exact Or.inl ⟨s,by simpa [locate,src,src',left,right] using found⟩
  · obtain ⟨table,rows⟩ := (TraceBindingTables.identifies_iff src').mpr seen
    have base := (RefState.initialNet_steps donor).trans (RefState.initialNet_steps pre).symm
    obtain ⟨bit,kept⟩ := ProducerBindingTransport.transport closed pre base
      (TraceContactCommit.realized tr c mem).1 live same rows
    exact Or.inr (bit ▸ (TraceBindingTables.identifies_iff src).mp ⟨table,kept⟩)

/-- Every native schedule of each of the fourteen placements passes the
    finite public audit with the displayed source and native bounds. -/
theorem audit (inside : HasLAPP A) (v : Observers) (enough : depth A ≤ m) (bound : (expected A).steps ≤ n) :
    FinitePublicCoverage.audit query v m n A source = true := by
  cases h : minimum A with
  | some d =>
    exact ErasedOmegaPlacementAudit.public_of_dynamic ErasedEagerSockets.sound v
      ((ErasedOmegaPlacementAudit.dynamic_iff inside).mpr ⟨⟨d,h,by simpa [depth,h] using enough⟩,bound⟩)
  | none =>
    obtain ⟨fs,z,tr,halt,_⟩ := repaired_trace inside h
    rw [FinitePublicCoverage.audit_eq closed,NativeCoverageTree.check_iff]
    refine ⟨fun pre => Nat.le_trans (NativeDriverBound.prefix_le_halt closed tr.steps halt pre)
      ((ErasedOmegaPlacements.native_complete inside tr.steps halt).2.1 ▸ bound),?_⟩
    intro k r p j pre live
    rcases repaired_site inside h pre live with ⟨s,loc⟩ | seen
    · obtain ⟨_,hit,bit⟩ := ErasedEagerSockets.observed closed pre live loc
      simp [SourcePrefixReplay.bounded,SourceWindowExtension.base,hit,bit]
    · cases old : SourceWindowExtension.base query v r p j with
      | some b =>
        have eq := SourceWindowExtension.semantic_sound ErasedEagerSockets.sound v closed pre live
          (show SourcePrefixReplay.semantic (SourceWindowExtension.base query v) r p j = some b by
            simp [SourcePrefixReplay.semantic,old])
        simp [SourcePrefixReplay.bounded,old,eq]
      | none =>
        obtain ⟨_,front,tail,eq,wit⟩ := (FanBindingPrefix.observe_iff (RefState.source_of_steps closed pre)).mp seen
        have empty : front = [] := (List.append_eq_nil_iff.mp eq.symm).1
        simpa [SourcePrefixReplay.bounded,old] using
          FanBindingSearch.answer_iff.mpr ⟨front,by simp [empty],wit⟩

theorem covers (inside : HasLAPP A) (v : Observers) :
    SourceWindowExtension.Covers query v A source :=
  (FinitePublicCoverage.audit_sound ErasedEagerSockets.sound closed
    (audit inside v (Nat.le_refl _) (Nat.le_refl _))).2

/-- Every completion of the public reference reads the identity at the
    root and has the same placement-dependent interaction counts. -/
theorem public_maximal (inside : HasLAPP A) (v : Observers) (rem : Paired)
    (run : Schedule.MaximalRun (RefStep (SourceWindowExtension.reference query v rem)) (refInit A source) out) :
    ∃ r, out = some ((expected A).steps,r) ∧ ErasedOmegaPlacements.tally (r.past.map Frame.action) = expected A ∧
      ∀ w, AmbientCopySpec.reference.denotes r w ↔ ReferenceExamples.idTerm = w := by
  have equivalent := fun {k r} => FinitePublicCoverage.steps_iff (k := k) (r := r)
    ErasedEagerSockets.sound closed (covers inside v) rem
  cases run with
  | finite pre halt =>
    exact ErasedOmegaPlacements.native_maximal inside (.finite (equivalent.mpr pre)
      ((ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp halt)))
  | infinite forever =>
    obtain ⟨z,done_,_⟩ := ErasedOmegaPlacements.driver A inside
    obtain ⟨u,long⟩ := forever.prefixOfLength 28
    have b := (NativeDriverBound.finish_iff_bound closed A 27).mp (by simp [done_]) _ _ (equivalent.mpr long)
    omega

private def onePlacement (outer : Bool) : Placement := fun p =>
  (outer && p == []) || p == [.arg] || p == [.arg,.fn,.body]

private def lateCommMiss (c : Contact) : Bool :=
  !c.answer && c.state.past.length ≥ 16 &&
    (SourcePrefixReplay.bounded (SourceWindowExtension.base query OmegaPrefixReplay.observers)
    0 c.state c.positive c.negative).isNone

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedMiss (outer : Bool) :
    (ReferenceDriver.finish? compareRequests 27 (refInit (onePlacement outer) source)).any
      (fun z => (contacts [] z.past.reverse).any lateCommMiss) = true := by
  cases outer <;> decide +kernel

private theorem needs_one (inside : HasLAPP A) (one : depth A = 1) (v : Observers)
    (ok : FinitePublicCoverage.audit query v 0 n A source = true) : False := by
  have config : A [.arg] = true ∧ A [.arg,.fn,.body] = true ∧ A [.arg,.arg,.body] = false := by
    unfold depth minimum at one
    unfold HasLAPP at inside
    cases h : A [.arg] <;> cases l : A [.arg,.fn,.body] <;> cases v : A [.arg,.arg,.body] <;> simp_all
  let B := onePlacement (A [])
  have fits : SourcePlacementRecovery.Agrees B A [] source := by
    simp [B,onePlacement,SourcePlacementRecovery.Agrees,source,ReferenceExamples.idTerm,
      ReferenceExamples.omega,ReferenceExamples.dupTerm,config]
  have same : refInit B source = refInit A source := by
    simp only [refInit,compileRoot,rootFragment,SourcePlacementRecovery.emit_eq source _ _ _ fits]
  obtain ⟨z,done_,_⟩ := ErasedOmegaPlacements.driver A inside
  obtain ⟨⟨_,_,pre⟩,_⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,_⟩ := pre.labels
  have check := checkedMiss (A [])
  change (ReferenceDriver.finish? compareRequests 27 (refInit B source)).any _ = true at check
  rw [same,done_] at check
  have time : z.past.reverse = fs := by simp [FixedReference.past_of_trace tr,refInit]
  obtain ⟨c,mem,miss⟩ := List.any_eq_true.mp (show (contacts [] fs).any lateCommMiss = true by simpa [time] using check)
  obtain ⟨_,reach⟩ := TraceSourceJoin.reached (.nil (s := refInit A source)) tr c mem
  rw [FinitePublicCoverage.audit_eq closed,NativeCoverageTree.check_iff] at ok
  have hit := ok.2 reach (TraceContactCommit.realized tr c mem).1
  simp only [SourcePrefixReplay.bounded,SourceWindowExtension.base,ForkOperandReplay.base,ForkChildSearch.base,
    PublicPrefixReplay.base_eq v OmegaPrefixReplay.observers closed reach] at hit
  have no := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp miss).2
  simp only [SourcePrefixReplay.bounded,SourceWindowExtension.base,ForkOperandReplay.base,ForkChildSearch.base] at no
  exact Option.noConfusion (no.symm.trans hit)

/-- Native exhaustion and the remaining source-search depth are both exact. -/
theorem audit_iff (inside : HasLAPP A) (v : Observers) :
    FinitePublicCoverage.audit query v m n A source = true ↔ depth A ≤ m ∧ (expected A).steps ≤ n := by
  refine ⟨fun ok => ?_,fun ⟨small,bound⟩ => audit inside v small bound⟩
  obtain ⟨z,done_,_⟩ := ErasedOmegaPlacements.driver A inside
  obtain ⟨⟨_,_,pre⟩,halt⟩ := ReferenceDriver.sound done_
  have checkedTree := (FinitePublicCoverage.audit_eq closed ▸ ok)
  have bound := (NativeCoverageTree.check_iff.mp checkedTree).1 pre
  refine ⟨?_,(ErasedOmegaPlacements.native_complete inside pre halt).2.1 ▸ bound⟩
  have small : depth A ≤ 1 := by
    unfold depth minimum
    repeat' split
    all_goals decide
  by_cases positive : 1 ≤ m
  · omega
  · have zero : m = 0 := by omega
    subst m
    by_cases one : depth A = 1
    · exact (needs_one inside one v ok).elim
    · omega

end S8S10.PortOrigin.RepairedErasedOmegaCoverage
