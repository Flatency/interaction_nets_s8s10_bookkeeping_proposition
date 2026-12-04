import S8S10.ProducerScheduleCoverage
import S8S10.ErasedOmegaTraceRead
import S8S10.ErasedOmegaPlacements

namespace S8S10.PortOrigin.ErasedOmegaAllOrders

open ErasedOmegaCertificate (source closed)
open ErasedOmegaWindows (placement inArgument)
open ErasedOmegaTraceRead (terminalState frames pairs path history_iff)
open FrontCopyFanHistory (compareRequests)
open SourceHistoryJoin (Contact)
open PublicPrefixReplay (Observers)
open Schedule (Trace Steps Terminal MaximalRun)
open ReferenceExamples (idTerm)

private theorem stopped : Terminal (RefStep compareRequests) terminalState :=
  (ReferenceCertificate.stopped_iff ..).mp (by decide +kernel)

private theorem length_eq : frames.length = 27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem named : ∀ c ∈ pairs, (ProducerBindingTransport.key c.state c.positive c.negative).isSome = true :=
  List.all_eq_true.mp (by decide +kernel : pairs.all
    (fun c => (ProducerBindingTransport.key c.state c.positive c.negative).isSome) = true)

private theorem seen : ∀ c ∈ pairs, c.seen inArgument :=
  (history_iff inArgument).mpr ⟨⟨_,rfl⟩,[],rfl⟩

theorem covers (q : SourcePrefixReplay.Lookup) (v : Observers) :
    SourceWindowExtension.Covers q v placement source :=
  ProducerScheduleCoverage.covered closed path stopped named (fun c mem => ⟨inArgument,seen c mem⟩)

/-- At every waiting fan, the same one-step source script recovers all
    four cells of its corresponding contact on the 27-frame execution. -/
theorem table_at (pre : Steps (RefStep compareRequests) k (refInit placement source) r)
    (live : HistoryOracle.LiveFan r p n) :
    ∃ c ∈ pairs, ProducerBindingTransport.Same c.state c.positive c.negative r p n ∧
      compareRequests r p n = c.answer ∧ ∃ table,
        TraceBindingTables.Identifies c source inArgument table ∧
        TraceBindingTables.Identifies ⟨r,p,n,c.answer⟩ source inArgument table := by
  obtain ⟨c,mem,same⟩ := ProducerScheduleCoverage.matches_live closed path stopped named pre live
  obtain ⟨_,donor⟩ := TraceSourceJoin.reached (.nil (s := refInit placement source)) path c mem
  obtain ⟨table,rows⟩ := (TraceBindingTables.identifies_iff (RefState.source_of_steps closed donor)).mpr (seen c mem)
  have base := (RefState.initialNet_steps donor).trans (RefState.initialNet_steps pre).symm
  obtain ⟨bit,kept⟩ := ProducerBindingTransport.transport closed pre base (TraceContactCommit.realized path c mem).1
    live same rows
  exact ⟨c,mem,same,bit,table,rows,kept⟩

/-- The two budgets measure different computations. One source contraction
    suffices everywhere and the longest native prefix has exactly 27 steps. -/
theorem audit (sound : SourceWindowExtension.Sound q) (v : Observers) {src native : Nat}
    (enoughSource : 1 ≤ src) (enoughNative : 27 ≤ native) :
    FinitePublicCoverage.audit q v src native placement source = true := by
  rw [FinitePublicCoverage.audit_eq closed,NativeCoverageTree.check_iff]
  constructor
  · intro k r pre
    have le := NativeDriverBound.prefix_le_halt closed path.steps stopped pre
    exact Nat.le_trans (length_eq ▸ le) enoughNative
  · intro k r p n pre live
    obtain ⟨c,_,_,bit,table,_,kept⟩ := table_at pre live
    have obs := (TraceBindingTables.identifies_iff (RefState.source_of_steps closed pre)).mp ⟨table,kept⟩
    obtain ⟨_,front,tail,eq,wit⟩ := (FanBindingPrefix.observe_iff (RefState.source_of_steps closed pre)).mp obs
    have small : front.length ≤ 1 := by
      have len := congrArg List.length eq
      simp only [List.length_append] at len
      change 1 = _ at len
      omega
    have hit := FanBindingSearch.answer_iff.mpr ⟨front,Nat.le_trans small enoughSource,wit⟩
    cases old : SourceWindowExtension.base q v r p n with
    | none => simp [SourcePrefixReplay.bounded,old,bit,hit]
    | some d =>
      have same := SourceWindowExtension.semantic_sound sound v closed pre live
        (show SourcePrefixReplay.semantic (SourceWindowExtension.base q v) r p n = some d by
          simp [SourcePrefixReplay.semantic,old])
      simp [SourcePrefixReplay.bounded,old,same]

/-- With no supplementary lookup the late COMM of the reference path
    forces the one-unit source budget, for every choice of observers. -/
theorem audit_iff (v : Observers) (src native : Nat) :
    FinitePublicCoverage.audit (fun _ _ _ => none) v src native placement source = true ↔
      1 ≤ src ∧ 27 ≤ native := by
  constructor
  · intro passed
    rw [FinitePublicCoverage.audit_eq closed,NativeCoverageTree.check_iff] at passed
    refine ⟨?_,length_eq ▸ passed.1 path.steps⟩
    cases src with
    | succ => omega
    | zero =>
      let c := ErasedOmegaWindows.Contact.comm
      have pre := ErasedOmegaWindows.reached c
      have live := (ErasedOmegaWindows.crossing c v (fun _ _ _ => False)).1
      have result := passed.2 pre live
      have old := (ErasedOmegaWindows.old_misses c).1
      have same : ForkOperandReplay.base v c.atState c.pos c.neg = none := by
        simpa only [ForkOperandReplay.base,ForkChildSearch.base,
          PublicPrefixReplay.base_eq v OmegaPrefixReplay.observers closed pre] using old
      simp [SourcePrefixReplay.bounded,SourceWindowExtension.base,same,(ErasedOmegaWindows.old_misses c).2] at result
  · rintro ⟨enough,limit⟩
    exact audit (fun _ _ _ h => by contradiction) v enough limit

private theorem inside : ErasedOmegaPlacements.HasLAPP placement := by unfold ErasedOmegaPlacements.HasLAPP; decide

/-- A single concrete certificate uses the argument contraction to explain
    the fan decisions, then the root contraction to return I. -/
theorem certificate (sound : SourceWindowExtension.Sound q) (v : Observers) :
    AmbientResultCertificate.certify q v 1 27 0 (inArgument ++ [[]]) placement source = some idTerm := by
  obtain ⟨r,done_,_,root⟩ := ErasedOmegaPlacements.driver placement inside
  obtain ⟨⟨_,_,reach⟩,stop⟩ := ReferenceDriver.sound done_
  have read : AmbientResultCertificate.readAt r 0 = some idTerm := by
    simp [AmbientResultCertificate.readAt,(Readback.graphRoot_spec (graphOf r.net) idTerm).mp root]
  have good := AmbientResultCertificate.verify_of_read closed reach stop read
    (moves := inArgument ++ [[]]) (u := (FiniteSourceHistory.run (FiniteSourceHistory.initial source)
      (inArgument ++ [[]])).get (by decide)) rfl rfl rfl
  simp [AmbientResultCertificate.certify,audit sound v (Nat.le_refl 1) (Nat.le_refl 27),guard,done_,good]

/-- All completions have the same terminal source answer and the same
    counts: four ANN, two COMM, and three native beta interactions. -/
theorem public_maximal (sound : SourceWindowExtension.Sound q) (v : Observers) (rem : Paired)
    (run : MaximalRun (RefStep (SourceWindowExtension.reference q v rem)) (refInit placement source) out) :
    ∃ r, out = some (27,r) ∧ ErasedOmegaPlacements.tally (r.past.map Frame.action) = ⟨27,4,2,3⟩ ∧
      ∀ w, AmbientCopySpec.reference.denotes r w ↔ idTerm = w := by
  have equivalent := fun {k r} => FinitePublicCoverage.steps_iff (k := k) (r := r) sound closed (covers q v) rem
  cases run with
  | finite pre stop =>
    exact ErasedOmegaPlacements.native_maximal inside (.finite (equivalent.mpr pre)
      ((ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp stop)))
  | infinite forever =>
    obtain ⟨_,long⟩ := forever.prefixOfLength 28
    have b := NativeDriverBound.prefix_le_halt closed path.steps stopped (equivalent.mpr long)
    rw [length_eq] at b
    omega

/-- On every completed public schedule, the scripts explaining all its
    contacts are precisely the legal scripts that contract inside Ω first. -/
theorem public_history_iff (sound : SourceWindowExtension.Sound q) (v : Observers) (rem : Paired)
    (tr : Trace (RefFire (SourceWindowExtension.reference q v rem)) fs (refInit placement source) r)
    (stop : Terminal (RefStep (SourceWindowExtension.reference q v rem)) r) (xs : List Source.Addr) :
    (∀ c ∈ TraceSourceJoin.contacts [] fs, c.seen xs) ↔
      (∃ u, FiniteSourceHistory.run (FiniteSourceHistory.initial source) xs = some u) ∧
      ∃ tail, xs = [.arg] :: tail := by
  have other := (FinitePublicCoverage.trace_iff sound closed (covers q v) (.nil (s := refInit placement source)) rem).mpr tr
  have nativeStop := (ref_terminal_iff compareRequests r).mpr ((ref_terminal_iff _ _).mp stop)
  have perm := ProducerScheduleCoverage.complete_keys closed path stopped other nativeStop
  have sameSeen (c : Contact) (hc : c ∈ pairs) (d : Contact) (hd : d ∈ TraceSourceJoin.contacts [] fs)
      (keyEq : ProducerScheduleCoverage.name c = ProducerScheduleCoverage.name d) : c.seen xs ↔ d.seen xs := by
    obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp (named c hc)
    have same : ProducerBindingTransport.Same c.state c.positive c.negative d.state d.positive d.negative :=
      ⟨k,found,keyEq.symm.trans found⟩
    obtain ⟨_,cp⟩ := TraceSourceJoin.reached (.nil (s := refInit placement source)) path c hc
    obtain ⟨_,dp⟩ := TraceSourceJoin.reached (.nil (s := refInit placement source)) other d hd
    have base := (RefState.initialNet_steps cp).trans (RefState.initialNet_steps dp).symm
    have left := TraceContactCommit.realized path c hc
    have right := TraceContactCommit.realized other d hd
    obtain ⟨_,rows⟩ := (TraceBindingTables.identifies_iff (RefState.source_of_steps closed cp)).mpr (seen c hc)
    obtain ⟨bit,_⟩ := ProducerBindingTransport.transport closed dp base left.1 right.1 same rows
    rw [TraceBindingTables.seen_iff (RefState.source_of_steps closed cp),TraceBindingTables.seen_iff (RefState.source_of_steps closed dp)]
    simp only [ProducerBindingTransport.saved_iff base left.1 right.1 same,bit.symm.trans right.2]
  rw [← history_iff xs]
  constructor
  · intro all c hc
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem hc))
    exact (sameSeen c hc d hd eq.symm).mpr (all d hd)
  · intro all d hd
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_map_of_mem hd))
    exact (sameSeen c hc d hd eq).mp (all c hc)

end S8S10.PortOrigin.ErasedOmegaAllOrders
