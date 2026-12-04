import S8S10.LampingContactAudit
import S8S10.OpenPlacementResult
import S8S10.LocalTerminalDriver

namespace S8S10.PortOrigin.LampingOpenContactAudit

open Lamping
open Source (openSource openPlace innerRedex Addr)
open LampingProjection (direction encode)
open LampingContactAudit (Legal checkTrace)
open LampingPrefixMeaning (Certified meaning)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace Terminal)
open OpenPlacementResult (closed finish)

private def cut := innerRedex.map direction
private def scripts := [[],[cut],[cut,cut]]

theorem legal : ∀ ps ∈ [[],[innerRedex.map direction],[innerRedex.map direction,innerRedex.map direction]],
    Legal openSource ps := by
  let init := FiniteSourceHistory.initial openSource
  let u := (FiniteSourceHistory.step init innerRedex).get (by decide)
  let v := (FiniteSourceHistory.step u innerRedex).get (by decide)
  have beta := LampingProjection.beta_at (show FiniteSourceHistory.step init innerRedex = some u from (Option.some_get _).symm)
  rw [FiniteSourceHistory.initial_erase] at beta
  have next := LampingProjection.beta_at (show FiniteSourceHistory.step u innerRedex = some v from (Option.some_get _).symm)
  let past := Lambda.ParallelHistory.single (Lambda.singleContraction beta)
  have whole : Lambda.CompleteDerivation past := .step (.nil _) (LampingProjection.initial_family beta)
  have fam : LampingProjection.familyAt (encode openSource) [cut] cut = some [cut] := by decide +kernel
  have last := LampingProjection.whole_of_familyAt past ⟨_,next.redex⟩ fam (Lambda.singleContraction next)
  intro ps mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_,.nil _,.nil _,rfl⟩
  · exact ⟨_,past,whole,rfl⟩
  · exact ⟨_,_,.step whole last,rfl⟩

def verified (A : Placement) := (finish A).any fun z => checkTrace openSource 4 scripts z.past.reverse

/-- The inner redex is (λx.x x)(λz.y); its function body is x x. -/
def coveredPlacement (A : Placement) := A innerRedex || !(A (innerRedex ++ [.fn,.body]))

private def missingAt (c : SourceHistoryJoin.Contact) := (ProducerBindingTransport.key c.state c.positive c.negative).any fun pair =>
  (LampingPrefixSearch.requests c.state.initialNet pair).isNone

private def missing (A : Placement) := (finish A).any fun z => (TraceSourceJoin.contacts [] z.past.reverse).any missingAt

private def supplemented (A : Placement) := (finish A).any fun z =>
  LampingContactAudit.checkTraceWith (LampingContactAudit.lookup openSource 4 scripts) z.past.reverse

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem placements_checked :
    (AffinePlacements.markings openSource).all (fun m => let A := AffinePlacements.place m
      if coveredPlacement A then verified A else missing A && supplemented A) = true := by decide +kernel

private theorem classification (A : Placement) :
    if coveredPlacement A then verified A = true else missing A = true ∧ supplemented A = true := by
  let paths := AffinePlacements.appPaths [] openSource
  let m := paths.filter A
  obtain ⟨mem,net⟩ := AffinePlacements.filtered_marking openSource A
  have done_ := List.all_eq_true.mp placements_checked m mem
  have path1 : innerRedex ∈ paths := by decide
  have path2 : innerRedex ++ [.fn,.body] ∈ paths := by decide
  have same : coveredPlacement (AffinePlacements.place m) = coveredPlacement A := by
    simp [coveredPlacement,AffinePlacements.place,m,path1,path2]
  have eq : refInit (AffinePlacements.place m) openSource = refInit A openSource := congrArg (fun g => RefState.mk g []) net
  have driver : finish (AffinePlacements.place m) = finish A := congrArg (ReferenceDriver.finish? compareRequests 40) eq
  cases h : coveredPlacement A <;> simpa [same,h,verified,missing,supplemented,driver] using done_

theorem coverage_of_verified (ok : verified A = true) (pre : Steps (RefStep compareRequests) k (refInit A openSource) r)
    (live : HistoryOracle.LiveFan r p n) : Certified openSource r p n (compareRequests r p n) := by
  obtain ⟨z,found,_⟩ := OpenPlacementResult.certificate A
  have passed : checkTrace openSource 4 scripts z.past.reverse = true := by simpa [verified,found] using ok
  exact LampingContactAudit.checkTrace_sound closed legal (LocalTerminalDriver.frames found) (ReferenceDriver.sound found).2 passed pre live

theorem traces_of_verified (ok : verified A = true) (h : Answers (meaning remaining) o) :
    Trace (RefFire o) fs (refInit A openSource) r ↔ Trace (RefFire compareRequests) fs (refInit A openSource) r :=
  (OracleTransport.AgreeOnRuns.trace_iff (LampingPrefixMeaning.answers_agree h) closed .nil).trans
    (LampingPrefixMeaning.covered_traces closed remaining (coverage_of_verified ok) .nil)

theorem missing_request (outside : coveredPlacement A = false) :
    ∃ k r p n pair, Steps (RefStep compareRequests) k (refInit A openSource) r ∧ HistoryOracle.LiveFan r p n ∧
      ProducerBindingTransport.key r p n = some pair ∧ LampingPrefixSearch.requests r.initialNet pair = none := by
  obtain ⟨z,found,_⟩ := OpenPlacementResult.certificate A
  have gap : missing A = true ∧ supplemented A = true := by simpa [outside] using classification A
  have miss : (TraceSourceJoin.contacts [] z.past.reverse).any missingAt = true := by
    simpa [missing,found] using gap.1
  obtain ⟨c,mem,off⟩ := List.any_eq_true.mp miss
  cases named : ProducerBindingTransport.key c.state c.positive c.negative with
  | none => simp [missingAt,named] at off
  | some pair =>
    have absent : LampingPrefixSearch.requests c.state.initialNet pair = none := by simpa [missingAt,named] using off
    have full := LocalTerminalDriver.frames found
    obtain ⟨k,pre⟩ := TraceSourceJoin.reached (.nil (s := refInit A openSource)) full c mem
    exact ⟨k,_,_,_,pair,pre,(TraceContactCommit.realized full c mem).1,named,absent⟩

theorem missing_table (outside : coveredPlacement A = false) :
    ∃ k r p n, Steps (RefStep compareRequests) k (refInit A openSource) r ∧ HistoryOracle.LiveFan r p n ∧
      ¬ ∃ xs, LampingPrefixMeaning.ReferenceTable openSource r p n xs := by
  obtain ⟨k,r,p,n,_,pre,live,named,absent⟩ := missing_request outside
  exact ⟨k,r,p,n,pre,live,LampingContactAudit.no_table_of_missing named absent⟩

/-- Positive evidence for each still-enabled pair on every placement of
    this term. When the decoder lacks a request, the four sockets must
    actually identify a single source cut and select a patch there. -/
theorem source_or_cut (pre : Steps (RefStep compareRequests) k (refInit A openSource) r)
    (live : HistoryOracle.LiveFan r p n) :
    Certified openSource r p n (compareRequests r p n) ∨ ∃ pair,
      ProducerBindingTransport.key r p n = some pair ∧ LampingPrefixSearch.requests r.initialNet pair = none ∧
        LampingCommonCut.query openSource r.initialNet pair = some (compareRequests r p n) := by
  cases h : coveredPlacement A with
  | true => exact .inl (coverage_of_verified (by simpa [h] using classification A) pre live)
  | false =>
    obtain ⟨z,found,_⟩ := OpenPlacementResult.certificate A
    have ok : missing A = true ∧ supplemented A = true := by simpa [h] using classification A
    have audit := ok.2
    simp only [supplemented,found,Option.any_some] at audit
    obtain ⟨pair,named,foundBit⟩ := LampingContactAudit.all_live closed (LocalTerminalDriver.frames found)
      (ReferenceDriver.sound found).2 audit pre live
    unfold LampingContactAudit.lookup at foundBit
    cases common : LampingContactAudit.common openSource r.initialNet pair with
    | none =>
      exact .inl (LampingContactAudit.search_sound legal rfl named (by simpa [common] using foundBit))
    | some bit =>
      have bitEq : bit = compareRequests r p n := by simpa [common] using foundBit
      subst bit
      unfold LampingContactAudit.common at common
      split at common
      · exact .inr ⟨_,named,Option.isNone_iff_eq_none.mp ‹_ = true›,common⟩
      · contradiction

theorem direct_coverage_iff (A : Placement) : coveredPlacement A = true ↔
    ∀ {k r p n}, Steps (RefStep compareRequests) k (refInit A openSource) r → HistoryOracle.LiveFan r p n →
      Certified openSource r p n (compareRequests r p n) := by
  constructor
  · intro h
    exact coverage_of_verified (by simpa [h] using classification A)
  · intro all
    cases h : coveredPlacement A with
    | true => rfl
    | false =>
      obtain ⟨_,_,_,_,pre,live,off⟩ := missing_table h
      obtain ⟨⟨xs,seen,_⟩,_⟩ := (LampingPrefixMeaning.certified_iff_reference closed).mp (all pre live)
      exact (off ⟨xs,seen⟩).elim

theorem counts : (AffinePlacements.markings openSource).length = 32 ∧
    ((AffinePlacements.markings openSource).filter (fun m => coveredPlacement (AffinePlacements.place m))).length = 24 := by decide

/-- All placements, including those whose APP return needs the common-cut lookup. -/
theorem traces (ans : Answers (meaning (LampingContactAudit.supplement remaining)) o) :
    Trace (RefFire o) fs (refInit A openSource) r ↔ Trace (RefFire compareRequests) fs (refInit A openSource) r := by
  cases h : coveredPlacement A with
  | true => exact traces_of_verified (by simpa [h] using classification A) ans
  | false =>
    obtain ⟨z,found,_⟩ := OpenPlacementResult.certificate A
    have done_ : missing A = true ∧ supplemented A = true := by simpa [h] using classification A
    have check := done_.2
    simp only [supplemented,found,Option.any_some] at check
    exact LampingContactAudit.combined_traces closed legal (LocalTerminalDriver.frames found) (ReferenceDriver.sound found).2 check ans

theorem maximal_read (A : Placement) (ans : Answers (meaning (LampingContactAudit.supplement remaining)) o) :
    ∃ k, 21 ≤ k ∧ k ≤ 40 ∧ (∃ u, Schedule.MaximalRun (RefStep o) (refInit A openSource) (some (k,u))) ∧
      ∀ {out}, Schedule.MaximalRun (RefStep o) (refInit A openSource) out →
        ∃ u, out = some (k,u) ∧ ∀ v, AmbientCopySpec.reference.denotes u v ↔ openSource.NormalFormOf v := by
  obtain ⟨z,found,lo,hi,_,verifiedRoot⟩ := OpenPlacementResult.certificate A
  have full := LocalTerminalDriver.frames found
  obtain ⟨rootProof,_⟩ := BinderNeighborSpec.verify_iff.mp verifiedRoot
  obtain ⟨stop,reads,nf⟩ := (AmbientResultCertificate.exists_verify_iff closed full.steps).mp ⟨_,_,rootProof⟩
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  have can := (traces ans).mpr full
  have ends := (ref_terminal_iff o _).mpr ((ref_terminal_iff compareRequests _).mp stop)
  refine ⟨z.past.reverse.length,by simpa using lo,by simpa using hi,⟨_,.finite can.steps ends⟩,?_⟩
  intro out run
  obtain ⟨u,result,agree⟩ := LampingContactAudit.maximal_of_traces sim (fun e => FrontCopyMachine.commit_visible e)
    closed (fun tr => (traces ans).mp tr) full.steps stop run
  refine ⟨u,result,fun v => (agree v).trans ?_⟩
  exact ⟨fun read => (AmbientCopySpec.reference.unique reads read) ▸ nf,fun other => nf.unique other ▸ reads⟩

end S8S10.PortOrigin.LampingOpenContactAudit
