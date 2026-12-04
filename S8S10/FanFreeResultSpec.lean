import S8S10.IdentityOperandTransport
import S8S10.SourceTableDriverCriterion

namespace S8S10.FanFreeResultSpec

open IdentityOperandTransport (FanFreeResult)
open PortOrigin
open PortOrigin.FrontCopyMachine (implementation)
open PortOrigin.FrontCopyFanHistory (compareRequests)
open Schedule (Trace Steps MaximalRun Terminal)

private theorem no_choice (ct : t.Closed) (cert : FanFreeResult (graphOf (compileRoot A t)) v n)
    (prior : Trace (RefFire o) fs (refInit A t) r) (edge : RefFire o' r f u) :
    ∀ b, f.action.pairing ≠ some b := by
  intro b chosen
  exact (cert.no_exposed (compileRoot_wellFormed A t ct) prior).2 _ _ (SourcePrefixReplay.fan_active edge chosen)

/-- The strict reader and any native oracle admit the very same frame
    sequences. At each prefix the fixed witness rules out an enabled fan. -/
theorem strict_iff (ct : t.Closed) (cert : FanFreeResult (graphOf (compileRoot A t)) v n)
    (R : SourceTableSemantics.Reader) (o : Oracle) :
    Trace (SourceTableSemantics.Fires R t) fs (refInit A t) r ↔ Trace (RefFire o) fs (refInit A t) r := by
  have both {s z : RefState} {js : List Frame} (pre : Trace (RefFire o) js (refInit A t) s) (gs : List Frame) :
      Trace (SourceTableSemantics.Fires R t) gs s z ↔ Trace (RefFire o) gs s z := by
    induction gs generalizing s js with
    | nil => constructor <;> intro h <;> cases h <;> exact .nil
    | cons f rest ih =>
      constructor
      · intro h
        cases h with
        | cons step tail =>
          obtain ⟨b,edge⟩ := step.1
          have native := SourcePrefixReplay.switch_step (other := o) edge
            (fun c hc => (no_choice ct cert pre edge c hc).elim)
          exact .cons native ((ih (pre.append (.cons native .nil))).mp tail)
      · intro h
        cases h with
        | cons edge tail =>
          exact .cons (SourceTableSemantics.of_justified edge (fun b hb => (no_choice ct cert pre edge b hb).elim))
            ((ih (pre.append (.cons edge .nil))).mpr tail)
  exact both .nil fs

theorem covered (ct : t.Closed) (cert : FanFreeResult (graphOf (compileRoot A t)) v n)
    (R : SourceTableSemantics.Reader) : SourceTableReference.Covered R A t := by
  intro fs r p q path contact
  have pre := (strict_iff ct cert R compareRequests).mp path
  exact ((cert.no_exposed (compileRoot_wellFormed A t ct) pre).2 p q contact).elim

/-- The terminal physical graph, the native result, and the exact paid
    work are independent of the scheduler. The readback here is ordinary
    de Bruijn syntax, so the retained observer has the same unique value. -/
theorem all_schedules (ct : t.Closed) (cert : FanFreeResult (graphOf (compileRoot A t)) v n) :
    ∃ h, Steps (RunStep implementation) n (start implementation A t ct) h ∧
      Terminal (RunStep implementation) h ∧ GraphReadsRoot (Graph.mapLabels GroupedRequestMachine.eraseTag h.val) v ∧
      (∀ w, AmbientCopySpec.physical h.val w ↔ w = v) ∧
      (∀ out, MaximalRun (RunStep implementation) (start implementation A t ct) out → out = some (n,h)) ∧
      ∀ {cs z}, Trace (LiveFire implementation) cs (start implementation A t ct) z →
        Terminal (RunStep implementation) z → Cost.work (managerCount (implementation.initial A t)) cs = n := by
  have wf := compileRoot_wellFormed A t ct
  obtain ⟨fs,r,tr,stop,plain,len,read⟩ := cert.realize (r := refInit A t) wf
  have same := FixedReference.switch_trace tr plain compareRequests
  have native : Steps (RefStep compareRequests) n (refInit A t) r := len ▸ same.steps
  have halt := (ref_terminal_iff compareRequests r).mpr ((ref_terminal_iff _ _).mp stop)
  let sim := FrontCopyFanRefinement.refinement
  obtain ⟨h,path,rel⟩ := sim.replay_length FrontCopyMachine.commit_visible (sim.initial A t ct) native
  have ended := sim.coupled_halt FrontCopyMachine.commit_visible rel halt
  have graph : graphOf (FrontCopyReplay.decode r) = h.val := rel.1.2
  have observed : GraphReadsRoot (Graph.mapLabels GroupedRequestMachine.eraseTag h.val) v := by
    rw [←graph]
    change GraphReadsRoot (graphOf (GroupedRequestMachine.erase (FrontCopyReplay.decode r))) v
    rw [show GroupedRequestMachine.erase (FrontCopyReplay.decode r) = r.net from GroupedRequestMachine.erase_decorate ..]
    exact read
  exact ⟨h,path,ended,observed,fun w => (RetainedRoot.ordinary observed).trans eq_comm,
    fun _ run => Schedule.maximalOutcome sim.diamond path ended run,
    fun actual term => FrontCopyFanRefinement.work_eq_reference ct native halt actual term⟩

/-- A source reduction to the observed normal form supplies the additional
    certificate connecting the implementation result to lambda calculus. -/
theorem driver_sound (ct : t.Closed) (cert : FanFreeResult (graphOf (compileRoot A t)) v n)
    (source : t.NormalFormOf v) : SourceTableDriverCriterion.DriverSound A t := by
  intro k r finished
  obtain ⟨⟨m,_,path⟩,halt⟩ := ReferenceDriver.sound finished
  obtain ⟨z,_,same,_,_,read⟩ := cert.maximal (compileRoot_wellFormed A t ct) (.finite path halt)
  have last : r = z := (Prod.mk.inj (Option.some.inj same)).2
  have seen := (AmbientCopySpec.of_ordinary (r := r) (last ▸ read)).mpr rfl
  exact ⟨v,(AmbientResultCertificate.exists_verify_iff ct path).mpr ⟨halt,seen,source⟩⟩

end S8S10.FanFreeResultSpec
