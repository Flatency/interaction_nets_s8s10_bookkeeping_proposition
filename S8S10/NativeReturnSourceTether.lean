import S8S10.NativeReturnWireBinding

namespace S8S10.PortOrigin.NativeReturnSourceTether

open Schedule (Trace)
open SourceTableSemantics (Fires)
open NativeInputForkBridge (Untouched)
open NativeRetainedFanNames (record)
open NativeLambdaReturnAncestry (copyAction appCopyAction)

private theorem mate_unique {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    (left : g.HasWire a b) (right : g.HasWire a c) : b = c := by
  simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true,decide_eq_true_eq] at wf
  exact unique_mate wf.1.1.2 left right

private theorem active (fire : RefFire o r f u) :
    ActiveAt nativeSignature r.net f.positiveId f.negativeId
      f.action.positive f.action.negative := by cases fire; assumption

/-- A principal connected to an auxiliary cannot be either participant in
an active pair, even if the owner of that auxiliary fires in this step. -/
theorem blocked_by_aux (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f u) (wire : r.net.HasWire (.port lam 1) (.port app 0)) :
    app ≠ f.positiveId ∧ app ≠ f.negativeId := by
  have pair := (active fire).2.2.2.2.2
  constructor
  · intro eq
    have same := mate_unique wf (eq ▸ wire.symm) pair
    have bad := (Endpoint.port.inj same).2
    contradiction
  · intro eq
    have same := mate_unique wf (eq ▸ wire.symm) pair.symm
    have bad := (Endpoint.port.inj same).2
    contradiction

/-- Preserve the compiled binder/function connection up to the first
consumption of its original lambda. APP survival is derived, not assumed. -/
theorem auxiliary_tether (wf : r.net.WellFormed nativeSignature [.neg])
    (run : Trace (RefFire o) fs r u)
    (wire : r.net.HasWire (.port lam 1) (.port app 0)) (kept : Untouched lam fs) :
    Untouched app fs ∧ u.net.HasWire (.port lam 1) (.port app 0) := by
  induction run with
  | nil => exact ⟨by simp [Untouched],wire⟩
  | @cons s f u fs v fire tail ih =>
    have la := kept _ (.head _)
    have aa := blocked_by_aux wf fire wire
    have next : u.net.HasWire (.port lam 1) (.port app 0) := by
      cases fire
      exact wire.elim (fun h => .inl (contract_retains_wire h la aa))
        (fun h => .inr (contract_retains_wire h aa la))
    obtain ⟨saved,last⟩ := ih (FixedReference.wellFormed wf fire) next
      (fun c mem => kept c (.tail _ mem))
    refine ⟨?_,last⟩
    intro c mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact aa
    · exact saved c mem

/-- Native lambda-copy sends the old binder auxiliary's external wire to
slot 2's principal. This is the actual contract wire model, not a new assumption. -/
theorem lambda_routes_binder (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f u) (copy : f.action = copyAction)
    (wire : r.net.HasWire (.port f.positiveId 1) (.port app 0)) :
    u.net.HasWire (.port (f.before.nextId + 2) 0) (.port app 0) := by
  have away := blocked_by_aux wf fire wire
  cases fire with
  | @fire p n a b rhs pair selected =>
    have tags := congrArg (fun ac : Action => (ac.positive,ac.negative)) copy
    change (a,b) = (Tag.lam,Tag.dupNeg) at tags
    cases tags
    change app ≠ p ∧ app ≠ n at away
    have rule : nativeRhs false .lam .dupNeg = some rhs := by
      simpa only [nativeRhs] using selected
    apply (FanNativeWires.wire_iff (FanNativeWires.Regular.of_wellFormed wf)
      pair (.inr rfl) rule _ _).mpr
    refine .inl ⟨.port p 1,.port app 0,wire,?_,?_⟩
    · simp [FanNativeWires.route,frameOf]
    · simpa only [frameOf] using (show FanNativeWires.route .lam p n r.net.nextId
        (.port app 0) = some (.port app 0) by simp [FanNativeWires.route,away.1,away.2])

/-- A sharply stated compiled-ancestor class: the original lambda binder
is wired directly to the original APP function, and the selected lambda-copy
still consumes that complete original lambda record. No runtime tether or
APP survival premise is required. -/
theorem compiled_cut (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (copy : f.action = copyAction)
    (wire : (compileRoot A source).HasWire (.port lam 1) (.port app 0))
    (original : record (refInit A source) lam .lam = some producer)
    (selected : record r f.positiveId .lam = some producer) :
    lam = f.positiveId ∧ Untouched app fs ∧
      app ≠ f.positiveId ∧ app ≠ f.negativeId ∧
      u.net.HasWire (.port (f.before.nextId + 2) 0) (.port app 0) := by
  obtain ⟨id,_,kept⟩ := NativeReturnOriginRecovery.record_survival_back closed
    (.nil : Trace (Fires R source) [] (refInit A source) (refInit A source)) pre original selected
  obtain ⟨o,run⟩ := FiniteNativeReplay.fixed pre
  obtain ⟨saved,last⟩ := auxiliary_tether (compileRoot_wellFormed A source closed) run wire kept
  rw [id] at last
  obtain ⟨bit,step⟩ := birth.1
  have wf := reference_compiled_wellFormed closed run.steps
  have away := blocked_by_aux wf step last
  exact ⟨id,saved,away.1,away.2,lambda_routes_binder wf step copy last⟩

/-- Any selected event consuming that original APP is strictly after this
lambda-copy in the common history. The order is an output, not a premise. -/
theorem app_after_lambda (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (copy : f.action = copyAction)
    (wire : (compileRoot A source).HasWire (.port lam 1) (.port app 0))
    (original : record (refInit A source) lam .lam = some producer)
    (selected : record r f.positiveId .lam = some producer)
    (event : c ∈ fs ++ f :: suffix) (passive : c.negativeId = app) : c ∈ suffix := by
  obtain ⟨_,saved,_,away,_⟩ := compiled_cut closed pre birth copy wire original selected
  rcases List.mem_append.mp event with earlier | rest
  · exact False.elim ((saved c earlier).2 passive.symm)
  · rcases List.mem_cons.mp rest with same | later
    · subst c
      exact False.elim (away passive.symm)
    · exact later

/-- When the APP occurrence is selected through the same original complete
producer, its physical identity also follows from the public prefix. This
version does not assume c.negativeId is the chosen compiler handle. -/
theorem original_app_after_lambda (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (copy : f.action = copyAction)
    (wire : (compileRoot A source).HasWire (.port lam 1) (.port app 0))
    (original : record (refInit A source) lam .lam = some producer)
    (selected : record r f.positiveId .lam = some producer)
    (appPre : Trace (Fires R source) cs (refInit A source) s)
    (originalApp : record (refInit A source) app .app = some appProducer)
    (selectedApp : record s c.negativeId .app = some appProducer)
    (event : c ∈ fs ++ f :: suffix) : c ∈ suffix := by
  obtain ⟨id,_,_⟩ := NativeReturnOriginRecovery.record_survival_back closed
    (.nil : Trace (Fires R source) [] (refInit A source) (refInit A source)) appPre originalApp selectedApp
  exact app_after_lambda closed pre birth copy wire original selected event id.symm

/-- The original passive APP record survives through the lambda-copy.
Its non-consumption is forced by the compiled auxiliary connection. -/
theorem original_app_at_birth (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (copy : f.action = copyAction)
    (wire : (compileRoot A source).HasWire (.port lam 1) (.port app 0))
    (original : record (refInit A source) lam .lam = some producer)
    (selected : record r f.positiveId .lam = some producer)
    (originalApp : record (refInit A source) app .app = some appProducer) :
    record u app .app = some appProducer := by
  obtain ⟨_,saved,hp,hn,_⟩ := compiled_cut closed pre birth copy wire original selected
  have noStep : Schedule.Steps (RefStep (fun _ _ _ => false)) 0 (refInit A source) (refInit A source) := .nil
  have vertex : CompleteMeetingKeys.vertex source (refInit A source) app .app = some appProducer := by
    simpa only [record,RefState.source_of_steps closed noStep,Option.bind_some] using originalApp
  have live := (CompleteMeetingKeys.resident closed noStep).mpr ⟨appProducer,vertex⟩
  obtain ⟨o,run⟩ := FiniteNativeReplay.fixed (pre.append (.cons birth .nil))
  have kept : Untouched app (fs ++ [f]) := by
    intro c mem
    rcases List.mem_append.mp mem with old | last
    · exact saved c old
    · cases List.mem_singleton.mp last
      exact ⟨hp,hn⟩
  exact (NativeInputForkBridge.survives run live kept).2.1.trans originalApp

/-- Compose compiled-ancestor routing with the previous parent theorem.
The only wire premise is in the original compiled source. Passive producer
reads replace both APP and binder-front non-consumption assumptions. -/
theorem parent_from_compiled (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (copy : f.action = copyAction)
    (wire : (compileRoot A source).HasWire (.port lam 1) (.port app 0))
    (original : record (refInit A source) lam .lam = some producer)
    (selected : record r f.positiveId .lam = some producer)
    (between : Trace (Fires R source) gs u s)
    (appBirth : Fires R source s c z) (appCopy : c.action = appCopyAction)
    (originalApp : record (refInit A source) app .app = some appProducer)
    (lastApp : record s c.negativeId .app = some appProducer)
    (movingRecord : record s c.positiveId .dupPos = some moving) :
    ∃ p n,
      record r f.positiveId .lam = some p ∧ record r f.negativeId .dupNeg = some n ∧
      moving = .output copyAction 2 p n ∧
      c.positiveId = f.before.nextId + 2 ∧ Untouched (f.before.nextId + 2) gs := by
  have tether := (compiled_cut closed pre birth copy wire original selected).2.2.2.2
  have firstApp := original_app_at_birth closed pre birth copy wire original selected originalApp
  exact NativeReturnWireBinding.parent_of_passive_record closed pre birth copy between appBirth appCopy
    tether firstApp lastApp movingRecord

end S8S10.PortOrigin.NativeReturnSourceTether
