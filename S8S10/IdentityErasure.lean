import S8S10.ErasureDescent
import S8S10.SourceTableSemantics
import S8S10.FrontCopyPrefixRead
import S8S10.AmbientResultCertificate

namespace S8S10.PortOrigin.IdentityErasure

open Schedule (Trace Steps Terminal MaximalRun)
open ErasureRegion (OnlyErasing)
open HistoryOracle (LiveFan)
open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (implementation)
open ReferenceExamples (idTerm)

structure AtRoot (g : Net Tag) (n : Nat) : Prop where
  lam : (n,.lam) ∈ g.nodes
  output : g.HasWire (.pin 0) (.port n 0)
  body : g.HasWire (.port n 2) (.port n 1)

theorem AtRoot.read (root : AtRoot g n) (wf : g.WellFormed nativeSignature boundary) :
    ReadsRoot g idTerm := by
  let reg := FanNativeWires.Regular.of_wellFormed wf
  apply ReadbackSockets.lam reg root.output root.lam
  apply ReadbackSockets.var (k := ⟨0,by simp⟩) reg root.body root.lam
  exact List.finIdxOf?_eq_some_iff.mpr ⟨rfl,by simp⟩

/-- The rooted LAM principal meets an interface pin. No active pair can
    consume this LAM, and its internal variable wire remains in the frame. -/
theorem AtRoot.preserve (root : AtRoot r.net n) (wf : r.net.WellFormed nativeSignature boundary)
    (step : RefFire o r f u) : AtRoot u.net n := by
  cases step with
  | @fire i j a b rhs live _ =>
    have unique := ContractWirePath.ends_unique wf
    have ip : n ≠ i := by
      rintro rfl
      cases unique_mate unique root.output.symm live.2.2.2.2.2
    have ineg : n ≠ j := by
      rintro rfl
      cases unique_mate unique root.output.symm live.2.2.2.2.2.symm
    have away (s : Nat) : (Endpoint.port n s).away i j := ⟨ip,ineg⟩
    refine ⟨contract_retains_node root.lam ip ineg,?_,?_⟩
    · exact root.output.elim (fun w => .inl (contract_retains_wire w trivial (away 0)))
        (fun w => .inr (contract_retains_wire w (away 0) trivial))
    · exact root.body.elim (fun w => .inl (contract_retains_wire w (away 2) (away 1)))
        (fun w => .inr (contract_retains_wire w (away 1) (away 2)))

private theorem no_pairing (step : RefFire o r f u) (only : OnlyErasing r.net) : f.action.pairing = none := by
  cases step with
  | fire live _ =>
    rcases only _ _ _ _ live with rfl | rfl <;> simp [frameOf,actionOf]

theorem finite (root : AtRoot r.net n) (wf : r.net.WellFormed nativeSignature boundary)
    (only : OnlyErasing r.net) (tr : Trace (RefFire o) fs r u) :
    AtRoot u.net n ∧ OnlyErasing u.net ∧ (∀ p q, ¬ LiveFan u p q) ∧
      (∀ f ∈ fs, f.action.pairing = none) ∧ u.net.wires.length + fs.length = r.net.wires.length := by
  have keep : AtRoot u.net n ∧ OnlyErasing u.net ∧ ∀ f ∈ fs, f.action.pairing = none := by
    induction tr with
    | nil => exact ⟨root,only,by simp⟩
    | cons one _ ih =>
      obtain ⟨last,only',tail⟩ := ih (root.preserve wf one) (one.wellFormed wf) (ErasureRegion.preserve wf only one)
      exact ⟨last,only',by simpa [no_pairing one only] using tail⟩
  exact ⟨keep.1,keep.2.1,(fun _ _ pair => by rcases keep.2.1 _ _ _ _ pair with h|h <;> cases h),
    keep.2.2,ErasureRegion.wire_balance wf only tr.steps⟩

/-- Any strict reader accepts this suffix, including the empty reader. -/
theorem strict (wf : r.net.WellFormed nativeSignature boundary) (only : OnlyErasing r.net)
    (tr : Trace (RefFire o) fs r u) : Trace (SourceTableSemantics.Fires R t) fs r u := by
  induction tr with
  | nil => exact .nil
  | cons one _ ih =>
    exact .cons (SourceTableSemantics.of_justified one fun b h => by rw [no_pairing one only] at h; contradiction)
      (ih (one.wellFormed wf) (ErasureRegion.preserve wf only one))

theorem physical_prefix (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (only : OnlyErasing r.net) (root : AtRoot r.net n)
    (actual : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode r)) target) :
    AmbientCopySpec.physical target idTerm ∧
      ∃ fs u, Trace (RefFire compareRequests) fs r u ∧ cs = fs.map GroupedReferenceProjection.charge ∧
        (∀ f ∈ fs, f.action.pairing = none) ∧ u.net.wires.length + cs.length = r.net.wires.length := by
  obtain ⟨fs,u,path,paid,graph,_,_⟩ := FrontCopyPrefixRead.lift ct pre actual
  have wf := reference_compiled_wellFormed ct pre
  obtain ⟨kept,_,_,off,balance⟩ := finite root wf only path
  have obs := (AmbientCopySpec.of_ordinary (r := u) (kept.read (reference_wellFormed path.steps wf))).mpr rfl
  exact ⟨graph ▸ obs,fs,u,path,paid,off,by simpa [paid] using balance⟩

abbrev discard (t : Term) : Term := .app (.lam idTerm) t

theorem source_normal (t : Term) : (discard t).NormalFormOf idTerm :=
  ⟨.step (.contract _ _) (.refl _),rfl⟩

/-- From one reached cleanup region, all physical schedules from the original
    input finish with I. The cost compares an arbitrary completed physical
    schedule with the supplied prefix followed by the eraser-only driver. -/
theorem complete (ct : (discard t).Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A (discard t)) r)
    (only : OnlyErasing r.net) (root : AtRoot r.net n) :
    (discard t).NormalFormOf idTerm ∧
    ∃ m u, Steps (RefStep compareRequests) m r u ∧ Terminal (RefStep compareRequests) u ∧
      u.net.wires.length + m = r.net.wires.length ∧
      (∃ l h, Steps (RunStep implementation) l (start implementation A (discard t) ct) h ∧
        Terminal (RunStep implementation) h ∧ AmbientCopySpec.physical h.val idTerm ∧
        ∀ out, MaximalRun (RunStep implementation) (start implementation A (discard t) ct) out → out = some (l,h)) ∧
      ∀ {cs h}, Trace (LiveFire implementation) cs (start implementation A (discard t) ct) h →
        Terminal (RunStep implementation) h →
        Cost.work (managerCount (implementation.initial A (discard t))) cs = k + m := by
  have wf := reference_compiled_wellFormed ct pre
  obtain ⟨⟨u,done_⟩,_⟩ := ErasureRegion.terminates wf only compareRequests
  obtain ⟨⟨m,_,steps⟩,halt⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,suffix,len⟩ := steps.labels
  obtain ⟨before,start,length⟩ := pre.labels
  have full : Steps (RefStep compareRequests) (k + m) (refInit A (discard t)) u := by
    simpa [length,len] using (start.append suffix).steps
  obtain ⟨kept,_,_,_,balance⟩ := finite root wf only suffix
  have obs := (AmbientCopySpec.of_ordinary (r := u) (kept.read (reference_wellFormed steps wf))).mpr rfl
  exact ⟨source_normal t,m,u,steps,halt,len ▸ balance,
    schedules_of_reference (FrontCopyObserverSpec.refinement AmbientCopySpec.agreement) ct full halt obs,
    fun physical stop => FrontCopyFanRefinement.work_eq_reference ct full halt physical stop⟩

end S8S10.PortOrigin.IdentityErasure
