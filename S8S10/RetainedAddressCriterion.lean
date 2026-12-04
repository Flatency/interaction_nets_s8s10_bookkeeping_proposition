import S8S10.CompleteObservationLimits
import S8S10.LampingPublicCriterion
import S8S10.StableFiniteReference

namespace S8S10.PortOrigin.RetainedAddressCriterion

open AddressReadback (Query Fits)
open AddressLampingPaths (Certificate certificate_iff)
open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract)
open LampingProjection (encode LampingResult lampingResult_iff)
open LampingPublicCriterion (TerminalGraph retained accepted normalHalts separates)
open VisibleTerminalReference (Halt Reading)
open ReachableSourceReference (closedInputs ExpansionClosed)
open LampingReportAgreement (StableBindings)

/-- Each query receives the visible terminal value and a syntax address. -/
def Certifies (D : Reports) (expose : TerminalGraph → V) (decode : V → Query) : Prop :=
  ∀ h : Halt, accepted D h → Certificate h.term (decode (expose (retained h.last)))

/-- Turn a partial root read into constructor and de Bruijn index queries. -/
def rootQuery (result : Option Term) : Query := fun p => do
  let v ← result
  let node ← Lamping.Lambda.subtermAt (encode v) p
  return Lamping.AG.syntaxShape node

theorem root_fits (v : Term) : Fits (rootQuery (some v)) [] v :=
  (AddressReadback.fits_iff ..).mpr fun p node found => by simp [rootQuery,found]

/-- The same decoder serves every accepted halt, across source terms and placements.
    The existence proof chooses a result for each visible value attained at a halt. -/
theorem terminal_iff (D : Reports) (expose : TerminalGraph → V) :
    (∃ decode : V → Query, Certifies D expose decode) ↔ normalHalts D ∧ separates D expose := by
  classical
  constructor
  · rintro ⟨decode,cert⟩
    have output (h : Halt) (ok : accepted D h) := (certificate_iff h.closed).mp (cert h ok)
    refine ⟨fun h ok => (output h ok).imp (fun _ hit => (lampingResult_iff h.closed).mpr hit.2),?_⟩
    intro h j ah aj same v w hv hw
    obtain ⟨x,fx,nx⟩ := output h ah
    obtain ⟨y,fy,ny⟩ := output j aj
    rw [same] at fx
    exact (((lampingResult_iff h.closed).mp hv).unique nx).trans
      ((AddressReadback.unique fx fy).trans (ny.unique ((lampingResult_iff j.closed).mp hw)))
  · rintro ⟨normal,sep⟩
    let occurs (x : V) (v : Term) : Prop :=
      ∃ h : Halt, accepted D h ∧ expose (retained h.last) = x ∧ LampingResult h.term v
    let value (x : V) := if witnessed : ∃ v, occurs x v then some witnessed.choose else none
    refine ⟨fun x => rootQuery (value x),?_⟩
    intro h ok
    obtain ⟨v,hv⟩ := normal h ok
    have witnessed : ∃ w, occurs (expose (retained h.last)) w := ⟨v,h,ok,rfl,hv⟩
    obtain ⟨j,aj,same,result⟩ := witnessed.choose_spec
    have eq := sep j h aj ok same result hv
    apply (certificate_iff h.closed).mpr
    exact ⟨v,by simpa only [value,dif_pos witnessed,eq] using root_fits v,(lampingResult_iff h.closed).mp hv⟩

/-- Independent choices of decoders at finite source-report depths suffice.
    Two accepted halts can be compared at the larger of their witness depths. -/
theorem finite_depth_iff (D : Reports) (expose : TerminalGraph → V) :
    (∀ n, ∃ decode : V → Query, Certifies (FiniteSourceReportDepth.bounded D n) expose decode) ↔
      ∃ decode : V → Query, Certifies D expose decode := by
  constructor
  · intro stages
    have atDepth (n : Nat) := (terminal_iff _ expose).mp (stages n)
    apply (terminal_iff D expose).mpr
    constructor
    · intro h ok
      obtain ⟨n,path⟩ := FiniteSourceReportDepth.trace_iff.mp ok
      exact (atDepth n).1 h path
    · intro h j ah aj same v w hv hw
      obtain ⟨n,hn⟩ := FiniteSourceReportDepth.trace_iff.mp ah
      obtain ⟨m,jm⟩ := FiniteSourceReportDepth.trace_iff.mp aj
      exact (atDepth (max n m)).2 h j (FiniteSourceReportDepth.trace_mono (Nat.le_max_left ..) hn)
        (FiniteSourceReportDepth.trace_mono (Nat.le_max_right ..) jm) same hv hw
  · rintro ⟨decode,cert⟩ n
    exact ⟨decode,fun h ok => cert h (FiniteSourceReportDepth.forget ok)⟩

def reading (decode : V → Query) : Reading V :=
  ⟨fun x v => Fits (decode x) [] v,fun lhs rhs => AddressReadback.unique lhs rhs⟩

/-- For a fixed decoder the per-halt graph certificate can also be supplied as
    a finite set of stable observations after every upstream graph prefix. -/
theorem rows_iff (D : Reports) (expose : TerminalGraph → V) (decode : V → Query) :
    Certifies D expose decode ↔
      StableFiniteReference.TerminalRows D ((reading decode).observe (expose ∘ retained)) := by
  constructor
  · intro cert A t fs z ct halt
    let h : Halt := ⟨t,A,fs,z,ct,FiniteNativeReplay.forgetReader halt.1,halt.2⟩
    obtain ⟨v,fit,nf⟩ := (certificate_iff ct).mp (cert h halt.1)
    exact ⟨v,fit,(StableFiniteReference.normalForm_iff ct v).mp nf⟩
  · intro all h ok
    obtain ⟨v,fit,rows⟩ := all h.closed ⟨ok,h.stopped⟩
    exact (certificate_iff h.closed).mpr ⟨v,fit,(StableFiniteReference.normalForm_iff h.closed v).mpr rows⟩

/-- A supplied decoder is itself a public observer precisely when its
    certificates, the source bindings and conservative progress hold. -/
theorem fixed_contract_iff (D : Reports) (expose : TerminalGraph → V) (decode : V → Query) :
    Contract D ((reading decode).observe (expose ∘ retained)) ↔
      StableBindings (reader D) closedInputs ∧ Certifies D expose decode ∧ ExpansionClosed (reader D) := by
  rw [LampingReportAgreement.contract_iff,StableFiniteReference.terminal_iff,rows_iff]

/-- The unrestricted visible reading and a uniform address decoder have
    the same public acceptance conditions. -/
theorem contract_iff (D : Reports) (expose : TerminalGraph → V) :
    (∃ read : Reading V, Contract D (read.observe (expose ∘ retained))) ↔
      StableBindings (reader D) closedInputs ∧ (∃ decode : V → Query, Certifies D expose decode) ∧
        ExpansionClosed (reader D) := by
  rw [LampingPublicCriterion.contract_iff,terminal_iff]
  exact and_congr_right fun _ => and_assoc.symm

/-- The ordinary graph reader already supplies the certificate on closed
    beta-normal inputs, with one decoder for all placements and all reports. -/
theorem normal_input (D : Reports) (h : Halt) (ok : accepted D h) (norm : h.term.normal = true) :
    Certificate h.term (rootQuery (Readback.graphRoot? (Graph.mapLabels Cell.coreTag (retained h.last)))) := by
  rw [LampingPublicCriterion.retained_on_prefix h.closed ok,CompleteKeySpecification.decorated,TotalProducerPolicy.erase]
  obtain ⟨o,raw⟩ := FiniteNativeReplay.fixed ok
  have seen := (NormalInputReadback.terminal_iff h.closed norm raw.steps ((ref_terminal_iff o _).mpr h.stopped)).mpr rfl
  rw [(Readback.graphRoot_spec (graphOf h.last.net) h.term).mp seen]
  exact (certificate_iff h.closed).mpr ⟨h.term,root_fits _,.refl _,norm⟩

/-- Encode the left and right children of each named compiler fork in its
    request key. The two words name routes in the binder's binary fan tree. -/
private def forkSeed : CompiledSiteNames.Name → Option Lineage.Label
  | .site owner (.fork route) =>
    let cut : Source.Addr := route.map fun right => if right then .arg else .fn
    some (.fork ⟨⟨owner,[]⟩,⟨cut ++ [.fn],cut ++ [.arg]⟩⟩)
  | .site addr .syntax => some (.syntax ⟨addr,[]⟩)
  | _ => none

def forkQuery (fuel : Nat) (g : TerminalGraph) : Query :=
  rootQuery (CompleteLineageObservation.atFuel forkSeed g fuel)

open InterleavedErasureCollision (rowsEnd columnsEnd rowsNF columnsNF)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem interleaved_read (side : Bool) :
    CompleteLineageObservation.atFuel forkSeed (retained (if side then columnsEnd else rowsEnd)) 12 =
      some (if side then columnsNF else rowsNF) := by
  cases side <;> decide +kernel

/-- The same graph-only queries certify both sides of the bare-graph collision,
    where the disputed leaf has de Bruijn index one on the left and zero on the right. -/
theorem interleaved (side : Bool) :
    Certificate (if side then InterleavedErasureCollision.columns else InterleavedErasureCollision.rows)
      (forkQuery 12 (retained (if side then columnsEnd else rowsEnd))) := by
  have closed := LocalFanPatchReadCollision.closed side
  have nf : (LocalFanPatchReadCollision.term side).NormalFormOf (if side then columnsNF else rowsNF) := by
    cases side
    · exact InterleavedErasureCollision.sources.2.2.1
    · exact InterleavedErasureCollision.sources.2.2.2
  rw [forkQuery,interleaved_read]
  exact (certificate_iff closed).mpr ⟨_,root_fits _,nf⟩

theorem interleaved_separated : retained rowsEnd ≠ retained columnsEnd := by
  intro eq
  have readEq := congrArg (fun g => CompleteLineageObservation.atFuel forkSeed g 12) eq
  exact InterleavedErasureCollision.different_nf
    (Option.some.inj ((interleaved_read false).symm.trans (readEq.trans (interleaved_read true))))

open MultiUseReadbackExample (eager source finish nf closed normalizes)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem three_use_read : CompleteLineageObservation.atFuel forkSeed (retained finish) 12 = some nf := by
  decide +kernel

/-- The two splits of the three-use binder are distinguished at every accepted
    whole-net halt of this eager compilation, for every source report relation. -/
theorem three_use (D : Reports) (halt : CompleteKeySpecification.Halt D eager source fs z) :
    Certificate source (forkQuery 12 (retained z)) := by
  have one := CompleteObservationLimits.halt D
  have same := (OneTraceReference.from_one OneTraceReference.bare_stable closed one
    (CompleteObservationLimits.unambiguous D) halt).2.1
  have visible := (LampingPublicCriterion.retained_on_prefix closed halt.1).trans
    (same.trans (LampingPublicCriterion.retained_on_prefix closed one.1).symm)
  rw [visible,forkQuery,three_use_read]
  exact (certificate_iff closed).mpr ⟨nf,root_fits _,normalizes⟩

end S8S10.PortOrigin.RetainedAddressCriterion
