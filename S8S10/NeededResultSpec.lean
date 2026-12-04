import S8S10.CertifiedBookkeepingSpec
import S8S10.LampingNeededCertificate

namespace S8S10.PortOrigin.NeededResultSpec

open Lamping
open LampingProjection (encode index_scoped LampingResult)
open SourceReportSchedules (Reports reader completion)
open ReachableSourceReference (Represents closedInputs)
open TerminalReportTables (Decisions)
open CertifiedBookkeepingSpec (Measured)

/-- Read exactly the result of the pinned upstream evaluator. Its internal
    scheduling choices do not appear in the S8S10 transition relation. -/
abbrev result {t : Term} (ct : t.Closed) (h : Lambda.HasNF (encode t)) :=
  (AG.Readback.normalizeNeededGraph (encode t) ((index_scoped t 0).mpr ct) h).val.term

theorem realizes {t : Term} (ct : t.Closed) (h : Lambda.HasNF (encode t)) :
    ∃ v, result ct h = encode v ∧ t.NormalFormOf v := by
  let st := (AG.Readback.normalizeNeededGraph (encode t) ((index_scoped t 0).mpr ct) h).val
  obtain ⟨normal,_,_,_,_,tr,_⟩ := AG.Readback.normalizeNeededGraph_spec _ ((index_scoped t 0).mpr ct) h
  obtain ⟨_,_,u,_,_,_,_,red,matching,_⟩ := LampingProjection.project ct st.graph.graph tr
  have rd : result ct h = encode u.erase :=
    st.graph.readback_eq_of_matches _ st.invariant.readbackDomain matching
  exact ⟨_,rd,red,(LampingProjection.betaNF_encode _).mp (rd ▸ normal)⟩

theorem graph_result_iff {t v : Term} (ct : t.Closed) :
    LampingResult t v ↔ ∃ h : Lambda.HasNF (encode t), result ct h = encode v := by
  rw [LampingProjection.lampingResult_iff ct]
  constructor
  · intro nf
    let h : Lambda.HasNF (encode t) := ⟨_,LampingProjection.encode_reduces nf.1,(LampingProjection.betaNF_encode _).mpr nf.2⟩
    obtain ⟨w,rd,wf⟩ := realizes ct h
    exact ⟨h,wf.unique nf ▸ rd⟩
  · rintro ⟨h,rd⟩
    obtain ⟨w,rw_,wf⟩ := realizes ct h
    exact LampingProjection.encode_injective (rw_.symm.trans rd) ▸ wf

/-- Soundness supplies normalizability as a consequence of a native halt.
    Completeness asks for a native halt only on the conservative placement. -/
structure Reference (D : Reports) (obs : ReferenceObservation) : Prop where
  coverage : SourceDecisionView.Covered (reader D) closedInputs
  agreement : NamedFanAgreement.Reconciles D closedInputs
  sound : ∀ {A t fs z} (ct : t.Closed), Decisions D A t fs z →
    ∃ (h : Lambda.HasNF (encode t)) (v : Term), obs.denotes z v ∧ result ct h = encode v
  frozen : ∀ {t}, t.Closed → Lambda.HasNF (encode t) → ∃ fs z, Decisions D allLAPP t fs z

theorem reference_iff : CertifiedBookkeepingSpec.Reference D obs ↔ Reference D obs := by
  constructor
  · intro h
    refine ⟨h.coverage,h.agreement,fun ct cert => ?_,fun ct has => ?_⟩
    · obtain ⟨v,read,gr⟩ := h.sound ct cert
      obtain ⟨has,eq⟩ := (graph_result_iff ct).mp gr
      exact ⟨has,v,read,eq⟩
    · obtain ⟨_,eq,_⟩ := realizes ct has
      exact h.frozen ct ((graph_result_iff ct).mpr ⟨has,eq⟩)
  · intro h
    refine ⟨h.coverage,h.agreement,fun ct cert => ?_,fun ct gr => ?_⟩
    · obtain ⟨has,v,read,eq⟩ := h.sound ct cert
      exact ⟨v,read,(graph_result_iff ct).mpr ⟨has,eq⟩⟩
    · obtain ⟨has,_⟩ := (graph_result_iff ct).mp gr
      exact h.frozen ct has

/-- This applies to any functional reference observation, including one
    which consults residual bookkeeping when interpreting the root. -/
theorem terminal_binders (h : Reference D obs) {t : Term} (ct : t.Closed)
    (cert : Decisions D A t fs z) :
    ∃ (has : Lambda.HasNF (encode t)) (v : Term), obs.denotes z v ∧
      ∀ p b, LampingProjection.AccessBinds (LampingNeededCertificate.target ct has).net (.inl ()) p b
        ↔ Source.binderAt v p = some b := by
  obtain ⟨has,v,read,rd⟩ := h.sound ct cert
  have nf := (LampingProjection.lampingResult_iff ct).mp ((graph_result_iff ct).mpr ⟨has,rd⟩)
  exact ⟨has,v,read,fun _ _ => LampingProjection.accessBinds_iff _ _ (LampingNeededCertificate.matches_nf ct has nf)⟩

theorem specification_iff (D : Reports) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, Represents (reader D) closedInputs o ∧ MeetsSpec (SourceTableReference.paired (reader D)) o B I phys F obs) ↔
      Reference D obs ∧ PhysicalAddressReadback.Structural (completion D) B I ∧ Measured D B phys F := by
  rw [CertifiedBookkeepingSpec.specification_iff, reference_iff]

/-- Any actual whole-net halt, at any placement, determines the same
    upstream value. Normalizability is obtained from this halt. -/
theorem physical_halt {B : Implementation L M} {phys : Observer L M} {end_ : Live B}
    (spec : MeetsSpec meaning o B I phys F obs) {t : Term} (ct : t.Closed)
    (tr : Schedule.Trace (LiveFire B) cs (start B A t ct) end_)
    (halt : Schedule.Terminal (RunStep B) end_) :
    ∃ has : Lambda.HasNF (encode t), ∀ v, phys end_.val v ↔ encode v = result ct has := by
  obtain ⟨base,_,sim,_⟩ := spec
  obtain ⟨⟨w,read⟩,sound⟩ := completed_sound base sim ct tr halt
  have nf := sound w read
  obtain ⟨has,rd⟩ := (graph_result_iff ct).mp ((LampingProjection.lampingResult_iff ct).mpr nf)
  refine ⟨has,fun v => ⟨fun seen => ?_,fun eq => ?_⟩⟩
  · exact ((sound v seen).unique nf) ▸ rd.symm
  · exact (LampingProjection.encode_injective (eq.trans rd)).symm ▸ read

end S8S10.PortOrigin.NeededResultSpec
