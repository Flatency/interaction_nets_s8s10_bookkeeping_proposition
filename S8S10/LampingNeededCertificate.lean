import S8S10.LampingFrozenCompleteness

namespace S8S10.PortOrigin.LampingNeededCertificate

open Lamping
open LampingProjection (encode project index_scoped betaNF_encode)
open LampingTerminalPaths (Certificate Covers rootCursor referenceKeys)
open Schedule (Steps Terminal)

/-- Use the very graph returned by Flatency's evaluator as the target of
    native root observations. Its trace is internal to the specification. -/
abbrev target {t : Term} (closed : t.Closed) (has : Lambda.HasNF (encode t)) :=
  (AG.Readback.normalizeNeededGraph (encode t) ((index_scoped t 0).mpr closed) has).val.graph.graph

theorem matches_nf (closed : t.Closed) (has : Lambda.HasNF (encode t)) (nf : t.NormalFormOf v) :
    AG.Matches (target closed has).net (.inl ()) (encode v) := by
  let state := (AG.Readback.normalizeNeededGraph (encode t) ((index_scoped t 0).mpr closed) has).val
  obtain ⟨normal,_,_,_,_,trace,_⟩ :=
    AG.Readback.normalizeNeededGraph_spec (encode t) ((index_scoped t 0).mpr closed) has
  obtain ⟨_,_,u,_,_,_,_,reduces,matching,_⟩ := project closed state.graph.graph trace
  have read : state.term = encode u.erase :=
    state.graph.readback_eq_of_matches _ state.invariant.readbackDomain matching
  have other : t.NormalFormOf u.erase := ⟨reduces,(betaNF_encode _).mp (read ▸ normal)⟩
  exact other.unique nf ▸ matching

/-- Normalizability is witnessed inside this proposition. A native halt
    of a divergent source consequently cannot satisfy it vacuously. -/
def CoversNeeded {t : Term} {K : Type} [DecidableEq K] (closed : t.Closed)
    (net : Net Tag) (keys : Nat → Option K) : Prop :=
  ∃ has : Lambda.HasNF (encode t), Covers net keys (rootCursor K) (target closed has) (.inl ())

/-- Check the owner of a particular variable against the source result,
    including negative answers for a proposed wrong lambda. -/
theorem binds_iff [DecidableEq K] {keys : Nat → Option K} {t v : Term} (closed : t.Closed)
    (cover : CoversNeeded closed net keys) (nf : t.NormalFormOf v) (use owner : Source.Addr) :
    LampingTerminalPaths.Binds net keys (rootCursor K) use owner ↔ Source.binderAt v use = some owner := by
  obtain ⟨has,paths⟩ := cover
  have matching := matches_nf closed has nf
  exact (LampingTerminalPaths.binds_iff matching paths).trans (LampingProjection.accessBinds_iff _ _ matching)

/-- On any reachable native halt, arbitrary reachable Lamping witnesses may
    be replaced by the single upstream evaluator's output. -/
theorem certificate_iff [DecidableEq K] (keys : Nat → Option K) (closed : t.Closed)
    (pre : Steps (RefStep o) n (refInit A t) r) (halt : Terminal (RefStep o) r) :
    Certificate t r.net keys ↔ CoversNeeded closed r.net keys := by
  constructor
  · intro cert
    obtain ⟨v,k,read,nf⟩ := (LampingTerminalPaths.halt_iff keys closed pre halt).mp cert
    let has : Lambda.HasNF (encode t) := ⟨_,LampingProjection.encode_reduces nf.1,(betaNF_encode _).mpr nf.2⟩
    exact ⟨has,(LampingTerminalPaths.covers_iff_read (matches_nf closed has nf)).mpr ⟨k,read⟩⟩
  · rintro ⟨has,cover⟩
    obtain ⟨_,_,schemas,_,_,trace,_⟩ :=
      AG.Readback.normalizeNeededGraph_spec (encode t) ((index_scoped t 0).mpr closed) has
    exact ⟨target closed has,schemas,trace,cover⟩

/-- Equivalent reference contract for the keyed root observer. S8S10
    quantifies all native placements and all prefixes reaching a halt.
    The upstream needed schedule is used solely to specify the root paths. -/
theorem reference_iff (meaning : Paired) (o : Oracle) :
    ReferenceAdequate meaning o LineageRootObservation.observation ↔ Answers meaning o ∧
      (∀ {A t n r} (closed : t.Closed), Steps (RefStep o) n (refInit A t) r →
        Terminal (RefStep o) r → CoversNeeded closed r.net (referenceKeys r)) ∧
      LampingFrozenCompleteness.ExpansionClosed o := by
  rw [LampingFrozenCompleteness.referenceAdequate_iff]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · intro cert A t n r ct pre halt
    exact (certificate_iff _ ct pre halt).mp (cert ct pre halt)
  · intro cover A t n r ct pre halt
    exact (certificate_iff _ ct pre halt).mpr (cover ct pre halt)

end S8S10.PortOrigin.LampingNeededCertificate
