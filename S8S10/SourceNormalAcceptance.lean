import S8S10.CofinalLampingStandard
import S8S10.NormalInputReadback
import S8S10.AffineSchedules
import S8S10.IntervalRoot

namespace S8S10.PortOrigin.SourceNormalAcceptance

open Schedule (Trace Steps MaximalRun Unlabelled)
open SourceTableSemantics (Fires)
open CompleteKeyReference (Reports reader)
open CompleteKeyDecisions (fixed)
open CompleteKeySpecification (Halt decorated seed)
open OneTraceReference (HasHalt)
open LampingProjection (encode)

theorem no_pair (ct : t.Closed) (input : t.Affine ∨ t.normal = true)
    (path : Steps (RefStep o) k (refInit A t) r) : ¬ HistoryOracle.LiveFan r p n := by
  intro live
  rcases input with aff | norm
  · obtain ⟨fs,tr,_⟩ := path.labels
    exact ((FanFree.trace (aff.fanFree A) tr).1 _ _ live.2.1).1 rfl
  · exact (ConservativeCopyBound.normal_node_tags ct norm path live.2.1).2.1 rfl

theorem agrees (D : Reports) (ct : t.Closed) (input : t.Affine ∨ t.normal = true) (o : Oracle) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (Fires (reader D) t) (RefFire o) := by
  intro k r pre f s
  constructor
  · rintro ⟨⟨_,edge⟩,_⟩
    exact SourcePrefixReplay.switch_step edge fun _ hit => (no_pair ct input pre (SourcePrefixReplay.fan_active edge hit)).elim
  · intro edge
    exact SourceTableSemantics.of_justified edge fun _ hit => (no_pair ct input pre (SourcePrefixReplay.fan_active edge hit)).elim

theorem sample_halt (D : Reports) (A : Placement) (ct : t.Closed) (input : t.Affine ∨ t.normal = true) :
    ∃ fs z, Halt D A t fs z ∧ fs.length ≤ 6 * (compileRoot A t).nodes.length := by
  let o := FixedReference.oracle false
  obtain ⟨r,found⟩ : ∃ r, ReferenceDriver.finish? o (6 * (compileRoot A t).nodes.length) (refInit A t) = some r :=
    input.elim (fun aff => AffineSchedules.halts ct aff A) (fun norm => ConservativeCopyBound.normal_finish ct norm A o)
  obtain ⟨⟨_,bound,path⟩,stop⟩ := ReferenceDriver.sound found
  obtain ⟨fs,tr,len⟩ := path.labels
  exact ⟨fs,r,⟨(SourceAllowedRuns.AgreesFrom.traces (agrees D ct input o) .nil).mpr tr,(ref_terminal_iff _ _).mp stop⟩,
    len.symm ▸ bound⟩

/-- A remaining no-halt obligation must concern a reducible, non-affine
    term even when D reports no choices anywhere. -/
theorem remaining (D : Reports) (A : Placement) (ct : t.Closed) (no : ¬ HasHalt D A t) :
    ¬ t.Affine ∧ ∃ u, t.Beta u := by
  have exclude (h : t.Affine ∨ t.normal = true) : False := by
    obtain ⟨fs,z,halt,_⟩ := sample_halt D A ct h
    exact no ⟨fs,z,halt⟩
  refine ⟨fun aff => exclude (.inl aff),?_⟩
  cases next : t.nextBeta with
  | none => exact (exclude (.inr ((Term.nextBeta_none_iff _).mp next))).elim
  | some u => exact ⟨u,Term.nextBeta_sound next⟩

/-- All closed source normal forms at every placement satisfy the root
    obligation for the interval observer, including arbitrary binder arity.
    No semantic choices, source search, or global coverage theorem for D. -/
theorem normal (D : Reports) (A : Placement) (ct : t.Closed) (norm : t.normal = true)
    [DecidableEq K] (afterMeeting : RefState → Nat → Option K) :
    ∃ n ≤ 6 * (compileRoot A t).nodes.length,
      ∀ {out}, MaximalRun (Unlabelled (Fires (reader D) t)) (refInit A t) out →
        ∃ r, out = some (n,r) ∧ (∀ w, (IntervalRoot.reference afterMeeting).denotes r w ↔ t = w) ∧
          ∃ has : Lamping.Lambda.HasNF (encode t), NeededResultSpec.result ct has = encode t := by
  obtain ⟨fs,z,halt,sz⟩ := sample_halt D A ct (.inr norm)
  have eq : SourceAllowedRuns.AgreesFrom (refInit A t) (Fires (reader D) t) (RefFire (fixed D A t)) :=
    agrees D ct (.inr norm) _
  have path := (SourceAllowedRuns.AgreesFrom.traces eq .nil).mp halt.1
  refine ⟨fs.length,sz,fun other => ?_⟩
  have raw := (SourceAllowedRuns.AgreesFrom.maximal eq).mp other
  obtain ⟨r,out,_,_⟩ := TotalProducerPolicy.all_schedules (g := compileRoot A t) (base := seed A t)
    (choose := CompleteKeyDecisions.choose D t (compileRoot A t)) (compileRoot_wellFormed A t ct)
    path.steps ((ref_terminal_iff _ _).mpr halt.2) raw
  rw [out] at raw
  cases raw with
  | finite pre stop =>
    have read := (NormalInputReadback.terminal_iff ct norm pre stop).mpr rfl
    exact ⟨r,out,fun _ => IntervalRoot.reference_of_plain read,
      (NeededResultSpec.graph_result_iff ct).mp ((LampingProjection.lampingResult_iff ct).mpr ⟨.refl _,norm⟩)⟩

end S8S10.PortOrigin.SourceNormalAcceptance
