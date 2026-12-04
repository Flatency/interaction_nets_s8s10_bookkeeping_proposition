import S8S10.AddressLampingPaths
import S8S10.LampingNeededCertificate

namespace S8S10.PortOrigin.LampingReferenceFactor

open Lamping
open LampingProjection (encode)
open Schedule (Steps Terminal)
open AddressLampingPaths (Covered Shape Normal)

/-- Keep the upstream boundary fixed for the entire source program. -/
abbrev input (t : Term) := (Lambda.Labelled.initLabels (encode t)).erase
abbrev GraphFor (t : Term) := AG.ActualNet (AG.Boundary (input t))
abbrev initial (t : Term) : GraphFor t := AG.ActualNet.initial (input t)
abbrev Relation := (A : Placement) → (t : Term) → RefState → GraphFor t → Prop
abbrev Reach (o : Oracle) (r s : RefState) := ∃ k, Steps (RefStep o) k r s

private theorem trans (a : Reach o r s) (b : Reach o s z) : Reach o r z := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  obtain ⟨_,x,_⟩ := x.labels
  obtain ⟨_,y,_⟩ := y.labels
  exact ⟨_,(x.append y).steps⟩

/-- A native step may perform no upstream event, or any finite number of them.
    The previous graph and native prefix must both be reachable. -/
def Forward (o : Oracle) (R : Relation) : Prop := ∀ {A t r s g}, t.Closed →
  Reach o (refInit A t) r → AG.GraphReachable (initial t) g → R A t r g → RefStep o r s →
  ∃ h, AG.GraphReachable g h ∧ R A t s h

/-- Extend the same upstream witness after any chosen coupled prefix. -/
theorem project_from (one : Forward o R) (ct : t.Closed) (path : Steps (RefStep o) n r s)
    (pre : Reach o (refInit A t) r) (fromStart : AG.GraphReachable (initial t) g) (rel : R A t r g) :
    ∃ h, AG.GraphReachable g h ∧ R A t s h := by
  induction path generalizing g with
  | nil => exact ⟨_,.refl _,rel⟩
  | cons step _ ih =>
    obtain ⟨h,actual,rh⟩ := one ct pre fromStart rel step
    obtain ⟨z,hz,rz⟩ := ih (trans pre ⟨1,.cons step .nil⟩) (fromStart.trans actual) rh
    exact ⟨z,actual.trans hz,rz⟩

/-- Each finite native prefix has a single upstream trace from the encoding. -/
theorem project (one : Forward o R) (ct : t.Closed) (start : R A t (refInit A t) (initial t))
    (native : Steps (RefStep o) k (refInit A t) r) :
    ∃ g, AG.GraphReachable (initial t) g ∧ R A t r g :=
  project_from one ct native ⟨0,.nil⟩ (.refl _) start

/-- Replay is required only on the conservative placement and only for
    upstream fragments that can still reach the needed evaluator's endpoint.
    A length-zero fragment accounts for boundary-fixing graph renaming.
    The native response to either kind of fragment may have length zero. -/
def Backward (o : Oracle) (R : Relation) : Prop := ∀ {t} (ct : t.Closed)
  (has : Lambda.HasNF (encode t)) {r g h ss}, Reach o (refInit allLAPP t) r →
  AG.GraphReachable (initial t) g → R allLAPP t r g → AG.GraphTrace g h ss → ss.length ≤ 1 →
  AG.GraphReachable h (LampingNeededCertificate.target ct has) →
  ∃ s, Reach o r s ∧ R allLAPP t s h

theorem replay_needed (one : Backward o R) (ct : t.Closed) (has : Lambda.HasNF (encode t))
    (start : R allLAPP t (refInit allLAPP t) (initial t)) :
    ∃ r, Reach o (refInit allLAPP t) r ∧ R allLAPP t r (LampingNeededCertificate.target ct has) := by
  let target := LampingNeededCertificate.target ct has
  have go {g h : GraphFor t} {ss} (trace : AG.GraphTrace g h ss)
      (end_ : AG.GraphReachable h target) {r} (pre : Reach o (refInit allLAPP t) r)
      (fromStart : AG.GraphReachable (initial t) g) (rel : R allLAPP t r g) :
      ∃ s, Reach o r s ∧ R allLAPP t s h := by
    induction trace generalizing r with
    | iso same => exact one ct has pre fromStart rel (.iso same) (by decide) end_
    | cons edge tail ih =>
      obtain ⟨u,path,ru⟩ := one ct has pre fromStart rel (.single edge) (Nat.le_refl 1)
        ((show AG.GraphReachable _ _ from ⟨_,tail⟩).trans end_)
      obtain ⟨v,more,rv⟩ := ih end_ (trans pre path) (fromStart.trans ⟨_,.single edge⟩) ru
      exact ⟨v,trans path more,rv⟩
  obtain ⟨_,_,_,_,_,trace,_⟩ := AG.Readback.normalizeNeededGraph_spec (encode t)
    ((LampingProjection.index_scoped t 0).mpr ct) has
  exact go trace (.refl _) ⟨0,.nil⟩ (.refl _) start

/-- Once coupled to the upstream result, unfinished native cleanup must admit
    a step that retains this graph and strictly decreases the given rank.
    No progress or fairness is required of other native schedules. -/
def Cleanup (o : Oracle) (R : Relation) (rank : RefState → Nat) : Prop := ∀ {t} (ct : t.Closed)
  (has : Lambda.HasNF (encode t)) {r}, Reach o (refInit allLAPP t) r →
  R allLAPP t r (LampingNeededCertificate.target ct has) → ¬ Terminal (RefStep o) r →
  ∃ s, RefStep o r s ∧ R allLAPP t s (LampingNeededCertificate.target ct has) ∧ rank s < rank r

theorem frozen_halt (one : Backward o R) (cleanup : Cleanup o R rank) (ct : t.Closed)
    (has : Lambda.HasNF (encode t)) (start : R allLAPP t (refInit allLAPP t) (initial t)) :
    ∃ s, Reach o (refInit allLAPP t) s ∧ Terminal (RefStep o) s ∧
      R allLAPP t s (LampingNeededCertificate.target ct has) := by
  obtain ⟨r,pre,rel⟩ := replay_needed one ct has start
  let rec finish (r : RefState) (pre : Reach o (refInit allLAPP t) r)
      (rel : R allLAPP t r (LampingNeededCertificate.target ct has)) :
      ∃ s, Reach o (refInit allLAPP t) s ∧ Terminal (RefStep o) s ∧
        R allLAPP t s (LampingNeededCertificate.target ct has) := by
    by_cases stop : Terminal (RefStep o) r
    · exact ⟨r,pre,stop,rel⟩
    · obtain ⟨s,edge,srel,smaller⟩ := cleanup ct has pre rel stop
      exact finish s (trans pre ⟨1,.cons edge .nil⟩) srel
  termination_by rank r
  exact finish r pre rel

/-- An application observation followed by a lambda on its function edge
    requires at least one enabled native step. Administrative upstream work
    outside the root cannot impose a spurious progress obligation. -/
def RedexProgress (o : Oracle) (R : Relation) : Prop := ∀ {A t r g}, t.Closed →
  Reach o (refInit A t) r → AG.GraphReachable (initial t) g → R A t r g →
  ∀ p, Shape g (.inl ()) p .app → Shape g (.inl ()) (p ++ [.fn]) .lam → ∃ s, RefStep o r s

theorem terminal (one : Forward o R) (progress : RedexProgress o R) (ct : t.Closed)
    (start : R A t (refInit A t) (initial t)) (pre : Steps (RefStep o) n (refInit A t) r)
    (halt : Terminal (RefStep o) r)
    (read : ∀ {g}, AG.GraphReachable (initial t) g → R A t r g → Covered ask g (.inl ())) :
    ∃ g, AG.GraphReachable (initial t) g ∧ R A t r g ∧ Normal g (.inl ()) ∧
      ∃ v, AddressReadback.Fits ask [] v ∧ t.NormalFormOf v ∧
        (∀ p shape, AddressReadback.lookup ask [] p = some shape ↔ Shape g (.inl ()) p shape) ∧
        ∀ x b, AddressLampingPaths.Binds ask x b ↔ Source.binderAt v x = some b := by
  obtain ⟨g,reachable,rg⟩ := project one ct start pre
  have norm : Normal g (.inl ()) := by
    intro p app lam
    obtain ⟨s,next⟩ := progress ct ⟨n,pre⟩ reachable rg p app lam
    exact halt s next
  obtain ⟨_,trace⟩ := reachable
  obtain ⟨_,_,u,_,_,_,_,reduces,matching,binds⟩ := LampingProjection.project ct g trace
  have covered := read ⟨_,trace⟩ rg
  exact ⟨g,⟨_,trace⟩,rg,norm,u.erase,(AddressLampingPaths.covered_iff matching).mp covered,
    ⟨reduces,(LampingProjection.betaNF_encode _).mp ((AddressLampingPaths.normal_iff matching).mp norm)⟩,
    (fun _ _ => AddressLampingPaths.exact_paths matching covered),fun _ _ => (AddressLampingPaths.binds_iff matching covered).trans (binds _ _)⟩

/-- A sufficient rule for the public reference contract. The pairing meaning
    remains independently fixed. The remaining premises concern individual
    native or upstream steps, address observations, and finite cleanup. -/
theorem adequate (R : Relation) (o : Oracle) (view : AddressReadback.View V) (answer : AddressReadback.Decoder V)
    (answers : Answers meaning o) (start : ∀ A t, t.Closed → R A t (refInit A t) (initial t))
    (forward : Forward o R) (progress : RedexProgress o R)
    (observe : ∀ {A t r g}, t.Closed → Reach o (refInit A t) r → AG.GraphReachable (initial t) g →
      R A t r g → Terminal (RefStep o) r → Covered (AddressReadback.query view answer r) g (.inl ()))
    (backward : Backward o R) (cleanup : Cleanup o R rank) :
    ReferenceAdequate meaning o (AddressReadback.observe view answer) := by
  have sound {A t k r} (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (stop : Terminal (RefStep o) r) :
      ∃ v, AddressReadback.Fits (AddressReadback.query view answer r) [] v ∧ t.NormalFormOf v := by
    obtain ⟨_,_,_,_,v,fit,nf,_⟩ := terminal forward progress ct (start A t ct) pre stop
      (fun hg rg => observe ct ⟨_,pre⟩ hg rg stop)
    exact ⟨v,fit,nf⟩
  refine {answers := answers, sound := sound, frozenComplete := ?_}
  intro t v ct nf
  let has : Lambda.HasNF (encode t) := ⟨_,LampingProjection.encode_reduces nf.1,(LampingProjection.betaNF_encode _).mpr nf.2⟩
  obtain ⟨s,⟨k,path⟩,halt,_⟩ := frozen_halt backward cleanup ct has (start allLAPP t ct)
  obtain ⟨w,fit,wnf⟩ := sound ct path halt
  exact ⟨k,s,path,halt,wnf.unique nf ▸ fit⟩

end S8S10.PortOrigin.LampingReferenceFactor
