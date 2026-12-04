import S8S10.BinderPortAdmission
import S8S10.InputGraphSocketBindings

namespace S8S10.PortOrigin.BinderAndSubtreeReports

open SourceReportSchedules (Selects)
open BinderPortExposure (predict Exposed)
open BindingChoice (select)
open FiniteSourceHistory (run initial step)
open ProducerBindingTransport (Key)
open Source (Addr)

abbrev reports := DescendantWindowSpec.add BinderPortAdmission.reports InputGraphSocketBindings.computed
def socket (t : Term) (g : Net Tag) (k : Key) := (predict t g k).bind select
def subtree (t : Term) (g : Net Tag) (k : Key) := (InputGraphSocketBindings.exposure t g k).bind fun e =>
  select (e.ports.rows t e.next)

/-- Union of independent source evidence. Overlapping successful methods
    are both admitted. The syntax table alone still cannot introduce a step. -/
theorem choices (ct : t.Closed) :
    Selects reports t g k d ↔ ((∃ xs, Exposed t g k xs) ∧ socket t g k = some d) ∨ subtree t g k = some d := by
  rw [SharedInputGraphSpec.selects_add,InputGraphSocketBindings.selects_iff ct]
  apply or_congr_left
  constructor
  · rintro ⟨xs,w,⟨pred,exp⟩,pick⟩
    exact ⟨⟨xs,exp⟩,by simp [socket,pred,pick]⟩
  · rintro ⟨⟨xs,exp⟩,bit⟩
    obtain ⟨w,pred,pick⟩ := Option.bind_eq_some_iff.mp bit
    exact ⟨xs,w,⟨pred,exp⟩,pick⟩

/-- The only possible disagreement is a genuine, exposed overlap. -/
theorem conflicts_iff (ct : t.Closed) :
    (Selects reports t g k true ∧ Selects reports t g k false) ↔
      (∃ xs, Exposed t g k xs) ∧ ∃ b, socket t g k = some b ∧ subtree t g k = some (!b) := by
  rw [choices ct,choices ct]
  constructor
  · rintro ⟨⟨e,a⟩|l,⟨f,b⟩|r⟩
    · simp [a] at b
    · exact ⟨e,true,a,r⟩
    · exact ⟨f,false,b,l⟩
    · simp [l] at r
  · rintro ⟨e,(_|_),a,b⟩
    · exact ⟨Or.inr b,Or.inl ⟨e,a⟩⟩
    · exact ⟨Or.inl ⟨e,a⟩,Or.inr b⟩

/-- Check one proposed nonempty source script. For a birth the geometry
    is tested before the last beta; for a direct report it is tested after. -/
def check (t : Term) (g : Net Tag) (k : Key) (pre : List Addr) (cut : Addr) :=
  (run (initial t) pre).any fun s =>
    if BinderSocketSeparation.useBirth t g k then (BinderSocketBirth.decode t g k).any fun p => BinderSocketBirth.inspect p s cut
    else (step s cut).any fun u => (NativeBinderSocketRead.decode t g k).any fun a =>
      NativeBinderSocketRead.available a u (VariablePortReference.owner u)

private theorem any_iff {a : Option α} {f : α → Bool} : a.any f = true ↔ ∃ v, a = some v ∧ f v = true := by cases a <;> simp

theorem check_iff (ct : t.Closed) : check t g k pre cut = true ↔ Exposed t g k (pre ++ [cut]) := by
  cases flag : BinderSocketSeparation.useBirth t g k <;> unfold check Exposed <;> rw [flag] <;>
    simp only [if_false,if_true,Bool.false_eq_true,any_iff]
  · constructor
    · rintro ⟨s,start,u,fire,a,dec,ready⟩
      have end_ : run (initial t) (pre ++ [cut]) = some u := by simp [FiniteSourceHistory.run_append,start,run,fire]
      exact ⟨a,u,dec,end_,(BinderPortExposure.present_iff ct end_).mpr ready⟩
    · rintro ⟨a,u,dec,end_,present⟩
      rw [FiniteSourceHistory.run_append] at end_
      obtain ⟨s,start,h⟩ := Option.bind_eq_some_iff.mp end_
      have fire : step s cut = some u := by simpa [run] using h
      have end_ : run (initial t) (pre ++ [cut]) = some u := by simp [FiniteSourceHistory.run_append,start,run,fire]
      exact ⟨s,start,u,fire,a,dec,(BinderPortExposure.present_iff ct end_).mp present⟩
  · constructor
    · rintro ⟨s,start,p,dec,good⟩
      exact ⟨p,pre,cut,s,dec,rfl,start,(BinderBirthLamping.geometry_iff ct start).mpr (BinderSocketBirth.inspect_iff.mp good)⟩
    · rintro ⟨p,qs,c,s,dec,eq,start,geo⟩
      obtain ⟨rfl,last⟩ := List.append_inj' eq (by simp)
      cases List.singleton_inj.mp last
      exact ⟨s,start,p,dec,BinderSocketBirth.inspect_iff.mpr ((BinderBirthLamping.geometry_iff ct start).mp geo)⟩

/-- A finite sufficient certificate. It need not enumerate source scripts.
    The bit is checked *against* both source methods; it is not their input. -/
def audit (t : Term) (g : Net Tag) (k : Key) (scripts : List (List Addr × Addr)) (d : Bool) :=
  let a := socket t g k
  let b := subtree t g k
  (a.all (· == d) && b.all (· == d)) &&
    ((a == some d && scripts.any (fun (pre,cut) => check t g k pre cut)) || b == some d)

theorem audited (ct : t.Closed) (cert : audit t g k scripts d = true) :
    Selects reports t g k b ↔ b = d := by
  unfold audit at cert
  obtain ⟨⟨la,lb⟩,hit⟩ := (by simpa only [Bool.and_eq_true] using cert : (_ = true ∧ _ = true) ∧ _ = true)
  rw [choices ct]
  constructor
  · rintro (⟨_,one⟩|two)
    · simpa [one] using la
    · simpa [two] using lb
  · rintro rfl
    rcases Bool.or_eq_true_iff.mp hit with both|only
    · obtain ⟨bit,seen⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨⟨pre,cut⟩,_,ok⟩ := List.any_eq_true.mp seen
      exact Or.inl ⟨⟨_,(check_iff ct).mp ok⟩,beq_iff_eq.mp bit⟩
    · exact Or.inr (beq_iff_eq.mp only)

end S8S10.PortOrigin.BinderAndSubtreeReports
