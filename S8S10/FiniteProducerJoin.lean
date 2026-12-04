import S8S10.ProducerEventDiamond

namespace S8S10.Schedule.LabelDiamond

universe u v
variable {S : Type u} {L : Type v} {E : S → L → S → Prop}

/-- Push one step across a finite path. Its label either merges with a
    step on that path or remains enabled at the end. -/
theorem stripFinite (diamond : LabelDiamond E) (path : Trace E xs s x) (edge : E s c y) :
    ∃ z us vs, Trace E us x z ∧ Trace E vs y z ∧ (xs ++ us).Perm (c :: vs) ∧
      us.Sublist [c] ∧ vs.Sublist xs := by
  induction path generalizing y c with
  | nil =>
    exact ⟨_,[c],[],.cons edge .nil,.nil,.refl _,.refl _,.slnil⟩
  | @cons s f m xs x first rest ih =>
    rcases diamond first edge with ⟨rfl,rfl⟩ | ⟨w,across,afterEdge⟩
    · exact ⟨x,[],xs,.nil,rest,by simp,.cons _ .slnil,.cons _ (.refl _)⟩
    · obtain ⟨z,us,vs,fromX,fromW,perm,kept,ordered⟩ := ih across
      exact ⟨z,us,f :: vs,fromX,.cons afterEdge fromW,(perm.cons f).trans (.swap ..),kept,.cons₂ f ordered⟩

/-- Join two finite paths and keep the order of the unmerged steps from
    each opposing prefix, including repetitions of the same label. -/
theorem joinSublists (diamond : LabelDiamond E) (left : Trace E xs s x) (right : Trace E ys s y) :
    ∃ z us vs, Trace E us x z ∧ Trace E vs y z ∧ (xs ++ us).Perm (ys ++ vs) ∧
      us.Sublist ys ∧ vs.Sublist xs := by
  induction right generalizing xs x with
  | nil => exact ⟨x,[],xs,.nil,left,by simp,.slnil,.refl _⟩
  | @cons s c m ys y edge rest ih =>
    obtain ⟨w,a,b,toW,fromM,first,one,within⟩ := stripFinite diamond left edge
    obtain ⟨z,d,e,fromW,fromY,last,remD,remE⟩ := ih fromM
    refine ⟨z,a ++ d,e,toW.append fromW,fromY,?_,one.append remD,remE.trans within⟩
    simpa only [List.append_assoc,List.cons_append] using (first.append_right d).trans (last.cons c)

/-- The extra steps needed on either side are bounded by the length of
    the other prefix, even on a reduction admitting infinite runs. -/
theorem joinFinite (diamond : LabelDiamond E) (left : Trace E xs s x) (right : Trace E ys s y) :
    ∃ z us vs, Trace E us x z ∧ Trace E vs y z ∧ (xs ++ us).Perm (ys ++ vs) ∧
      us.length ≤ ys.length ∧ vs.length ≤ xs.length := by
  obtain ⟨z,us,vs,a,b,perm,hu,hv⟩ := joinSublists diamond left right
  exact ⟨z,us,vs,a,b,perm,hu.length_le,hv.length_le⟩

end S8S10.Schedule.LabelDiamond

namespace S8S10.ProducerEventDiamond

open Schedule (Trace)

theorem machine_join_sublists {B : Machine R M} (initial : Formed boundary s)
    (left : Trace (Edge B) xs s x) (right : Trace (Edge B) ys s y) :
    ∃ z us vs, Trace (Edge B) us x z ∧ Trace (Edge B) vs y z ∧ (xs ++ us).Perm (ys ++ vs) ∧
      us.Sublist ys ∧ vs.Sublist xs := by
  obtain ⟨_,a⟩ := formedTrace left initial
  obtain ⟨_,b⟩ := formedTrace right initial
  obtain ⟨z,us,vs,tail,other,perm,hu,hv⟩ := Schedule.LabelDiamond.joinSublists (formedDiamond B boundary) a b
  exact ⟨z.val,us,vs,forgetFormed tail,forgetFormed other,perm,hu,hv⟩

/-- Finite schedules on an arbitrary well-formed machine net meet in a
    quotient graph with the same multiset of ordered parent labels and charges. -/
theorem machine_join {B : Machine R M} (initial : Formed boundary s)
    (left : Trace (Edge B) xs s x) (right : Trace (Edge B) ys s y) :
    ∃ z us vs, Trace (Edge B) us x z ∧ Trace (Edge B) vs y z ∧ (xs ++ us).Perm (ys ++ vs) ∧
      us.length ≤ ys.length ∧ vs.length ≤ xs.length := by
  obtain ⟨z,us,vs,a,b,perm,hu,hv⟩ := machine_join_sublists initial left right
  exact ⟨z,us,vs,a,b,perm,hu.length_le,hv.length_le⟩

end S8S10.ProducerEventDiamond
