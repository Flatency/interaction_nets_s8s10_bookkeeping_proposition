import S8S10.HistoryPortAgreement
import S8S10.FirstPortReport

namespace S8S10.PortOrigin.HistoryWireReference

open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (run initial)
open SourceVariableHistory (History Realized)
open VariablePortReference (Decoder Ports owner observe?)
open FanJointWitness (Cells)
open SourceReportSchedules (reader)
open SourceTableSemantics (Justifies Fires)

/-- Every mark on every arm needs a realized history in this same source run.
    Look up lexical binders only in the original source term. -/
def Certified (t : Term) (xs : List Addr) (s : Marked) (p : Ports) (value : Mark → Option Mark) :=
  ∀ x ∈ p.all, ∃ h b, Realized t xs s h ∧ h.variable = x ∧ h.binding t = some b ∧ value x = some b

def table (p : Ports) (value : Mark → Option Mark) : Cells := fun i j => some <|
  (p.positive.get i).filterMap fun x => if x ∈ p.negative.get j then (value x).map (x,·) else none

private theorem table_congr {p : Ports} (same : ∀ x ∈ p.all, f x = g x) : table p f = table p g := by
  have filter {a b : Mark → Option (Mark × Mark)} (xs : List Mark) (eq : ∀ x ∈ xs, a x = b x) :
      xs.filterMap a = xs.filterMap b := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.filterMap_cons,eq _ (.head _),ih (fun z h => eq z (.tail _ h))]
  funext i j
  apply congrArg some
  apply filter
  intro x h; rw [same x (p.mem_all_positive h)]

theorem edge_iff (ct : t.Closed) (ran : run (initial t) xs = some s) :
    (∃ h, Realized t xs s h ∧ h.variable = x ∧ h.binding t = some b) ↔ owner s x = some b := by
  constructor
  · rintro ⟨h,real,rfl,val⟩
    obtain ⟨a,binding,actual⟩ := real.sound ct
    cases Option.some.inj (val.symm.trans binding)
    exact actual
  · intro actual
    obtain ⟨v,a,leaf,_,lex⟩ := (VariablePortReference.owner_iff ran).mp actual
    obtain ⟨bod,p,rfl,atLam,atV⟩ := LexicalSubterm.binder_iff.mp lex
    have atLeaf := (LampingProjection.descend atLam (.body::p)).trans atV
    obtain ⟨h,real,rfl⟩ := SourceVariableHistory.complete ran
      (VariableCopyBirth.var_iff.mpr ⟨_,_,leaf,atLeaf⟩)
    obtain ⟨_,binding,found⟩ := real.sound ct
    cases Option.some.inj (actual.symm.trans found)
    exact ⟨h,real,rfl,binding⟩

theorem observe_iff (ct : t.Closed) (ran : run (initial t) xs = some s) :
    observe? p s = some rows ↔ ∃ value, Certified t xs s p value ∧ table p value = rows := by
  constructor
  · intro hit
    obtain ⟨cover,rfl⟩ := VariablePortReference.observed hit
    refine ⟨owner s,fun x mem => ?_,rfl⟩
    obtain ⟨b,edge⟩ := Option.isSome_iff_exists.mp (cover x mem)
    obtain ⟨h,real,eq,bind⟩ := (edge_iff ct ran).mpr edge
    exact ⟨h,b,real,eq,bind,edge⟩
  · rintro ⟨value,cert,rfl⟩
    have same (x) (mem : x ∈ p.all) : owner s x = value x ∧ (owner s x).isSome = true := by
      obtain ⟨h,b,real,name,calc_,val⟩ := cert x mem
      have edge := (edge_iff ct ran).mp ⟨h,real,name,calc_⟩
      exact ⟨edge.trans val.symm,by simp [edge]⟩
    have all_ := List.all_eq_true.mpr (fun x mem => (same x mem).2)
    have eq := table_congr (p := p) (fun x mem => (same x mem).1)
    simp [observe?,all_,guard]
    exact eq

def reports (D : Decoder) : SourceReportSchedules.Reports := fun t g k xs rows =>
  ∃ p s, D t g k = some p ∧ run (initial t) xs = some s ∧
    ∃ value, Certified t xs s p value ∧ table p value = rows

theorem reports_iff (ct : t.Closed) : reports D t g k xs rows ↔ VariablePortReference.reports D t g k xs rows := by
  constructor
  · rintro ⟨p,s,key,ran,w⟩; exact ⟨p,s,key,ran,(observe_iff ct ran).mpr w⟩
  · rintro ⟨p,s,key,ran,w⟩; exact ⟨p,s,key,ran,(observe_iff ct ran).mp w⟩

/-- Changing from endpoint lookup to copy records, while retaining the same
    eligibility checks at the native site, preserves the one-step reference. -/
theorem fires_eq (ct : t.Closed) :
    Fires (reader (FirstPortReport.gated E (reports D))) t =
      Fires (reader (FirstPortReport.gated E (VariablePortReference.reports D))) t := by
  have choices {r i j d} : Justifies (reader (FirstPortReport.gated E (reports D))) t r i j d ↔
      Justifies (reader (FirstPortReport.gated E (VariablePortReference.reports D))) t r i j d := by
    constructor
    · rintro ⟨xs,rows,⟨k,key,gate,hit⟩,sel⟩
      exact ⟨xs,rows,⟨k,key,gate,(reports_iff ct).mp hit⟩,sel⟩
    · rintro ⟨xs,rows,⟨k,key,gate,hit⟩,sel⟩
      exact ⟨xs,rows,⟨k,key,gate,(reports_iff ct).mpr hit⟩,sel⟩
  funext r f s; apply propext
  exact and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => choices

/-- In either direction certify an actual graph wire by an original lexical
    edge and finite realized copies. The witness exists for a finite complete
    family script, regardless of whether the input has a normal form. -/
theorem graph_iff (ct : t.Closed) (family : RepresentativePortReplay.FamilyScript t xs)
    (ran : run (initial t) xs = some s) (p : Ports) :
    ∃ g : Lamping.AG.ActualNet (Lamping.AG.Boundary (LampingProjection.encode t)),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (LampingProjection.encode t)) g ∧
      ∀ i j x b, p.contains i j x →
        ((∃ h, Realized t xs s h ∧ h.variable = x ∧ h.binding t = some b) ↔
          ∃ v a, RepeatedSource.markAt s v = some x ∧ RepeatedSource.markAt s a = some b ∧
            LampingProjection.AccessBinds g.net (.inl ()) v a) := by
  obtain ⟨g,reach,w⟩ := VariablePortReference.graph_replay ct family ran p
  refine ⟨g,reach,fun i j x b inside => ?_⟩
  have iff_ := w i j x b
  rw [VariablePortReference.mem_cell] at iff_
  simpa [inside,edge_iff ct ran] using iff_

end S8S10.PortOrigin.HistoryWireReference
