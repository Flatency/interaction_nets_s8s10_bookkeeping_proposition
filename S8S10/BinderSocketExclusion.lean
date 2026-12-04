import S8S10.NativeBinderSocketRead
import S8S10.OrderedCopyHistories
import S8S10.SourceSuffixWords

namespace S8S10.PortOrigin.BinderSocketExclusion

open NativeBinderSocketRead (Arms available)
open Development (Mark)
open FiniteSourceHistory (Reach initial run)
open SourceMarkWords (code)
open OrderedCopyHistories (candidates)
open VariablePortReference (owner)
open Lamping

/-- Query all bindings against one projection of an arbitrary finite Lamping
    trace. A projected variable has an ordered copy history for its actual
    binder, and all the names in this snapshot obey suffix separation. -/
theorem projected {t : Term} (ct : t.Closed)
    {g : AG.ActualNet (AG.Boundary (Lambda.Labelled.initLabels (LampingProjection.encode t)).erase)}
    (trace : AG.GraphTrace (AG.ActualNet.initial (Lambda.Labelled.initLabels (LampingProjection.encode t)).erase) g schemas) :
    ∃ xs s, run (initial t) xs = some s ∧ SourceSuffixWords.Separated (SourceMarkWords.words s) ∧
      (∀ v b, LampingProjection.AccessBinds g.net (.inl ()) v b ↔ Source.binderAt s.erase v = some b) ∧
      ∀ v b x y, LampingProjection.AccessBinds g.net (.inl ()) v b →
        RepeatedSource.markAt s v = some x → RepeatedSource.markAt s b = some y →
        y ∈ candidates t x := by
  obtain ⟨_,_,s,_,_,ran,_,_,_,bind⟩ := LampingProjection.project ct g trace
  refine ⟨_,s,ran,SourceSuffixWords.reachable (FiniteSourceHistory.reach_of_run ran),bind,?_⟩
  intro v b x y edge atX atY
  exact OrderedCopyHistories.member ct ran ((VariablePortReference.owner_iff ran).mpr
    ⟨v,b,atX,atY,(bind v b).mp edge⟩)

/-- Every actual binder is in the finite ordered-history overapproximation.
    An empty candidate list does not witness a successful observation. -/
theorem owner_agrees {t : Term} {model : Mark → Option Mark} (ct : t.Closed) (path : Reach (initial t) s)
    (agreement : ∀ b ∈ candidates t x, model x = some b) (edge : owner s x = some b) :
    model x = some b := by
  obtain ⟨_,ran⟩ := path.exists_run
  exact agreement _ (OrderedCopyHistories.member ct ran edge)

/-- The native socket report uses Lamping input-graph binder queries.
    Agreement of the finite candidate owners fixes the four lists, for
    every successful script and without claiming this decoder is total. -/
theorem fixed {t : Term} (ct : t.Closed) (decoded : NativeBinderSocketRead.decode t g k = some a)
    (agree : ∀ x ∈ a.variables.first ++ a.variables.second, ∀ b ∈ candidates t x, model x = some b)
    (read : NativeBinderSocketRead.computed t g k xs w) : w = a.cells model := by
  obtain ⟨_,s,dec,ran,obs⟩ := (NativeBinderSocketRead.reports_iff ct).mp read
  cases Option.some.inj (dec.symm.trans decoded)
  exact NativeBinderSocketRead.fixed obs (fun x mem _ hit =>
    owner_agrees ct (FiniteSourceHistory.reach_of_run ran) (agree x mem) hit)

def conflict (positive candidate : Mark) : Bool :=
  (code candidate).isSuffixOf (code positive) && !(code candidate == code positive)

/-- If each possible lexical owner of a negative variable conflicts with
    a required positive binder, these arms cannot all occur in one snapshot. -/
theorem unavailable {t : Term} (ct : t.Closed) (path : Reach (initial t) s)
    {a : Arms} (lb : b ∈ a.binders.first ++ a.binders.second)
    (rv : v ∈ a.variables.first ++ a.variables.second)
    (clash : ∀ c ∈ candidates t v, conflict b c = true) :
    available a s (owner s) = false := by
  apply Bool.eq_false_iff.mpr
  intro ready
  have pos := SourceSuffixWords.address_mem (NativeBinderSocketRead.available_present ready lb rv).1
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).2 v rv)
  obtain ⟨_,ran⟩ := path.exists_run
  obtain ⟨_,_,_,atC,_⟩ := (VariablePortReference.owner_iff ran).mp hc
  obtain ⟨suf,ne⟩ := Bool.and_eq_true_iff.mp (clash _ (OrderedCopyHistories.member ct ran hc))
  have eq := SourceSuffixWords.reachable path (SourceMarkWords.word_mem atC) pos (List.isSuffixOf_iff_suffix.mp suf)
  simp [eq] at ne

end S8S10.PortOrigin.BinderSocketExclusion
