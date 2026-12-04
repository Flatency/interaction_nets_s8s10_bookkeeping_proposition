import S8S10.SurvivingPortBindings

namespace S8S10.PortOrigin.FirstPortReport

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (run step Reach initial successors reach_of_run)
open VariablePortReference (Ports observe? Decoder reports)
open SourceReportSchedules (reader)
open SourceTableSemantics (Fires Justifies)

/-- Stop at the first successful lookup of all four arms. Earlier states
    need not normalize; the trace records their actual beta addresses. -/
inductive First (p : Ports) : Marked → List Addr → Marked → Prop
  | here (ok : (observe? p s).isSome = true) : First p s [] s
  | later (missing : observe? p s = none) (fire : step s cut = some u)
      (rest : First p u qs v) : First p s (cut :: qs) v

theorem First.runs (h : First p s xs u) : run s xs = some u := by
  induction h with
  | here => rfl
  | later _ fire _ ih => simp [run,fire,ih]

/-- Split the given history itself. Equality of the two full four-port tables
    follows from preservation of each old lexical edge along the suffix. -/
theorem split (start : run (initial t) ps = some s) (ran : run s xs = some u)
    (seen : observe? p u = some rows) :
    ∃ pre post z, xs = pre ++ post ∧ First p s pre z ∧ run z post = some u ∧ observe? p z = some rows := by
  induction xs generalizing s ps with
  | nil =>
    obtain rfl : s = u := Option.some.inj ran
    exact ⟨[],[],_,rfl,.here (by simp [seen]),rfl,seen⟩
  | cons c cs ih =>
    cases h : observe? p s with
    | some current =>
      have eq : current = rows := Option.some.inj (h.symm.trans (SurvivingMarkedWires.report_back start
        (SurvivingMarkedWires.protected_of_report start h) (reach_of_run ran) seen))
      subst current
      exact ⟨[],c::cs,s,rfl,.here (by simp [h]),ran,h⟩
    | none =>
      obtain ⟨v,fire,tail⟩ := Option.bind_eq_some_iff.mp ran
      have prefix_ : run (initial t) (ps ++ [c]) = some v := by
        simp [FiniteSourceHistory.run_append,start,run,fire]
      obtain ⟨pre,post,z,eq,path,suffix_,earliest⟩ := ih prefix_ tail
      exact ⟨c::pre,post,z,congrArg (c::·) eq,.later h fire path,suffix_,earliest⟩

def firstReports (decoder : Decoder) : SourceReportSchedules.Reports := fun t g k xs rows =>
  ∃ p u, decoder t g k = some p ∧ First p (initial t) xs u ∧ observe? p u = some rows

theorem forget (h : firstReports decoder t g k xs rows) : reports decoder t g k xs rows := by
  obtain ⟨p,u,key,first,seen⟩ := h
  exact ⟨p,u,key,first.runs,seen⟩

theorem rows_iff :
    (∃ xs, reports decoder t g k xs rows) ↔ ∃ xs, firstReports decoder t g k xs rows := by
  constructor
  · rintro ⟨xs,p,u,key,ran,seen⟩
    obtain ⟨pre,_,z,_,first,_,atZ⟩ := split (t := t) (ps := []) rfl ran seen
    exact ⟨pre,p,z,key,first,atZ⟩
  · rintro ⟨xs,h⟩; exact ⟨xs,forget h⟩

/-- Equality of observed bindings across incomparable histories only needs
    comparing the first complete reports reached along them. -/
theorem agreement_iff :
    (∀ xs ys a b, reports decoder t g k xs a → reports decoder t g k ys b → a = b) ↔
      (∀ xs ys a b, firstReports decoder t g k xs a → firstReports decoder t g k ys b → a = b) := by
  constructor
  · intro h xs ys a b l r; exact h xs ys a b (forget l) (forget r)
  · intro h xs ys a b l r
    obtain ⟨pre,left⟩ := rows_iff.mp ⟨xs,l⟩
    obtain ⟨post,right⟩ := rows_iff.mp ⟨ys,r⟩
    exact h pre post a b left right

/-- Extra evidence about the site itself, e.g. an actual substitution
    window, is left unchanged. This replacement preserves all native fires. -/
def gated (eligible : Term → Net Tag → ProducerBindingTransport.Key → Prop)
    (D : SourceReportSchedules.Reports) : SourceReportSchedules.Reports :=
  fun t g k xs rows => eligible t g k ∧ D t g k xs rows

theorem justifies_iff :
    Justifies (reader (gated E (reports decoder))) t r i j d ↔
      Justifies (reader (gated E (firstReports decoder))) t r i j d := by
  constructor
  · rintro ⟨ps,rows,⟨k,key,ok,hit⟩,choice⟩
    obtain ⟨qs,first⟩ := rows_iff.mp ⟨ps,hit⟩
    exact ⟨qs,rows,⟨k,key,ok,first⟩,choice⟩
  · rintro ⟨ps,rows,⟨k,key,ok,hit⟩,choice⟩
    exact ⟨ps,rows,⟨k,key,ok,forget hit⟩,choice⟩

theorem fires_eq :
    Fires (reader (gated E (reports decoder))) t = Fires (reader (gated E (firstReports decoder))) t := by
  funext r f s; apply propext
  exact and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => justifies_iff

/-- A bounded certificate may stop exploring immediately at a first report.
    An unobserved live frontier at zero fuel is rejected. -/
def check (p : Ports) (accept : Marked → Bool) : Nat → Marked → Bool
  | 0,s => if (observe? p s).isSome then accept s else (successors s).isEmpty
  | n+1,s => if (observe? p s).isSome then accept s else (successors s).all (check p accept n)

theorem check_first (ok : check p accept n s = true) (hit : First p s xs u) : accept u = true := by
  induction hit generalizing n with
  | here seen => cases n <;> simpa [check,seen] using ok
  | later missing fire _ ih =>
    have mem := FiniteSourceHistory.mem_successors.mpr ⟨_,fire⟩
    cases n with
    | zero =>
      have empty := List.isEmpty_iff.mp (by simpa [check,missing] using ok)
      simp [empty] at mem
    | succ n => exact ih (List.all_eq_true.mp (by simpa [check,missing] using ok) _ mem)

end S8S10.PortOrigin.FirstPortReport
