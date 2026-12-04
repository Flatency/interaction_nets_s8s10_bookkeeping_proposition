import S8S10.LampingCommonCutReader
import S8S10.LampingResidualSocketMeaning

namespace S8S10.PortOrigin.LampingResidualCutReader

open Lamping
open LampingProjection (address)
open LampingResidualSockets (window Window)
open LampingResidualSocketMeaning (Observed Certified)
open FiniteSourceHistory (initial run step)
open LampingSourceTableReader (markings withCommonCut)
open ProducerBindingTransport (key)
open SourceTableSemantics (Justifies)

/-- A cut exposed after a legal source prefix. The marked endpoint is
    obtained by contracting in that prefix's original copy history. -/
def reader : SourceTableSemantics.Reader := fun t r p n moves rows =>
  ∃ pair pins ps s w z, key r p n = some pair ∧ LampingCommonCut.ports r.initialNet pair = some pins ∧
    LampingContactAudit.Legal t ps ∧ run (initial t) (ps.map address) = some s ∧
    window s pins = some w ∧ LampingResidualSockets.observe t pins ps = some (w.rows s.erase) ∧
    moves = ps.map address ++ [w.cut] ∧ step s w.cut = some z ∧ rows = markings z (w.rows s.erase)

private theorem successor (win : window s pins = some w) :
    ∃ z, step s w.cut = some z ∧ z.erase = w.next.erase := by
  obtain ⟨current,_,rest⟩ := Option.bind_eq_some_iff.mp win
  obtain ⟨cut,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨next,fire,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have one : run (initial s.erase) [cut] = some next := by simp [run,fire]
  obtain ⟨z,ran,erased⟩ := SourceHistoryContext.replay_same_addresses (FiniteSourceHistory.initial_erase s.erase) one
  exact ⟨z,by simpa [run] using ran,erased.symm⟩

theorem replay (read : reader t r p n moves rows) : ∃ z, run (initial t) moves = some z := by
  obtain ⟨_,_,_,s,w,z,_,_,_,ran,_,_,rfl,fire,_⟩ := read
  exact ⟨z,by simp [FiniteSourceHistory.run_append,ran,run,fire]⟩

private theorem select_rows (w : Window) (t : Term) (z : Development.Marked) (same : z.erase = w.next.erase) :
    BindingChoice.select (markings z (w.rows t)) = BindingChoice.select (w.rows t) := by
  apply LampingSourceTableReader.select_bound_rows
  intro i j ws hit pair mem
  cases hit
  rcases pair with ⟨v,b⟩
  rw [same]
  exact (PropagatedSocket.mem_wires.mp (List.mem_filter.mp (List.mem_filter.mp mem).1).1).1

theorem justifies_iff (named : key r p n = some pair) :
    Justifies reader t r p n d ↔ ∃ xs, Observed t r.initialNet pair xs ∧ BindingChoice.select xs = some d := by
  constructor
  · rintro ⟨_,_,⟨_,pins,ps,s,w,z,id_,atPins,legal,_,win,seen,_,fire,rfl⟩,pick⟩
    obtain ⟨z',fire',same⟩ := successor win
    cases Option.some.inj (fire'.symm.trans fire)
    cases Option.some.inj (id_.symm.trans named)
    exact ⟨_,⟨pins,atPins,ps,legal,seen⟩,(select_rows w s.erase _ same).symm.trans pick⟩
  · rintro ⟨xs,⟨pins,atPins,ps,legal,seen⟩,pick⟩
    obtain ⟨s,ran,rest⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨w,win,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨z,fire,same⟩ := successor win
    exact ⟨_,_,⟨pair,pins,ps,s,w,z,named,atPins,legal,ran,win,seen,rfl,fire,rfl⟩,
      (select_rows w s.erase z same).trans pick⟩

abbrev combined := SourceTableSemantics.union withCommonCut reader

theorem same_tables (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep q) j (refInit A t) s) (same : ProducerBindingTransport.Same r p n s a b) :
    combined t r p n = combined t s a b := by
  have old := LampingSourceTableReader.same_tables left right same
  obtain ⟨pair,first,second⟩ := same
  funext ps rows
  simp only [combined,SourceTableSemantics.union,old,reader,first,second,
    RefState.initialNet_of_steps left,RefState.initialNet_of_steps right]

theorem no_initial_evidence {t : Term} (ct : t.Closed) (named : key r p n = some pair)
    (missing : LampingPrefixSearch.requests r.initialNet pair = none)
    (initialCut : LampingCommonCut.query t r.initialNet pair = none) : ¬ Justifies withCommonCut t r p n b := by
  rw [LampingSourceTableReader.withCommonCut_iff ct named,initialCut]
  rintro (⟨_,_,view,_⟩ | hit)
  · have need := LampingSourceTableReader.requests_needed named view
    simp [missing] at need
  · contradiction

theorem no_pins_iff {t : Term} (ct : t.Closed) (named : key r p n = some pair)
    (missing : LampingCommonCut.ports r.initialNet pair = none) :
    Justifies combined t r p n b ↔ Justifies LampingSourceTableReader.reader t r p n b := by
  have older : Justifies withCommonCut t r p n b ↔ Justifies LampingSourceTableReader.reader t r p n b := by
    rw [LampingSourceTableReader.withCommonCut_iff ct named,LampingSourceTableReader.graphChoice_iff ct]
    simp [LampingCommonCut.query,missing]
  constructor
  · rintro ⟨moves,rows,(before | later),sel⟩
    · exact older.mp ⟨moves,rows,before,sel⟩
    · obtain ⟨_,⟨_,hit,_⟩,_⟩ := (justifies_iff named).mp ⟨moves,rows,later,sel⟩
      rw [missing] at hit
      contradiction
  · rintro ⟨moves,rows,win,sel⟩
    exact ⟨moves,rows,.inl (.inl win),sel⟩

/-- If neither older reader can produce evidence, a certified residual
    cut specifies exactly the allowed step in the union. Consistency of
    all legal residual observations is supplied by the certificate. -/
theorem at_gap {t : Term} (ct : t.Closed) (named : key r p n = some pair)
    (missing : LampingPrefixSearch.requests r.initialNet pair = none)
    (initialCut : LampingCommonCut.query t r.initialNet pair = none)
    (cert : Certified t r.initialNet pair d) : Justifies combined t r p n b ↔ b = d := by
  constructor
  · rintro ⟨moves,rows,(before | after_),sel⟩
    · exact (no_initial_evidence ct named missing initialCut ⟨moves,rows,before,sel⟩).elim
    · obtain ⟨xs,seen,pick⟩ := (justifies_iff named).mp ⟨moves,rows,after_,sel⟩
      exact (LampingPrefixMeaning.unique_of_select pick (cert.2 xs seen)).symm
  · rintro rfl
    obtain ⟨moves,rows,read,sel⟩ := (justifies_iff named).mpr cert.1
    exact ⟨moves,rows,.inr read,sel⟩

end S8S10.PortOrigin.LampingResidualCutReader
