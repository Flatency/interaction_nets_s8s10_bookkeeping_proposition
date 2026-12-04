import S8S10.LampingResidualCutReader
import S8S10.LampingRepeatedWindowAudit

namespace S8S10.PortOrigin.LampingTableAgreement

open Lamping
open SourceTableSemantics (Justifies)
open LampingResidualCutReader (combined)
open LampingSourceTableReader (withCommonCut)
open LampingResidualSocketMeaning (Observed)
open ProducerBindingTransport (Key key)

private def residual (t : Term) (pins : LampingCommonCut.Ports) (d : Bool) (fuel : Nat) :=
  LampingPrefixSearch.audit [] (fun _ s => (LampingResidualSockets.window s pins).all fun w =>
    (BindingChoice.select (w.rows s.erase)).all (· == d)) fuel [] (FiniteSourceHistory.initial t)

private theorem residual_sound (atPins : LampingCommonCut.ports g pair = some pins) (check : residual t pins d fuel = true)
    (seen : Observed t g pair xs) (sel : BindingChoice.select xs = some b) : b = d := by
  obtain ⟨other,found,ps,_,obs⟩ := seen
  cases Option.some.inj (found.symm.trans atPins)
  obtain ⟨s,ran,rest⟩ := Option.bind_eq_some_iff.mp obs
  obtain ⟨w,win,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have all := LampingPrefixSearch.all_runs check ran
  simpa only [win,Option.all_some,sel,beq_iff_eq] using all

def cutsAgree (t : Term) (g : Net Tag) (pair : Key) (d : Bool) (fuel : Nat) : Bool :=
  (LampingCommonCut.query t g pair).all (· == d) &&
  (LampingCommonCut.ports g pair).all (fun pins => residual t pins d fuel)

theorem of_cuts {t : Term} (ct : t.Closed) (named : key r p n = some pair)
    (check : cutsAgree t r.initialNet pair d fuel = true)
    (prior : Justifies LampingSourceTableReader.reader t r p n b → b = d) (why : Justifies combined t r p n b) : b = d := by
  obtain ⟨one,sockets⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨moves,rows,(old | later),sel⟩ := why
  · rcases (LampingSourceTableReader.withCommonCut_iff ct named).mp ⟨moves,rows,old,sel⟩ with graph | cut
    · exact prior ((LampingSourceTableReader.graphChoice_iff ct).mp graph)
    · simpa only [cut,Option.all_some,beq_iff_eq] using one
  · obtain ⟨xs,seen,pick⟩ := (LampingResidualCutReader.justifies_iff named).mp ⟨moves,rows,later,sel⟩
    obtain ⟨pins,found,history⟩ := seen
    exact residual_sound found (by simpa only [found,Option.all_some] using sockets) ⟨pins,found,history⟩ pick

/-- A finite sufficient check that every selecting observation from each
    of the three sources gives the same answer. Existence of a selecting
    witness is a separate obligation. -/
def consistent (t : Term) (g : Net Tag) (pair : Key) (d : Bool) (fuel : Nat) : Bool :=
  ((LampingPrefixSearch.requests g pair).isNone ||
    LampingRebasedHistory.auditHistory t g pair fuel (LampingRepeatedWindowAudit.check t g pair d)) &&
  cutsAgree t g pair d fuel

theorem agrees {t : Term} (ct : t.Closed) (named : key r p n = some pair)
    (check : consistent t r.initialNet pair d fuel = true) (why : Justifies combined t r p n b) : b = d := by
  obtain ⟨two,cuts⟩ := Bool.and_eq_true_iff.mp check
  apply of_cuts ct named cuts ?_ why
  intro old
  obtain ⟨xs,u,view,pick⟩ := (LampingSourceTableReader.justifies_iff ct).mp old
  have present := LampingSourceTableReader.requests_needed named view
  cases req : LampingPrefixSearch.requests r.initialNet pair with
  | none => simp [req] at present
  | some reqs =>
    have audit : LampingRebasedHistory.auditHistory t r.initialNet pair fuel
        (LampingRepeatedWindowAudit.check t r.initialNet pair d) = true := by simpa only [req,Option.isNone_some,Bool.false_or] using two
    exact LampingRepeatedWindowAudit.of_audit audit rfl named view pick

def lookup (t : Term) (fuel : Nat) (g : Net Tag) (pair : Key) : Option Bool :=
  [false,true].find? fun d => consistent t g pair d fuel

theorem of_lookup {t : Term} (ct : t.Closed) (named : key r p n = some pair)
    (picked : lookup t fuel r.initialNet pair = some d) (why : Justifies combined t r p n b) : b = d :=
  agrees ct named (List.find?_some (p := fun e => consistent t r.initialNet pair e fuel) picked) why

end S8S10.PortOrigin.LampingTableAgreement
