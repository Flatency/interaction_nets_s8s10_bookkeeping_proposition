import S8S10.OriginalArgumentPosition

namespace S8S10.PortOrigin.IdentityCallerSites

open Source (Addr)
open Development (Mark)
open FiniteSourceHistory (initial run)
open VariablePortReference (observe?)
open ProducerBindingTransport (key)

/-- A single use puts D in function position without creating a native fan. -/
def ident : Term := .lam (.var 0)
def dup : Term := .lam (.app (.var 0) (.var 0))
def cut : Addr := [.body,.arg]
def term : Term := .lam (.app (.var 0) (.app (.app ident dup) CaptureBodyReturn.obj))
def seed := refInit (fun _ => true) term
def prefix_ := CopyScopeReplay.run (fun _ _ _ => none) 50 seed
def site := prefix_.2
def pos (inner : Bool) := if inner then 37 else 29
def neg (inner : Bool) := if inner then 33 else 25
def named (i : Bool) := (key site (pos i) (neg i)).get (by cases i <;> decide +kernel)
theorem name (i : Bool) : key site (pos i) (neg i) = some (named i) := (Option.some_get _).symm
def raw (i : Bool) := (MultiOwnerBodyReturn.fromKey term site.initialNet (named i)).get (by cases i <;> decide +kernel)
def w (i : Bool) := (IdentityCallerWindow.ticket term site.initialNet (named i)).get (by cases i <;> decide +kernel)
def domain (i : Bool) := MultiOwnerBodyReturn.ports (w i).focus
def rows (i : Bool) := VariablePortReference.observe (domain i) (w i).result

theorem closed : term.Closed := by simp [term,ident,dup,CaptureBodyReturn.obj,Term.Closed,Term.Scoped]

theorem native (R : SourceTableSemantics.Reader) :
    Schedule.Trace (SourceTableSemantics.Fires R term) prefix_.1 seed site ∧
    prefix_.1.length = 17 ∧ TraceSourceJoin.contacts [] prefix_.1 = [] ∧
    ∀ i, HistoryOracle.LiveFan site (pos i) (neg i) := by
  exact ⟨CopyScopeReplay.trace (q := fun _ _ _ => none) (fun h => by contradiction) 50 _,
    rfl,rfl,fun i => by cases i <;> decide +kernel⟩

/-- The old requirement fails on every legal finite source script because
    the original caller is attached to an argument socket. -/
theorem no_raw_window (i : Bool) : ¬ MultiOwnerBodyReturn.HasWindow term (raw i) := by
  have recognized : IdentityCallerWindow.identity? (raw i) (initial term) =
      some (cut ++ [.fn],(⟨cut ++ [.fn,.fn,.body],[]⟩ : Mark)) := by cases i <;> decide +kernel
  exact OriginalArgumentPosition.no_window recognized

theorem old_reader_silent (i : Bool) (same : key r p n = some (named i)) (g : r.initialNet = site.initialNet) :
    ¬ SourceReportSchedules.reader MultiOwnerBodyReturn.reports term r p n ps rs := by
  rintro ⟨k,named_,⟨f,hit,window⟩,_⟩
  cases Option.some.inj (same.symm.trans named_)
  rw [g] at hit
  have hr : MultiOwnerBodyReturn.fromKey term site.initialNet (named i) = some (raw i) := (Option.some_get _).symm
  cases Option.some.inj (hit.symm.trans hr)
  exact no_raw_window i window

def copy (side : Bool) (rel : Addr) : Mark :=
  let idUse : Mark := ⟨cut ++ [.fn,.fn,.body],[]⟩
  let dUse : Mark := ⟨cut ++ [.fn,.arg,.body,if side then .arg else .fn],[]⟩
  Lineage.inserted (Lineage.inserted idUse dUse) ⟨cut ++ .arg :: rel,[]⟩

def expected (inner i j : Bool) : List (Mark × Mark) :=
  if i ≠ j then [] else
  let outer := (copy i [.body,.fn],copy i [])
  let nested := (copy i [.body,.arg,.body,.fn],copy i [.body,.arg])
  let captured := (copy i [.body,.arg,.body,.arg],(⟨[],[]⟩ : Mark))
  if inner then [nested,captured] else [outer,nested,captured]

theorem table (inner i j : Bool) : rows inner i j = some (expected inner i j) := by
  cases inner <;> cases i <;> cases j <;> decide +kernel

abbrev reader := SourceReportSchedules.reader (LampingCheckpointWires.reports IdentityCallerWindow.decode)

theorem report (i : Bool) : reader term site (pos i) (neg i) [cut ++ [.fn],cut] (rows i) := by
  have e : IdentityCallerWindow.ticket term site.initialNet (named i) = some (w i) := (Option.some_get _).symm
  have script : [(w i).first,(w i).second] = [cut ++ [.fn],cut] := by cases i <;> decide +kernel
  exact ⟨_,name i,script ▸ IdentityCallerWindow.report closed e⟩

/-- All source histories at any occurrence with those native producers
    give the complete same wires. Neither node IDs nor equal rows are
    required when identifying the occurrence across native prefixes. -/
theorem all_reports (i : Bool) (same : key r p n = some (named i)) (g : r.initialNet = site.initialNet)
    (hit : reader term r p n xs rs) : rs = rows i := by
  obtain ⟨k,h,report_⟩ := hit
  cases Option.some.inj (same.symm.trans h)
  rw [g] at report_
  obtain ⟨p_,s,hp,ran,seen⟩ := (LampingCheckpointWires.reports_iff closed).mp report_
  have e : IdentityCallerWindow.ticket term site.initialNet (named i) = some (w i) := (Option.some_get _).symm
  have d : IdentityCallerWindow.decode term site.initialNet (named i) = some (domain i) := by simp [IdentityCallerWindow.decode,e,domain]
  cases Option.some.inj (hp.symm.trans d)
  have cert := (LampingCheckpointWires.reports_iff closed).mp (IdentityCallerWindow.report closed e)
  obtain ⟨other,u,pins,fired,read⟩ := cert
  cases Option.some.inj (pins.symm.trans d)
  have agree : OrderedCopyHistories.agrees term (domain i) = true := by cases i <;> decide +kernel
  exact OrderedCopyHistories.same_rows closed agree ran fired seen read

theorem choice (i : Bool) : SourceTableSemantics.Justifies reader term site (pos i) (neg i) d ↔ d = true := by
  have picked : BindingChoice.select (rows i) = some true := by cases i <;> decide +kernel
  constructor
  · rintro ⟨_,rs,hit,sel⟩
    rw [all_reports i (name i) rfl hit,picked] at sel
    exact (Option.some.inj sel).symm
  · rintro rfl
    exact ⟨_,_,report i,picked⟩

end S8S10.PortOrigin.IdentityCallerSites
