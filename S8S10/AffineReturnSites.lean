import S8S10.AffineReturnReference

namespace S8S10.PortOrigin.AffineReturnSites

open Source (Addr)
open Development (Mark)
open FiniteSourceHistory (initial run step redexAddresses)
open ProducerBindingTransport (key)
open AffineReturnPorts (expose ports)
open AffineOccurrenceTransport (affine)
open VariablePortReference (observe observe?)
open AffineReturnReference (reports)

/-- λz.(λd.λk.d (λx.x (λy.y z))) (λv.v v). -/
def dup : Term := .lam (.app (.var 0) (.var 0))
def obj : Term := .lam (.app (.var 0) (.lam (.app (.var 0) (.var 4))))
def term : Term := .lam (.app (.lam (.lam (.app (.var 1) obj))) dup)
def first : Addr := [.body]
def second : Addr := [.body,.body]
def via : Addr := first ++ [.fn,.body,.body,.fn]
def oldObj : Addr := first ++ [.fn,.body,.body,.arg]
def mid := (step (initial term) first).get (by decide)
def target := (step mid second).get (by decide)
def seed := refInit (fun _ => true) term
def prefix_ := CopyScopeReplay.run (fun _ _ _ => none) 100 seed
def site := prefix_.2
def pos (inner : Bool) := if inner then 36 else 28
def neg (inner : Bool) := if inner then 32 else 24
def named (i : Bool) := (key site (pos i) (neg i)).get (by cases i <;> decide +kernel)
def focus (i : Bool) := (MultiOwnerBodyReturn.fromKey term site.initialNet (named i)).get (by cases i <;> decide +kernel)
def rows (i : Bool) := VariablePortReference.observe (ports (focus i) mid) target

theorem closed : term.Closed := by simp [term,dup,obj,Term.Closed,Term.Scoped]
theorem name (i : Bool) : key site (pos i) (neg i) = some (named i) := (Option.some_get _).symm
theorem recognized (i : Bool) : MultiOwnerBodyReturn.fromKey term site.initialNet (named i) = some (focus i) :=
  (Option.some_get _).symm
theorem native (R : SourceTableSemantics.Reader) :
    Schedule.Trace (SourceTableSemantics.Fires R term) prefix_.1 seed site ∧
    prefix_.1.length = 16 ∧ TraceSourceJoin.contacts [] prefix_.1 = [] ∧
    ∀ i, HistoryOracle.LiveFan site (pos i) (neg i) := by
  exact ⟨CopyScopeReplay.trace (q := fun _ _ _ => none) (fun h => by contradiction) 100 _,
    rfl,rfl,fun i => by cases i <;> decide +kernel⟩

/-- A raw caller in argument position can never satisfy the old window;
    the outer call is also not an identity. -/
theorem old_silent (i : Bool) : ¬ CombinedBodyReturn.reports term site.initialNet (named i) xs rs := by
  rintro (⟨⟨f,atF,_,_,_,ran,⟨w⟩⟩,_⟩ | ⟨p,_,decoded,_⟩)
  · cases Option.some.inj (atF.symm.trans (recognized i))
    have atArg : RepeatedSource.markAt (initial term) (first ++ [.arg]) = some (focus i).row.caller := by
      cases i <;> decide +kernel
    exact OriginalArgumentPosition.no_original_head atArg (FiniteSourceHistory.reach_of_run ran) w.redex
  · have silent : IdentityCallerWindow.decode term site.initialNet (named i) = none := by cases i <;> rfl
    rw [silent] at decoded
    contradiction

theorem exposed (i : Bool) : expose (focus i) mid = some (second,target) := by cases i <;> decide +kernel

/-- The original occurrence of z goes from index 4 to 3 when the intervening λd
    disappears. Its binder stays the root. -/
theorem index_changes :
    Source.subtermAt term (oldObj ++ [.body,.arg,.body,.arg]) = some (.var 4) ∧
    Source.subtermAt mid.erase (second ++ [.arg,.body,.arg,.body,.arg]) = some (.var 3) ∧
    Source.binderAt term (oldObj ++ [.body,.arg,.body,.arg]) = some [] ∧
    Source.binderAt mid.erase (second ++ [.arg,.body,.arg,.body,.arg]) = some [] := by decide +kernel

def copy (side : Bool) (rel : Addr) : Mark :=
  let route : Mark := ⟨via,[]⟩
  let dUse : Mark := ⟨first ++ [.arg,.body,if side then .arg else .fn],[]⟩
  Lineage.inserted (Lineage.inserted route dUse) ⟨oldObj ++ rel,[]⟩

def expected (inner i j : Bool) : List (Mark × Mark) :=
  if i ≠ j then [] else
  let x := (copy i [.body,.fn],copy i [])
  let y := (copy i [.body,.arg,.body,.fn],copy i [.body,.arg])
  let z := (copy i [.body,.arg,.body,.arg],(⟨[],[]⟩ : Mark))
  if inner then [y,z] else [x,y,z]

theorem table (inner i j : Bool) : rows inner i j = some (expected inner i j) := by
  cases inner <;> cases i <;> cases j <;> decide +kernel

abbrev read := SourceReportSchedules.reader reports

theorem report (i : Bool) : read term site (pos i) (neg i) [first,second] (rows i) :=
  ⟨_,name i,AffineReturnReference.at_copy (pre := [first]) closed (recognized i) rfl rfl (exposed i)⟩

private theorem only_prefix (i : Bool) {s c u} (ran : run (initial term) pre = some s)
    (ok : affine term pre = true) (seen : expose (focus i) s = some (c,u)) :
    s = mid ∧ c = second ∧ u = target := by
  cases pre with
  | nil =>
    cases Option.some.inj ran
    have no : expose (focus i) (initial term) = none := by cases i <;> decide +kernel
    rw [no] at seen
    contradiction
  | cons a rest =>
    obtain ⟨z,fire,tail⟩ := Option.bind_eq_some_iff.mp ran
    have addr := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,fire⟩
    have one : redexAddresses (initial term) = [first] := by decide +kernel
    rw [one,List.mem_singleton] at addr
    subst a
    have h : step (initial term) first = some mid := rfl
    cases Option.some.inj (h.symm.trans fire)
    cases rest with
    | nil =>
      cases Option.some.inj tail
      have eq := Prod.mk.inj (Option.some.inj (seen.symm.trans (exposed i)))
      exact ⟨rfl,eq⟩
    | cons b bs =>
      obtain ⟨v,fire',_⟩ := Option.bind_eq_some_iff.mp tail
      have addr := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,fire'⟩
      have one : redexAddresses mid = [second] := by decide +kernel
      rw [one,List.mem_singleton] at addr
      subst b
      have no : affine term (first :: second :: bs) = false := rfl
      rw [no] at ok
      contradiction

/-- Quantifies over every successful source report, even when its suffix runs
    beyond the copy. Identification on the native side uses the producers. -/
theorem all_reports (i : Bool) (same : key r p n = some (named i)) (g : r.initialNet = site.initialNet)
    (hit : read term r p n xs rs) : rs = rows i := by
  obtain ⟨k,nm,f,pre,s,c,u,rest,z,atF,ok,ran,win,_,tail,seen⟩ := hit
  cases Option.some.inj (same.symm.trans nm)
  rw [g] at atF
  cases Option.some.inj (atF.symm.trans (recognized i))
  obtain ⟨rfl,rfl,rfl⟩ := only_prefix i ran ok win
  have reached : run (initial term) [first,second] = some target := rfl
  have base : observe? (ports (focus i) mid) target = some (rows i) := by
    cases i <;> rfl
  exact Option.some.inj ((SurvivingMarkedWires.report_back reached (SurvivingMarkedWires.protected_of_report reached base)
    (FiniteSourceHistory.reach_of_run tail) seen).symm.trans base)

theorem choice (i : Bool) : SourceTableSemantics.Justifies read term site (pos i) (neg i) d ↔ d = true := by
  have picked : BindingChoice.select (rows i) = some true := by cases i <;> decide +kernel
  constructor
  · rintro ⟨xs,rs,hit,sel⟩
    rw [all_reports i (name i) rfl hit,picked] at sel
    exact (Option.some.inj sel).symm
  · rintro rfl
    exact ⟨_,_,report i,picked⟩

end S8S10.PortOrigin.AffineReturnSites
