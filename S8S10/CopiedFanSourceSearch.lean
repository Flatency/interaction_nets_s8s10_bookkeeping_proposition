import S8S10.CopiedFanInputRead
import S8S10.FiniteBindingSearch
import S8S10.SourceTableSearch

namespace S8S10.PortOrigin.CopiedFanSourceSearch

open ProducerBindingTransport (Key key)
open CopiedFanInputRead (query)
open CopiedFanReports (site)
open CopiedFanWindow (reports)
open SourceReportSchedules (reader)
open SourceTableSemantics (Justifies)
open CommResidualPorts (candidates)

def witness (t : Term) (g : Net Tag) (k : Key) (b : Bool) (budget : Nat) : Option (List Source.Addr) := do
  let (par,side) ← site g k
  FiniteBindingSearch.find t (query g k par side) b budget

theorem exact_iff (ct : t.Closed) : (witness t g k b m).isSome = true ↔
    ∃ xs w, xs.length ≤ m ∧ reports t g k xs w ∧ BindingChoice.select w = some b := by
  cases hit : site g k with
  | none =>
    constructor
    · intro h; simp [witness,hit] at h
    · rintro ⟨_,_,_,⟨_,_,_,named,_⟩,_⟩
      rw [hit] at named; contradiction
  | some v =>
    obtain ⟨par,side⟩ := v
    simpa only [witness,hit,Option.bind_some,CopiedFanInputRead.observes_iff hit] using
      (FiniteBindingSearch.exact_iff (q := query g k par side) (b := b) (n := m) ct)

theorem sound (ct : t.Closed) (ok : witness t g k b m = some xs) :
    xs.length ≤ m ∧ ∃ w, reports t g k xs w ∧ BindingChoice.select w = some b := by
  obtain ⟨⟨par,side⟩,name,found⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨le,w,obs,pick⟩ := FiniteBindingSearch.sound ct found
  exact ⟨le,w,(CopiedFanInputRead.observes_iff name).mp obs,pick⟩

/-- A proposed bit must have a finite source witness. The unfiltered
    candidate table is used only to avoid searching for two bits; agreement
    with the operational reference holds on actual compiled inputs. -/
def choose (t : Term) (g : Net Tag) (k : Key) (budget : Nat) : Option Bool := do
  let b ← BindingChoice.select (candidates g k.1 k.2)
  let _ ← witness t g k b budget
  return b

private theorem choice_iff (A : Placement) (ct : t.Closed) : choose t (compileRoot A t) k m = some b ↔
    ∃ xs w, xs.length ≤ m ∧ reports t (compileRoot A t) k xs w ∧ BindingChoice.select w = some b := by
  constructor
  · intro found
    obtain ⟨d,_,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨xs,hit,last⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj last
    obtain ⟨le,w,rep,sel⟩ := sound ct hit
    exact ⟨xs,w,le,rep,sel⟩
  · intro exists_
    obtain ⟨xs,w,le,rep,sel⟩ := exists_
    have e := rep
    obtain ⟨par,side,_,hit,_⟩ := e
    obtain ⟨_,rfl⟩ := (CopiedFanWindow.reports_iff A ct hit).mp rep
    obtain ⟨ps,ok⟩ := Option.isSome_iff_exists.mp ((exact_iff ct).mpr ⟨xs,_,le,rep,sel⟩)
    simp [choose,sel,ok]

def lookup (budget : Nat) (r : RefState) (p n : Nat) : Option Bool := do
  let t ← r.source?
  let k ← key r p n
  choose t r.initialNet k budget

/-- Unlike the library search interface, this result already applies to
    prefixes produced with any oracle and any native schedule. -/
theorem lookup_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) h (refInit A t) r) :
    lookup m r p n = some b ↔
      ∃ xs w, xs.length ≤ m ∧ reader reports t r p n xs w ∧ BindingChoice.select w = some b := by
  cases named : key r p n with
  | none => simp [lookup,RefState.source_of_steps ct pre,named,reader]
  | some k =>
    simp only [lookup,RefState.source_of_steps ct pre,named,reader,Option.some.injEq,
      exists_eq_left',RefState.initialNet_of_steps pre]
    exact choice_iff A ct

def search : SourceTableSearch.Search (reader reports) where
  lookup := lookup
  exact_iff := fun ct pre => lookup_iff ct pre

theorem eventually (ct : t.Closed) (pre : Schedule.Steps (RefStep o) h (refInit A t) r) :
    Justifies (reader reports) t r p n b ↔ ∃ m, lookup m r p n = some b := by
  constructor
  · rintro ⟨xs,w,ok,choice⟩
    exact ⟨xs.length,(lookup_iff ct pre).mpr ⟨_,w,Nat.le_refl _,ok,choice⟩⟩
  · rintro ⟨m,hit⟩
    obtain ⟨xs,w,_,ok,choice⟩ := (lookup_iff ct pre).mp hit
    exact ⟨xs,w,ok,choice⟩

end S8S10.PortOrigin.CopiedFanSourceSearch
