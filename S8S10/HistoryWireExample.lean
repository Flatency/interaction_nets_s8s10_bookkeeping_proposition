import S8S10.OrderedCopyHistories
import S8S10.CompleteFamilyScript
namespace S8S10.PortOrigin.HistoryWireExample
open Source (Addr)
open Development (Mark)
open SourceVariableHistory (History Realized)
open FiniteSourceHistory (run initial)
def term : Term := .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.lam (.var 0)) (.var 0)))
def use (r : Bool) : Mark := ⟨[.fn,.body,if r then .arg else .fn],[]⟩
def x : Mark := ⟨[.arg,.body,.fn,.body],[]⟩
def z : Addr := [.arg,.body,.arg]
def target (r : Bool) : Addr := [if r then .arg else .fn,.body]
def actual (r : Bool) : History := .copy (Lineage.inserted (use r) x) (.copy (use r) (.source z))
def flat (r : Bool) : History := .copy (use r) (.copy x (.copy (use r) (.source z)))
def orders (r : Bool) : List Addr := [[],target r,target (!r)]

def early (r : Bool) : History := .copy (use r) (.copy x (.source z))
def binder (r : Bool) : Mark := Lineage.inserted (use r) ⟨[.arg],[]⟩
def mid := (run (initial term) [[]]).get (by decide +kernel)
def reduced (r : Bool) := (run mid [target r]).get (by cases r <;> decide +kernel)
def closed : term.Closed := by simp [term,Term.Closed,Term.Scoped]

/-- The same initial occurrence has been called in two different argument
    copies. The simulation below obtains the uses from two actual redexes. -/
theorem record (r : Bool) : Realized term [[],target r] (reduced r) (actual r) := by
  have start : Realized term [] (initial term) (.source z) := .source (by rfl)
  have first : Realized term [[]] mid (.copy (use r) (.source z)) :=
    .copy start (cut := []) (by rfl) (by
      refine ⟨_,_,_,_,[if r then .arg else .fn],[.body,.arg],0,rfl,?_,?_,rfl,rfl⟩ <;> cases r <;> rfl)
  exact .copy first (cut := target r) (by cases r <;> rfl) (by cases r <;>
    exact ⟨_,_,_,_,[],[],0,rfl,rfl,rfl,rfl,rfl⟩)

/-- Four raw factorizations give incompatible results. The geometry of a
    legal redex leaves just one binder for this word on any source schedule. -/
theorem choices (r : Bool) :
    (actual r).variable = (flat r).variable ∧ (actual r).binding term = some (binder r) ∧
    (flat r).binding term ≠ some (binder r) ∧ HistoryPortAgreement.unique? term (actual r).variable = none ∧
    OrderedCopyHistories.candidates term (actual r).variable = [binder r] := by
  cases r <;> decide +kernel

theorem every_order (r : Bool) (ran : run (initial term) ps = some s)
    (edge : VariablePortReference.owner s (actual r).variable = some b) : b = binder r := by
  have mem := OrderedCopyHistories.member closed ran edge
  simpa [(choices r).2.2.2.2] using mem

theorem different_binders : binder false ≠ binder true := by decide +kernel

theorem two_orders (r : Bool) : RepresentativePortReplay.FamilyScript term (orders r) ∧
    ∃ s, run (initial term) (orders r) = some s ∧
      ∀ i : Bool, VariablePortReference.owner s (actual i).variable = some (binder i) := by
  constructor
  · exact CompleteFamilyScript.sound (rounds := [[[]],[target r,target (!r)]]) (by cases r <;> decide +kernel)
  · let s := (run (initial term) (orders r)).get (by cases r <;> decide +kernel)
    exact ⟨s,(Option.some_get _).symm,by intro i; cases r <;> cases i <;> decide +kernel⟩

/-- Moving the inner redex before the outer copy gives a different word.
    Here the order check still admits an infeasible binder. -/
theorem order_check_incomplete (r : Bool) :
    (OrderedCopyHistories.candidates term (early r).variable).length = 2 ∧
    ∃ b, b ∈ OrderedCopyHistories.candidates term (early r).variable ∧ b ≠ binder r ∧
      (∀ ps s, run (initial term) ps = some s → VariablePortReference.owner s (early r).variable ≠ some b) ∧
      ∃ s, run (initial term) [[.arg,.body],[]] = some s ∧
        VariablePortReference.owner s (early r).variable = some (binder r) := by
  constructor
  · cases r <;> decide +kernel
  · let b := Lineage.inserted (Lineage.inserted (use r) x) (⟨[.arg],[]⟩ : Mark)
    refine ⟨b,by cases r <;> decide +kernel,by cases r <;> decide +kernel,?_,?_⟩
    · intro ps s ran edge
      have check := FiniteSourceHistory.check_sound
        (accept := fun z => (VariablePortReference.owner z (early r).variable).all (· == binder r))
        (fuel := 4) (s := initial term) (by cases r <;> decide +kernel) (FiniteSourceHistory.reach_of_run ran)
      have neq : b ≠ binder r := by cases r <;> decide +kernel
      simp [edge,neq] at check
    · exact ⟨(run (initial term) [[.arg,.body],[]]).get (by decide +kernel), (Option.some_get _).symm,by cases r <;> decide +kernel⟩

end S8S10.PortOrigin.HistoryWireExample
