import S8S10.Machine
import S8S10.Translation
import S8S10.Persistence

namespace S8S10.ManagerExample

/-! A two-rule management fragment on the compiled identity. The first rule
creates a negative relay. The second removes it and restores the demand/λ cut. -/

abbrev Label := Cell Unit Unit
private abbrev sig := cellSignature Unit Unit
private def core (t : Tag) : Label := .core t ()
private def relay (p : Polarity) : Label := .manager p ()

private def turn : Patch Unit Unit :=
  ⟨⟨[(0,core .nfrcNeg), (1,relay .neg)],
      [(.pin 0,.port 1 0), (.pin 1,.port 0 1), (.port 1 1,.port 0 0)]⟩, none⟩

private def discharge : Patch Unit Unit :=
  ⟨⟨[(0,core .lam)], [(.pin 0,.port 0 1), (.pin 1,.port 0 2), (.pin 2,.port 0 0)]⟩, none⟩

private def rule : Label → Label → Option (Patch Unit Unit)
  | .manager .pos (), .core .nfrcNeg () => some turn
  | .core .lam (), .manager .neg () => some discharge
  | _,_ => none

def machine : Machine Unit Unit where
  rule := rule
  typed a b k h := by unfold rule at h; split at h <;> cases h <;> decide

def source := compileRoot allLAPP (.lam (.var 0))
def clean : Net Label := source.mapLabels core

/-- Insert the positive unary manager on the wire from NFRC− to the λ. -/
def initial : Net Label := subdivide clean (.port 0 0) (.port 1 0)
  [(.pin 0,.port 0 1)] [(.port 1 1,.port 1 2)] 2 .pos () false

theorem comesFromSource : EdgeDecoration source initial := by
  apply EdgeDecoration.insert (EdgeDecoration.core (fun _ _ => ()))
  · rfl
  · intro c h
    have lt := Net.lt_nextId_of_mem (g := clean) h
    exact (Nat.lt_irrefl 2) lt
  · decide

def middle := contract sig initial 2 0 (relay .pos) (core .nfrcNeg) turn.rhs
def finished := contract sig middle 1 4 (core .lam) (relay .neg) discharge.rhs

private instance : DecidableEq Label := by
  intro x y
  cases x with
  | core a u =>
    cases y with
    | core b v => exact decidable_of_iff (a = b) (by simp)
    | manager => exact isFalse (by simp)
  | manager a u =>
    cases y with
    | core => exact isFalse (by simp)
    | manager b v => exact decidable_of_iff (a = b) (by simp)

theorem twoSteps : Schedule.Trace (Fire machine) [⟨none,1⟩, ⟨none,0⟩]
    (graphOf initial) (graphOf finished) := by
  have one : Fire machine (graphOf initial) ⟨none,1⟩ (graphOf middle) :=
    .fire (i := 2) (j := 0) (a := relay .pos) (b := core .nfrcNeg)
      (patch := turn) (by decide) rfl
  have two : Fire machine (graphOf middle) ⟨none,0⟩ (graphOf finished) :=
    .fire (i := 1) (j := 4) (a := core .lam) (b := relay .neg)
      (patch := discharge) (by decide) rfl
  exact .cons one (.cons two .nil)

theorem restoredDemand : finished.WellFormed sig [.neg] ∧
    ActiveAt sig finished 5 3 (core .lam) (core .nfrcNeg) := by decide

private def exchange (a b i : Nat) := if i = a then b else if i = b then a else i

private theorem exchange_twice (a b i : Nat) : exchange a b (exchange a b i) = i := by
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [exchange]

/-- After paying for the relay, every wire of the original compiled net is restored. -/
theorem restoredGraph : graphOf clean = graphOf finished := by
  let f := exchange 0 3 ∘ exchange 1 5
  let inv := exchange 1 5 ∘ exchange 0 3
  calc
    graphOf clean = graphOf (clean.renameNodes f) :=
      graphOf_rename clean f inv (by simp [f, inv, exchange_twice]) (by simp [f, inv, exchange_twice])
    _ = graphOf finished := by
      apply Quot.sound
      apply Presentation.order
      · exact .refl _
      · exact List.perm_append_comm (α := Wire) (l₁ := [(.pin 0, .port 3 1)])
          (l₂ := [(.port 3 0, .port 5 0), (.port 5 1, .port 5 2)])

theorem managerCounts : managerCount initial = 1 ∧ managerCount middle = 1 ∧
    managerCount finished = 0 := by decide

theorem stricterClass (g : Net (Cell R Empty)) : managerCount g = 0 := noManagers g

-- These charges are for actual local interactions starting at a subdivided identity graph.
theorem chargedWork : Cost.work (managerCount initial) [⟨none,1⟩, ⟨none,0⟩] = 4 := by decide

end S8S10.ManagerExample
