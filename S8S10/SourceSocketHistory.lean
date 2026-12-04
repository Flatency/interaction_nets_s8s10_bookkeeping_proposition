import S8S10.LastCopyEagerContact
import S8S10.OpenHistoryExtension

namespace S8S10.PortOrigin.SourceSocketHistory

open Development (Marked)
open Source (Addr)
open FiniteSourceHistory (run initial step Reach)
open FanJointWitness (Cells)

/-- Retain the most recent successful lexical lookup while replaying this
    one source history. An illegal beta step invalidates the whole read. -/
def latest (probe : Marked → Option α) (s : Marked) (saved : Option α) : List Addr → Option α
  | [] => probe s <|> saved
  | p :: ps => (step s p).bind fun u => latest probe u (probe s <|> saved) ps

private theorem extend (reach : Reach a s) (fire : step s p = some u) : Reach a u := by
  induction reach with
  | refl => exact .cons fire (.refl _)
  | cons h _ ih => exact .cons h (ih fire)

private theorem latest_eq {probe : Marked → Option α} (legal : run s ps = some u) (reach : Reach seed s)
    (same : ∀ t, Reach seed t → ∀ v, probe t = some v → v = w)
    (atStart : (probe s <|> saved) = some w) : latest probe s saved ps = some w := by
  induction ps generalizing s saved with
  | nil => exact atStart
  | cons p ps ih =>
    obtain ⟨next,fire,tail⟩ := Option.bind_eq_some_iff.mp legal
    have nextReach := extend reach fire
    rw [latest,fire,Option.bind_some,atStart]
    apply ih tail nextReach
    cases h : probe next with
    | none => rfl
    | some v => simp [same next nextReach v h]

inductive Socket where
  | fork (d : DynamicBinderContact.Description)
  | frozen (d : FrozenFanContact.Site)
  | eager (d : LastCopyEagerContact.Description) (contact : LastCopyEagerContact.Contact)

def Socket.cells : Socket → Marked → Cells
  | .fork d => d.cell
  | .frozen d => d.cell
  | .eager d c => LastCopyEagerContact.cell d c

/-- Two independently defined lookups at this producer describe the same
    variable/binder wires. The source snapshots may be at different depths. -/
theorem raw_agreement (site : Socket) (first : Reach (initial t) a) (second : Reach (initial t) b)
    (one : site.cells a i j = some xs) (two : site.cells b i j = some ys) : xs = ys := by
  cases site with
  | frozen d => exact (FrozenFanContact.cell_value one).trans (FrozenFanContact.cell_value two).symm
  | eager d c => exact (LastCopyEagerContact.cell_value one).trans (LastCopyEagerContact.cell_value two).symm
  | fork d =>
    have value {s ws} (legal : Reach (initial t) s) (ok : d.cell s i j = some ws) :
        ws = [DynamicBinderContact.ports d.target d.rows d.cols i j] := by
      obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨u,fire,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,wire,eq⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj eq
      rw [((DynamicBinderContact.wire_iff legal c fire).mp wire).1]
    exact (value first one).trans (value second two).symm

def table (site : Socket) (t : Term) (scripts : Bool → List Addr) : Cells := fun i j =>
  latest (fun s => site.cells s i j) (initial t) none (scripts i)

/-- Ordinary finite source runs suffice when the pair is already exposed at
    the input. A later defined cell is re-read and a consumed cell is saved. -/
theorem saved (site : Socket) (legal : ∀ i, ∃ u, run (initial t) (scripts i) = some u)
    (ready : ∀ i j, (site.cells (initial t) i j).isSome = true) :
    table site t scripts = site.cells (initial t) := by
  funext i j
  obtain ⟨u,ran⟩ := legal i
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (ready i j)
  rw [hw]
  exact latest_eq ran (.refl _) (fun _ reach _ hit => raw_agreement site reach (.refl _) hit hw) (by simp [hw])

/-- A retained row also certifies legality of the complete script. -/
theorem window_run (hit : (OpenLocalHistory.window ps i).isSome = true) :
    ∃ u, run OpenLocalHistory.initial ps = some u := by
  have legal {s : Marked} {xs : List Addr} (ok : (OpenLocalHistory.watch s i xs).isSome = true) :
      ∃ u, run s xs = some u := by
    induction xs generalizing s with
    | nil => exact ⟨_,rfl⟩
    | cons p xs ih =>
      cases fire : step s p with
      | none => simp [OpenLocalHistory.watch,fire] at ok
      | some v =>
        cases rest : OpenLocalHistory.watch v i xs with
        | none => simp [OpenLocalHistory.watch,fire,rest] at ok
        | some w =>
          obtain ⟨u,tail⟩ := ih (s := v) (by simp [rest])
          exact ⟨u,by simp [run,fire,tail]⟩
  apply legal
  cases watch : OpenLocalHistory.watch OpenLocalHistory.initial i ps <;> simp_all [OpenLocalHistory.window]

end S8S10.PortOrigin.SourceSocketHistory
