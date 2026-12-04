import S8S10.LocalRequestImplementation
import S8S10.LocalRequestReflection

namespace S8S10.PortOrigin.ThreeUseLocalDomain

open LocalRequestMachine (Node Record machine)
open LocalRequestImplementation (input implementation)

/-- (λx. (x x) x) (λz. z), compiled with the ordinary root demand. -/
def source : Term := .app (.lam (.app (.app (.var 0) (.var 0)) (.var 0))) (.lam (.var 0))

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]

theorem normalizes : source.NormalFormOf (.lam (.var 0)) :=
  Term.normalizeFor_sound (fuel := 3) (by decide)

theorem source_three_beta : Schedule.Steps Term.Beta 3 source (.lam (.var 0)) := by
  let I := Term.lam (.var 0)
  exact .cons (.contract _ I) (.cons (.fn (.contract (.var 0) I))
    (.cons (.contract (.var 0) I) .nil))

def initial := implementation.initial allLAPP source

/-- The physical binder tree has two DUP− cells. Its upper fork sees an
    internal fork at slot 2, and the lower fork sees a fork as its parent. -/
theorem initial_forks :
    initial.nodes.lookup 5 = some (.core .dupNeg none) ∧
    initial.nodes.lookup 6 = some (.core .dupNeg none) ∧
    initial.HasWire (.port 5 2) (.port 6 0) := by
  unfold Net.HasWire
  decide +kernel

private instance (g : Net Node) (i j : Nat) (a b : Node) :
    Decidable (ActiveAt (cellSignature Record Empty) g i j a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

/-- Replay physical addresses directly against the candidate's own rule table.
    A successful replay contains the actual Fire proof for every step. -/
private def replay (g : Net Node) : (script : List (Nat × Nat)) →
    Option {u : Net Node // Schedule.Steps (PhysStep machine) script.length (graphOf g) (graphOf u)}
  | [] => some ⟨g,.nil⟩
  | (i,j) :: rest => do
    let a ← g.nodes.lookup i
    let b ← g.nodes.lookup j
    if live : ActiveAt (cellSignature Record Empty) g i j a b then
      match selected : machine.rule a b with
      | none => none
      | some patch =>
        let next := contract (cellSignature Record Empty) g i j a b patch.rhs
        let ⟨last,tail⟩ ← replay next rest
        return ⟨last,.cons ⟨_,Fire.fire live selected⟩ tail⟩
    else none

/-- Root-demand rotation, outer β, then copying the argument at the upper fork. -/
def script : List (Nat × Nat) := [(1,0),(2,8),(7,5)]

private theorem valid : (replay initial script).isSome := by decide +kernel

def meeting : Net Node := ((replay initial script).get valid).val

theorem reachable : Schedule.Steps (PhysStep machine) 3 (graphOf initial) (graphOf meeting) :=
  ((replay initial script).get valid).property

theorem missing_rule :
    ActiveAt (cellSignature Record Empty) meeting 12 13 (.core .dupPos none) (.core .dupNeg none) ∧
    machine.rule (.core .dupPos none) (.core .dupNeg none) = none :=
  ⟨by decide +kernel,rfl⟩

/-- The two physical fronts are enabled at their principals, but their local
    records cannot dispatch either patch. Other redexes may remain. -/
theorem not_enabledTotal : ¬ EnabledTotal implementation := by
  intro total
  let g : Live implementation := ⟨graphOf meeting,allLAPP,source,3,closed,reachable⟩
  obtain ⟨patch,selected⟩ := total g meeting rfl 12 13 _ _ missing_rule.1
  change machine.rule _ _ = some patch at selected
  rw [missing_rule.2] at selected
  contradiction

/-- Fire the remaining dispatchable pairs. The initial unhandled fan pair
    persists, even after the second compiler fork has copied its argument. -/
def remaining : List (Nat × Nat) := [(3,9),(4,14),(10,16),(11,6)]

private theorem valid_remaining : (replay meeting remaining).isSome := by decide +kernel

def stopped : Net Node := ((replay meeting remaining).get valid_remaining).val

theorem remaining_reachable : Schedule.Steps (PhysStep machine) 4 (graphOf meeting) (graphOf stopped) :=
  ((replay meeting remaining).get valid_remaining).property

theorem stopped_pair :
    ActiveAt (cellSignature Record Empty) stopped 12 13 (.core .dupPos none) (.core .dupNeg none) :=
  by decide +kernel

/-- The seven-step execution ends with a native redex and no physical step
    in any representative of the same graph. -/
theorem stopped_terminal : Schedule.Terminal (PhysStep machine) (graphOf stopped) := by
  apply (phys_terminal_iff_no_rule machine stopped).mpr
  rintro ⟨i,j,a,b,live,k,selected⟩
  have check : ∀ p ∈ stopped.nodes, ∀ n ∈ stopped.nodes,
      ActiveAt (cellSignature Record Empty) stopped p.1 n.1 p.2 n.2 →
        (machine.rule p.2 n.2).isNone = true := by decide +kernel
  have off := check (i,a) live.2.1 (j,b) live.2.2.1 live
  simp [selected] at off

/-- The remaining NFRC− is still connected to pin 0. No fuel and no change
    of presentation can yield a root term on the stalled physical net. -/
theorem stopped_unreadable (v : Term) : ¬ readsDecorated (graphOf stopped) v := by
  rintro ⟨raw,base,pres,decoration,read⟩
  cases decoration with
  | core labels =>
    have eq := congrArg LocalRequestReflection.eraseGraph pres
    change graphOf (LocalRequestReflection.erase (LocalRequestMachine.decorate base labels)) =
      graphOf (LocalRequestReflection.erase stopped) at eq
    rw [LocalRequestReflection.erase_decorate] at eq
    have baseRead : GraphReadsRoot (graphOf base) v := read
    rw [eq] at baseRead
    obtain ⟨fuel,ok⟩ := (baseRead : ReadsRoot (LocalRequestReflection.erase stopped) v)
    have absent : Readback.readAt (LocalRequestReflection.erase stopped) fuel [] (.pin 0) = none := by
      cases fuel <;> rfl
    rw [absent] at ok
    contradiction
  | insert _ _ _ _ _ _ _ _ _ m => exact nomatch m

/-- A maximal physical schedule on a closed normalizing term which delivers
    no root term. The same outcome is independent of the graph representative. -/
theorem unreadable_outcome :
    source.NormalFormOf (.lam (.var 0)) ∧
    Schedule.MaximalRun (PhysStep machine) (graphOf initial) (some (7,graphOf stopped)) ∧
    ∀ v, ¬ readsDecorated (graphOf stopped) v := by
  obtain ⟨xs,first,n⟩ := reachable.labels
  obtain ⟨ys,second,m⟩ := remaining_reachable.labels
  have full := (first.append second).steps
  rw [List.length_append,n,m] at full
  exact ⟨normalizes,.finite full stopped_terminal,stopped_unreadable⟩

theorem not_meetsSpec (meaning : Paired) (o : Oracle) (I : Interpretation Record Empty)
    (read : Observer Record Empty) (F : Cost.Bound) : ¬ MeetsSpec meaning o implementation I read F := by
  rintro ⟨_,_,sim,_,_⟩
  exact not_enabledTotal sim.enabled

end S8S10.PortOrigin.ThreeUseLocalDomain
