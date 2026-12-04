import S8S10.IdentityForkSourceTable
import S8S10.ThreeUseResidualBindings

namespace S8S10.PortOrigin.ForkSocketRead

open Compiler.CompiledForks (Origin rootLookup)
open GroupedRequestMachine (absoluteUses)
open Source (Addr)
open RepeatedRecognition (atBirth survived)
open ThreeUseResidualBindings (pairBirth)

/-- Relative to the producing interaction, follow a front's actual principal
    and auxiliary wires in the LAM-copy patch to the old lambda auxiliary and
    to the branch of the requesting fork respectively. -/
def ports (d : Origin) (object : Addr) (slot : Nat) (arm : Bool) : Option (List Lineage.Port) := do
  let rhs ← nativeRhs false .lam .dupNeg
  let .front aux order ← GroupedRequestOrigins.route rhs false .lam slot | none
  let side ← match aux with
    | 0 => some LamSide.binder
    | 1 => some LamSide.body
    | _ => none
  return (absoluteUses d (order.get arm)).map (IdentityGroupObservation.port object side)

theorem ports_layout (d : Origin) (object : Addr) (arm : Bool) :
    ports d object 2 arm = some ((absoluteUses d arm).map (IdentityGroupObservation.port object .binder)) ∧
    ports d object 3 arm = some ((absoluteUses d arm).map (IdentityGroupObservation.port object .body)) := by
  cases arm <;> exact ⟨rfl,rfl⟩

/-- Delaying the meeting preserves the producer until one of the principals
    is consumed. Earlier incarnations of a reused address are excluded. -/
theorem history (hit : pairBirth p n past = some (f,older)) :
    ∃ later, past = later ++ f :: older ∧ (∀ e ∈ later, survived e p n) ∧ atBirth f p n := by
  induction past with
  | nil => contradiction
  | cons e past ih =>
    unfold pairBirth at hit
    split at hit
    · cases hit
      exact ⟨[],rfl,by simp,by assumption⟩
    · split at hit
      · obtain ⟨later,eq,kept,born⟩ := ih hit
        exact ⟨e :: later,by simp [eq],fun a ha =>
          (List.mem_cons.mp ha).elim (fun same => same ▸ by assumption) (kept a),born⟩
      · contradiction

def table (r : RefState) (f : Frame) (p n : Nat) (cut : Addr) (d : Origin)
    (moves : List Addr) (windows : List ReferenceWindows.WindowAt) (i j : Bool) : Option (List SourceWindowBinding.Wire) := do
  let pos ← ports d (cut ++ [.arg]) (p - f.before.nextId) i
  let neg ← ports d (cut ++ [.arg]) (n - f.before.nextId) j
  ReferenceWindows.readGroups r moves windows pos neg

theorem table_eq (hit : pairBirth p n past = some (f,older)) :
    table r f p n cut d moves windows = IdentityForkSourceTable.table r cut d moves windows := by
  obtain ⟨_,_,_,born⟩ := history hit
  obtain ⟨_,_,hp,hn⟩ := RepeatedRecognition.atBirth_layout.mp born
  have pos : p - f.before.nextId = 2 := by omega
  have neg : n - f.before.nextId = 3 := by omega
  funext i j
  simp only [table,pos,neg,(ports_layout d _ i).1,(ports_layout d _ j).2]
  rfl

end S8S10.PortOrigin.ForkSocketRead
