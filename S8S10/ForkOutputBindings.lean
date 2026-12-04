import S8S10.LexicalSubterm
import S8S10.CompiledForkHistory
import S8S10.CompiledForkCells

namespace S8S10.PortOrigin.ForkOutputBindings

open Source (Addr subtermAt binderAt)
open Development (Marked Mark)
open FiniteSourceHistory (step run initial)
open RepeatedLocalHistory (subtree)
open Compiler.CompiledForks (rootLookup)
open CompilerForkPath (arm)
open GroupedRequestOrigins (Request History)
open GroupedRequestMachine (Record Node rootRequest)
open SourceDisjointHistory (Apart)
open CompiledForkBeta (stamp)

variable {id : Nat}

/-- Follow the fan auxiliary to the copy's binder or body port and read
    its syntax record from the actual output net of the local rule. -/
def copyAt (rhs : Net Node) (side : LamSide) (branch : Bool) : Option History := do
  let binder := side = .binder
  let slot := if binder then 2 else 3
  let .port copy aux ← Readback.mate (GroupedRequestMachine.erase rhs) (.port slot (branch.toNat+1)) | none
  guard (aux == if binder then 1 else 2)
  let some (.core .lam (some (.syntax h))) := rhs.nodes.lookup copy | none
  return h

def copyRule (q : Request) (object : Addr) :=
  GroupedRequestMachine.rule (.core .lam (some (.syntax (.source object)))) (.core .dupNeg (some (.fork q)))

private theorem copy_rule_ports (q : Request) (object : Addr) :
    ∃ patch, copyRule q object = some patch ∧ ∀ side branch,
      copyAt patch.rhs side branch = some (q.through branch (.source object)) := by
  refine ⟨_,rfl,?_⟩
  intro side branch
  cases side <;> cases branch <;> rfl

/-- For an input compiler fork the copied lambda has one use stamp
    per source occurrence. Check its origin and strip the binder's body path. -/
def relativeUse (base object : Addr) (m : Mark) : Option Addr := do
  guard (m.origin == object)
  let [p] := m.copies | none
  guard (base.isPrefixOf p)
  return p.drop base.length

def positions (rhs : Net Node) (base object : Addr) (side : LamSide) (branch : Bool) : Option (List Addr) := do
  let history ← copyAt rhs side branch
  history.marks.mapM (relativeUse base object)

private theorem recover (base object : Addr) (uses : List Addr) :
    (uses.map (fun v => (⟨object,[base ++ v]⟩ : Mark))).mapM (relativeUse base object) = some uses := by
  induction uses with
  | nil => rfl
  | cons v vs ih =>
    simp [List.mapM_cons,relativeUse,ih,guard]

theorem positions_at (fork : rootLookup A src id = some d) (req : rootRequest A src id = some q)
    (physical : copyRule q object = some patch) (side : LamSide) (branch : Bool) :
    positions patch.rhs (d.owner ++ [.body]) object side branch = some (arm d branch) := by
  obtain ⟨_,hit,ports⟩ := copy_rule_ports q object
  cases Option.some.inj (hit.symm.trans physical)
  obtain ⟨d',same,parent,_,groups⟩ := GroupedRequestMachine.rootRequest_lexical req
  have eq : d' = d := Option.some.inj (same.symm.trans fork)
  subst d'
  have marks := GroupedRequestOrigins.through_marks_single (object := .source object)
    (owner := ⟨d.owner,[]⟩) (base := ⟨object,[]⟩) q branch
    (by rw [parent]; rfl) (by rfl)
  unfold positions
  rw [ports]
  change (q.through branch (.source object)).marks.mapM _ = _
  rw [marks,(groups branch).1]
  have paths : GroupedRequestMachine.absoluteUses d branch =
      (arm d branch).map ((d.owner ++ [.body]) ++ ·) := by
    unfold GroupedRequestMachine.absoluteUses arm
    rw [List.map_map]
    exact List.map_congr_left fun x _ => (List.append_assoc d.owner [Branch.body] x.1).symm
  rw [paths,List.map_map]
  exact recover (d.owner ++ [.body]) object (arm d branch)

end S8S10.PortOrigin.ForkOutputBindings
