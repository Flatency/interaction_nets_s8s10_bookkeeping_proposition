import S8S10.CompiledForkBeta
import S8S10.SourceDisjointHistory

namespace S8S10.PortOrigin.CompiledForkBeta

open Compiler.CompiledForks (Origin rootLookup)
open Development (Marked)
open GroupedRequestOrigins
open Source (Addr subtermAt)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial step run)
open SourceDisjointHistory (Apart)

private theorem mark_inside (t : Marked) (cut p : Addr) :
    markAt t (cut ++ p) = (subtree t cut).bind (fun b => markAt b p) := by
  induction cut generalizing t with
  | nil => simp [subtree]
  | cons edge tail ih =>
    cases t <;> cases edge <;> first | rfl | exact ih _

/-- A single producer, selected RHS slot and compiler subtree determine the
    output history before the independent source prefix is chosen. Both
    orders actually contract and yield the same entire marked source term. -/
theorem independent_fork_path {A : Placement} {src actual payload : Term} {id : Nat} {d : Origin}
    {cut inner : Addr} (fork : rootLookup A src id = some d)
    (owner : d.owner = cut ++ [.fn]) (redex : subtermAt src cut = some (.app (.lam d.body) actual))
    (lambda : subtermAt actual inner = some (.lam payload)) :
    ∃ q early, GroupedRequestMachine.rootRequest A src id = some q ∧ step (initial src) cut = some early ∧
      ∀ branch : Bool,
        let arm := if branch then d.right else d.left
        let object := History.source ((cut ++ [.arg]) ++ inner)
        let address := fun (use : Addr × Endpoint) => d.owner ++ .body :: use.1
        ∃ first, localNewborn .lam .dupNeg (some (.syntax object)) (some (.fork q))
            ((nativeRhs false .lam .dupNeg).getD default) branch.toNat = some (.syntax first) ∧
          ∀ path part, subtreeOn arm path = some part → ∃ out,
            descend address (.source d.owner) arm first path = some (part,out) ∧
            ∀ moves late, (∀ p ∈ moves, Apart p cut) → run (initial src) moves = some late →
              ∃ joined, step late cut = some joined ∧ run early moves = some joined ∧
                (part.uses.map Prod.fst).mapM (fun p => markAt joined (cut ++ (p ++ inner))) = some out.marks := by
  obtain ⟨q,early,req,fired,next⟩ := initial_fork_path fork owner redex lambda
  refine ⟨q,early,req,fired,fun branch => ?_⟩
  obtain ⟨first,birth,desc⟩ := next branch
  refine ⟨first,birth,fun path part selected => ?_⟩
  obtain ⟨out,routed,marks⟩ := desc path part selected
  refine ⟨out,routed,fun moves late apart legal => ?_⟩
  obtain ⟨joined,replayed,delayed⟩ := SourceDisjointHistory.run_exchange apart legal fired
  have untouched := SourceDisjointHistory.run_subtree apart replayed
  have reads (p : Addr) : markAt joined (cut ++ (p ++ inner)) = markAt early (cut ++ (p ++ inner)) := by
    rw [mark_inside joined,mark_inside early,untouched]
  exact ⟨joined,delayed,replayed,by simpa only [reads] using marks⟩

end S8S10.PortOrigin.CompiledForkBeta
