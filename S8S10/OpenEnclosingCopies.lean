import S8S10.SourceEventOrigins
import S8S10.OpenLocalHistory

namespace S8S10.PortOrigin.OpenEnclosingCopies

open Source (Addr binderAt)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open FiniteSourceHistory (Reach run step initial)
open SourceEventOrigins (read)

/-- Inspect only the constructors and indices at the inner redex under Y.
    In particular this recognizer never reads a wire after the contraction. -/
def shape (s : Development.Marked) (owner : Addr) : Bool :=
  match subtree s (owner ++ [.body]) with
  | some (.app _ (.lam _ (.app _ (.var _ 0) (.var _ 0))) (.lam _ (.var _ 1))) => true
  | _ => false

def arm (j : Bool) : Addr := [if j then .arg else .fn]

/-- For arbitrary prior reductions and marks, firing the recognized redex
    produces two variables of different provenance bound to the same Y. -/
theorem copies (before : Reach (initial t) s) (seen : shape s owner = true)
    (fire : step s (owner ++ [.body]) = some u) (index : markAt s owner = some m) (j : Bool) :
    let cut := owner ++ [.body]
    binderAt s.erase (cut ++ [.arg,.body]) = some owner ∧
    binderAt u.erase (cut ++ (arm j ++ [.body])) = some owner ∧
    read s u (cut ++ (arm j ++ [.body])) = some [cut ++ .fn :: .body :: arm j,cut ++ [.arg,.body]] ∧
    read s u owner = some [owner] := by
  unfold shape at seen
  split at seen
  next ap lam appMark l r z y h =>
    cases j
    · exact SourceEventOrigins.enclosing (gap := []) before fire h (by rfl) (by rfl)
        (show markAt (.app appMark (.var l 0) (.var r 0)) [.fn] = some l from rfl)
        (show markAt (.lam z (.var y 1)) [.body] = some y from rfl) index
    · exact SourceEventOrigins.enclosing (gap := []) before fire h (by rfl) (by rfl)
        (show markAt (.app appMark (.var l 0) (.var r 0)) [.arg] = some r from rfl)
        (show markAt (.lam z (.var y 1)) [.body] = some y from rfl) index
  next _ _ => contradiction

def preMoves : Option Bool → List Addr
  | none => []
  | some _ => [[]]

def ownerAt : Option Bool → Addr
  | none => Source.originalY
  | some i => Source.copyY i

/-- Real inner steps on the open-misbinding input. Choose the original redex
    before the outer beta or either of its two copies immediately afterwards. -/
theorem open_source (order : Option Bool) :
    let owner := ownerAt order
    let cut := owner ++ [.body]
    ∃ s u, run OpenLocalHistory.initial (preMoves order) = some s ∧ step s cut = some u ∧
      (∀ j, binderAt u.erase (cut ++ (arm j ++ [.body])) = some owner ∧
        read s u (cut ++ (arm j ++ [.body])) = some [cut ++ .fn :: .body :: arm j,cut ++ [.arg,.body]]) ∧
      read s u owner = some [owner] := by
  let owner := ownerAt order
  let cut := owner ++ [.body]
  have ready : ((run OpenLocalHistory.initial (preMoves order)).bind fun s =>
      (step s cut).bind fun _ => (markAt s owner).map fun _ => shape s owner) = some true := by
    cases order with
    | none => decide
    | some i => cases i <;> decide
  obtain ⟨s,pre,rest⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨u,fire,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,located,seen⟩ := Option.map_eq_some_iff.mp rest
  have both := copies (t := Source.openSource) (FiniteSourceHistory.reach_of_run pre) seen fire located
  exact ⟨s,u,pre,fire,fun j => ⟨(both j).2.1,(both j).2.2.1⟩,(both false).2.2.2⟩

end S8S10.PortOrigin.OpenEnclosingCopies
