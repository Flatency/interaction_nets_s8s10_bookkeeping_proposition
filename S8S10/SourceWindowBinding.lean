import S8S10.FiniteSourceHistory
import S8S10.FanFiniteExchange
import S8S10.BindingChoice

namespace S8S10.PortOrigin.SourceWindowBinding

open Development (Mark Marked)
open Source (Addr)
open Lineage (Port Input)

/-- Addresses are relative to the observed subtree; its actual root mark
    distinguishes windows with identical local syntax in the examples. -/
structure Wire where
  root : Mark
  occurrence : Addr
  binder : Addr
  deriving DecidableEq, Repr

private def matchesMark (port : Port) (m : Mark) : Bool :=
  let origin := match port.side with
    | .binder => port.target.origin
    | .body => port.target.origin ++ [.body]
  m.origin == origin && Qualified.hasSegment (Lineage.inserted port.request port.target).copies m.copies

private def readAt (pos neg : Port) (t : Marked) (v : Addr) : Option Wire := do
  let b ← Source.binderAt t.erase v
  let use ← RepeatedSource.markAt t v
  let owner ← RepeatedSource.markAt t b
  guard (matchesMark neg use && matchesMark pos owner)
  return ⟨← RepeatedSource.markAt t [],v,b⟩

def inWindow (pos neg : Port) (t : Marked) : List Wire :=
  (FiniteSourceHistory.addresses t).filterMap (readAt pos neg t)

/-- The only lexical wire of a marked identity connects its body occurrence
    to the root binder. Both port histories must match that same copy. -/
theorem identity_window (object use p n : Addr) :
    inWindow ⟨⟨object,[]⟩,.binder,⟨p,[]⟩⟩ ⟨⟨object,[]⟩,.body,⟨n,[]⟩⟩
      (.lam ⟨object,[use]⟩ (.var ⟨object ++ [.body],[use]⟩ 0)) =
      if p = use ∧ n = use then [⟨⟨object,[use]⟩,[.body],[]⟩] else [] := by
  have root : Source.binderAt (.lam (.var 0)) [] = none := rfl
  have body : Source.binderAt (.lam (.var 0)) [.body] = some [] := rfl
  by_cases hp : p = use <;> by_cases hn : n = use <;>
    simp [inWindow,FiniteSourceHistory.addresses,readAt,Marked.erase,root,body,
      RepeatedSource.markAt,matchesMark,Lineage.inserted,Qualified.hasSegment,List.isPrefixOf,hp,hn,guard]

/-- Partial interpretation for a binder front meeting the front of a lambda
    with a variable as its original body. Every saved subtree is searched. -/
def read (source : Term) (saved : Option (List Marked)) (positive negative : Option Port) :
    Option (List Wire) := do
  let ts ← saved
  let p ← positive
  let n ← negative
  guard (p.side == .binder && n.side == .body)
  let some (.lam _) := Source.subtermAt source p.target.origin | none
  let some (.lam (.var _)) := Source.subtermAt source n.target.origin | none
  return ts.flatMap (inWindow p n)

def probe (I : Input) (saved : Option (List Marked)) (r : RefState) (p n : Nat) (i j : Bool) :=
  read I.source saved (Lineage.atPort I ⟨r⟩ p i) (Lineage.atPort I ⟨r⟩ n j)

theorem lexical (h : wire ∈ inWindow p n t) :
    Source.binderAt t.erase wire.occurrence = some wire.binder ∧
    RepeatedSource.markAt t [] = some wire.root := by
  obtain ⟨v,_,hv⟩ := List.mem_filterMap.mp h
  unfold readAt at hv
  obtain ⟨b,hb,hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨_,_,hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨_,_,hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨_,_,hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨root,hr,eq⟩ := Option.bind_eq_some_iff.mp hv
  cases eq
  exact ⟨hb,hr⟩

/-- The four observations determine the native patch uniquely whenever
    their inhabited cells are exactly its routes. The off-diagonal cell
    distinguishes the two candidate patches. -/
theorem select_routes {table : Bool → Bool → Option (List Wire)} (d : Bool)
    (wire : Bool → Bool → Wire)
    (observed : ∀ i j, table i j = some (if Patch.supports d i j then [wire i j] else [])) :
    BindingChoice.select table = some d := by
  apply BindingChoice.select_by_occupancy
  · intro i j
    rw [observed]
    rfl
  · intro i j
    unfold BindingChoice.binding
    rw [observed]
    cases Patch.supports d i j <;> simp

open FanResidualReplay (Run Exchanges residualId endpoint)

/-- The common marked-subtree observer commutes with a finite exchange at
    both principals at once. The right-hand pair is obtained from the net. -/
theorem exchanged (pre : Schedule.Steps (RefStep o) k ⟨I.net,[]⟩ a)
    (reg : FanNativeWires.Regular a.net) (edits : Exchanges I a xs ws ys)
    (run : Run I a xs l) (active : ActiveAt nativeSignature l.net p n .dupPos .dupNeg) :
    let t := endpoint I a ys
    let p' := residualId I a ws p
    let n' := residualId I a ws n
    ActiveAt nativeSignature t.net p' n' .dupPos .dupNeg ∧
      ∀ saved, probe I saved t p' n' = probe I saved l p n := by
  have pair := FanResidualReplay.finite_exchange_pair pre reg edits run active
  refine ⟨pair.active,fun saved => ?_⟩
  funext i j
  simp only [probe,← (pair.ports i).1,← (pair.ports j).2]

end S8S10.PortOrigin.SourceWindowBinding
