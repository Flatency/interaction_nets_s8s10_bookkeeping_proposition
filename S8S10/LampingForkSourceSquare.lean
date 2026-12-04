import S8S10.LampingReadingObstructions

namespace S8S10.PortOrigin.LampingForkSourceSquare

open Lamping
open Development (Marked)
open Source (Addr binderAt)
open FiniteSourceHistory (initial step addresses run)
open LampingProjection (encode direction)
open LampingReadingObstructions.EmptyDiagonal (source contact pair)
open LampingProducerPorts (event binderEvent variableAddress positive)
open LampingResidualOrigins (wire)

/-- Try the negative fork at its own binder's substitution. Its auxiliary
    selects the substituted occurrence (the first parent of a copied node).
    The positive port is still interpreted at its producer's substitution. -/
def forkStage (t : Term) (moves : List Lambda.Path) (g : Net Tag) (s : Marked)
    (key : ProducerBindingTransport.Key) : Option LampingPrefixObservation.Stage := do
  let (p,u) ← event g s key.1
  let .fork fork ← DynamicBinderPorts.decode g key.2 | none
  let (q,z) ← binderEvent s fork.owner
  let f ← LampingProjection.familyAt (encode t) moves (p.map direction)
  let h ← LampingProjection.familyAt (encode t) moves (q.map direction)
  let xs := LampingPrefixObservation.tail (encode s.erase) (p.map direction) (encode u.erase) f h
  let ys := LampingPrefixObservation.tail (encode s.erase) (q.map direction) (encode z.erase) h f
  return ⟨s,u,z,xs,ys⟩

def sourceUse (st : LampingPrefixObservation.Stage) (v lam : Addr) : Option Addr := do
  let parents ← wire st.right st.rightTail v lam
  let [fromUse,_] ← SourceEventOrigins.read st.before st.right parents.1.1 | none
  return fromUse

def forkCells (g : Net Tag) (key : ProducerBindingTransport.Key) (st : LampingPrefixObservation.Stage)
    (i j : Bool) : Option (List (Addr × Addr)) := do
  let .fork fork ← DynamicBinderPorts.decode g key.2 | none
  let pos ← positive g st.left key.1 i
  let use ← variableAddress st.before (fork.uses.get j)
  let term ← st.endpoint
  return LampingJoinedPorts.boundRows term fun v lam =>
    LampingJoinedPorts.accepts st.before st.left pos st.leftTail v lam && sourceUse st v lam == some use

def forkTable (t : Term) (moves : List Lambda.Path) (g : Net Tag) (s : Marked)
    (key : ProducerBindingTransport.Key) (i j : Bool) : Option (List (Addr × Addr)) := do
  forkCells g key (← forkStage t moves g s key) i j

def binder (i : Bool) : Addr := [if i then .arg else .fn]
def variableAt (i j : Bool) : Addr := binder i ++ [.body,if j then .arg else .fn]

def cells : LampingContactReadings.Table := fun i j => some [(variableAt i j,binder i)]

/-- Recover the four rows from the very same producer key as the failed
    query. Neither the bit nor the expected binding pairs enter forkTable. -/
theorem four_ports : forkTable source [] contact.initialNet (initial source) pair = cells := by
  funext i j; cases i <;> cases j <;> decide +kernel

theorem choice : BindingChoice.select (forkTable source [] contact.initialNet (initial source) pair) = some false := by
  rw [four_ports]; decide +kernel

private def outer : Addr := []
private def inner : Addr := [.arg,.body]
private def outerReduct := (step (initial source) outer).get (by decide +kernel)
private def innerReduct := (step (initial source) inner).get (by decide +kernel)

theorem events_from_ports :
    event contact.initialNet (initial source) pair.1 = some (outer,outerReduct) ∧
    (do let .fork fork ← DynamicBinderPorts.decode contact.initialNet pair.2 | none
        binderEvent (initial source) fork.owner) = some (inner,innerReduct) := by decide +kernel

/-- The two finite developments have different lengths and can have
    different copy words. The common lambda term is Ω. -/
theorem developments :
    (run (initial source) [outer,[.fn,.body],[.arg,.body]]).map Marked.erase = some ReferenceExamples.omega ∧
    (run (initial source) [inner,outer]).map Marked.erase = some ReferenceExamples.omega ∧
    run (initial source) [outer,[.fn,.body],[.arg,.body]] ≠ run (initial source) [inner,outer] := by decide +kernel

private theorem projected :
    ∃ graph : AG.ActualNet (AG.Boundary (encode source)),
      AG.GraphReachable (AG.ActualNet.initial (encode source)) graph ∧
      AG.Matches graph.net (.inl ()) (encode ReferenceExamples.omega) := by
  have x := LampingProjection.beta_at (show step (initial source) outer = some outerReduct from (Option.some_get _).symm)
  have y := LampingProjection.beta_at (show step (initial source) inner = some innerReduct from (Option.some_get _).symm)
  rw [FiniteSourceHistory.initial_erase] at x y
  have ct := (LampingProjection.index_scoped source 0).mpr LampingReadingObstructions.EmptyDiagonal.closed
  obtain ⟨F,G,dst,atF,atG,w,_,_⟩ := LampingJoinedPorts.current_window ct (Lambda.CompleteDerivation.nil _) x y
  have ft : LampingProjection.familyAt (encode source) [] (outer.map direction) = some [outer.map direction] := by decide +kernel
  have gt : LampingProjection.familyAt (encode source) [] (inner.map direction) = some [inner.map direction] := by decide +kernel
  cases Option.some.inj (atF.symm.trans ft)
  cases Option.some.inj (atG.symm.trans gt)
  have e := w.afterRight.endpoint (LampingProjection.developSelection _ _)
  have finalEq : dst = encode ReferenceExamples.omega := e.trans (by rfl)
  exact ⟨w.graph,w.reachable,finalEq ▸ w.matching⟩

/-- Every cell is the lexical binding loop at the indicated port in a
    single graph reachable from the initial Lamping graph of this source.
    The reverse implication also checks the exclusions, e.g. cross-binder
    queries, within the individual cell. -/
theorem graph_bindings :
    ∃ graph : AG.ActualNet (AG.Boundary (encode source)),
      AG.GraphReachable (AG.ActualNet.initial (encode source)) graph ∧
      ∀ i j v b, (∃ ws, forkTable source [] contact.initialNet (initial source) pair i j = some ws ∧ (v,b) ∈ ws) ↔
        v = variableAt i j ∧ ∃ edges, LampingBindingCursor.LexicalLoop graph.net (.inl ()) v b edges := by
  obtain ⟨graph,reach,matchΩ⟩ := projected
  refine ⟨graph,reach,?_⟩
  intro i j v b
  have bound : binderAt ReferenceExamples.omega (variableAt i j) = some (binder i) := by
    cases i <;> cases j <;> decide +kernel
  rw [four_ports]
  simp only [cells,Option.some.injEq,exists_eq_left',List.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,(LampingBindingCursor.binding_iff matchΩ).mp bound⟩
  · rintro ⟨rfl,path⟩
    exact ⟨rfl,Option.some.inj (((LampingBindingCursor.binding_iff matchΩ).mpr path).symm.trans bound)⟩

end S8S10.PortOrigin.LampingForkSourceSquare
