import S8S10.MixedLateBinding

namespace S8S10.PortOrigin.MixedCopyCoordinates

open Branch (body fn arg)
open Source (Addr)
open Development (Mark Marked)
open MixedLateBinding (marked binderPath varPath)
open MixedGroupedCounterexample (source placement nf)

private def d : Addr := [body,fn,arg,arg]
private def useAt (b : Bool) := d ++ [body,if b then arg else fn]
private def bBinder : Addr := [body,fn,arg,fn,body,body]
private def bVariable := bBinder ++ [body,arg,arg]

def fork : SourceForkRequests.Request := ⟨d,useAt true,[useAt false],[useAt true]⟩

theorem source_fork : SourceForkRequests.lookup placement source 15 = some fork := by decide +kernel
theorem lexical_split : SourceForkRequests.Truth source fork := SourceForkRequests.truth source_fork

/-- Project a marked substitution history onto the use sites of one
    lexical fork, keeping their order and forgetting other substitutions. -/
def branchAt (q : SourceForkRequests.Request) (use : Addr) : Option Bool :=
  if use ∈ q.left then some false else if use ∈ q.right then some true else none

def itinerary (q : SourceForkRequests.Request) (m : Mark) : List Bool := m.copies.filterMap (branchAt q)

theorem inserted_itinerary (q : SourceForkRequests.Request) (use object : Mark) :
    itinerary q (Lineage.inserted use object) =
      itinerary q use ++ (branchAt q use.origin).toList ++ itinerary q object := by
  cases h : branchAt q use.origin <;> simp [itinerary,Lineage.inserted,h]

private def atWord (t : Marked) (p : Addr) :=
  (RepeatedSource.markAt t p).map (itinerary fork)

private def firstEvent := [body,fn,arg]
private def splitEvent := [body,fn,arg,body,body]
private def initialTree := Development.run source []

/-- The first beta supplies D to B. At the second beta, the two actual
    occurrences of x in D insert opposite fork bits into copies of g x. -/
theorem first_split : ∃ before after,
    FiniteSourceHistory.step initialTree firstEvent = some before ∧
    FiniteSourceHistory.step before splitEvent = some after ∧
    (RepeatedSource.markAt before (splitEvent ++ [fn])).map Mark.origin = some d ∧
    ∀ side, let use := if side then arg else fn
      (RepeatedSource.markAt before (splitEvent ++ [fn,body,use])).map Mark.origin = some (useAt side) ∧
      atWord after (splitEvent ++ [use]) = some [side] := by
  let a := (FiniteSourceHistory.step initialTree firstEvent).getD initialTree
  let b := (FiniteSourceHistory.step a splitEvent).getD initialTree
  refine ⟨a,b,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro side
  cases side <;> decide +kernel

/-- The other development is a leftmost-outermost source derivation.
    Its concrete substitution histories are longer. -/
def leftMoves : List Addr := [
  [body,fn],[body,fn,fn],[body,fn],[body],[body],[body,fn,fn],[body,fn],[body],[body],[body,fn],
  [body,fn,arg,fn],[body,fn,arg],[body,fn,arg,body],[body,fn,arg,body,fn],[body,fn,arg,body,arg],
  [body,arg],[body,arg,arg,fn],[body,arg,arg],[body,arg,arg,body],[body,arg,arg,body,fn],[body,arg,arg,body,arg]]

private def other := FiniteSourceHistory.run initialTree leftMoves
private theorem other_ok : other.isSome := by decide +kernel
def leftMarked := other.get other_ok

theorem left_development : FiniteSourceHistory.run initialTree leftMoves = some leftMarked ∧
    leftMarked.erase = nf := ⟨(Option.some_get other_ok).symm,by decide +kernel⟩

/-- One-based positions of contractions of residuals of the original D.
    Both the current binder mark and the legal beta step are checked. -/
def forkEvents (q : SourceForkRequests.Request) : Marked → Nat → List Addr → Option (List Nat)
  | _,_,[] => some []
  | t,i,p::ps => do
    let binder ← RepeatedSource.markAt t (p ++ [fn])
    let rest ← forkEvents q (← FiniteSourceHistory.step t p) (i+1) ps
    return if binder.origin == q.owner then i :: rest else rest

theorem dynamic_contractions :
    forkEvents fork initialTree 1 MixedLateBinding.moves = some [2] ∧
    forkEvents fork initialTree 1 leftMoves = some [5,9,13,19] := by decide +kernel

def tree (leftFirst : Bool) : Marked := if leftFirst then leftMarked else marked

/-- Select all residuals by their birth occurrence in B, and uses of
    each residual by the ordinary de Bruijn binding of the current term. -/
def origins (t : Marked) (birth : Addr) : List Addr :=
  (FiniteSourceHistory.addresses t).filter fun p =>
    (RepeatedSource.markAt t p).any fun m => m.origin == birth

def uses (t : Marked) (binder : Addr) :=
  (origins t bVariable).filter fun p => Source.binderAt t.erase p == some binder

theorem residuals (leftFirst row : Bool) :
    origins (tree leftFirst) bBinder = [binderPath false,binderPath true] ∧
    uses (tree leftFirst) (binderPath row) = [varPath row false,varPath row true] := by
  cases leftFirst <;> cases row <;> decide +kernel

def firstDifference : List Bool → List Bool → Option Nat
  | x::xs,y::ys => if x == y then (firstDifference xs ys).map (·+1) else some 0
  | _,_ => none

/-- The row test compares the two binder histories. The column test only
    inspects the two bound occurrences of the first binder. The other
    binder's uses play no part in selecting either position. -/
def axes (t : Marked) : Option (Nat × Nat) := do
  let [a,b] := origins t bBinder | none
  let [x,y] := uses t a | none
  return (← firstDifference (← atWord t a) (← atWord t b),
    ← firstDifference (← atWord t x) (← atWord t y))

def rowAt (t : Marked) (p : Addr) : Option Bool := do
  let (i,_) ← axes t
  (← atWord t p)[i]?

def coordinates (t : Marked) (p : Addr) : Option (Bool × Bool) := do
  let (i,j) ← axes t
  let bits ← atWord t p
  return (← bits[i]?,← bits[j]?)

theorem axis_positions : axes marked = some (1,6) ∧ axes leftMarked = some (2,20) := by decide +kernel

/-- Both source developments give the same row and column, even though
    they select the discriminating uses at different history positions.
    The second row independently exercises the column test. -/
theorem source_coordinates (leftFirst row col : Bool) :
    rowAt (tree leftFirst) (binderPath row) = some row ∧
    coordinates (tree leftFirst) (varPath row col) = some (row,col) := by
  cases leftFirst <;> cases row <;> cases col <;> decide +kernel

theorem binding_iff_row (leftFirst row col owner : Bool) :
    Source.binderAt (tree leftFirst).erase (varPath row col) = some (binderPath owner) ↔
      (coordinates (tree leftFirst) (varPath row col)).map Prod.fst = rowAt (tree leftFirst) (binderPath owner) := by
  rw [(source_coordinates leftFirst row col).2,(source_coordinates leftFirst owner col).1]
  cases leftFirst <;> cases row <;> cases col <;> cases owner <;> decide +kernel

end S8S10.PortOrigin.MixedCopyCoordinates
