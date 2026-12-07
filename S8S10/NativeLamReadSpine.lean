import S8S10.NativeLamReadTraceCompose

/-! Finite unary reader paths. Only actual follow/lambda equations and a
terminal binder position are used; no target read or checker is a premise. -/
namespace S8S10.PortOrigin.NativeLamReadSpine

open NativeReadCorridorTransfer (Move)
open NativeRelationalRead (Point step read reposition under)
open NativeBalancedFanRead (positions)

/-- Owners are stored in final lexical-environment order, as in Trace. -/
inductive Spine (m : Move K) : Point K → List Nat → Point K → Prop where
  | refl : Spine m p [] p
  | follow (move : step m p = (.follow e,ctx))
      (tail : Spine m (reposition p (e,ctx)) owners z) : Spine m p owners z
  | lam (move : step m p = (.abstraction n,ctx))
      (tail : Spine m (under p n ctx) owners z) : Spine m p (owners ++ [n]) z

/-- Forget the unary restriction while preserving every actual event. -/
theorem Spine.toTrace (path : Spine m p owners z) :
    NativeLamReadTrace.Trace m p owners z := by
  induction path with
  | refl => exact .refl
  | follow move _ ih => exact .follow move ih
  | lam move _ ih => exact .lam move ih

theorem Spine.environment (path : Spine m p owners z) : z.env = owners ++ p.env :=
  path.toTrace.environment

/-- Add exactly the number of lambda layers visited by the spine. -/
def lams : Nat → Term → Term
  | 0,t => t
  | n+1,t => .lam (lams n t)

/-- A terminal unique binder position constructs a complete successful read.
Transparent hops consume fuel but do not add source lambda layers. -/
theorem Spine.complete (path : Spine m p owners z)
    (terminal : step m z = (.binder owner,next))
    (index : positions z.env owner = [i]) :
    ∃ fuel, read m fuel p = some (lams owners.length (.var i)) := by
  induction path with
  | refl =>
    refine ⟨1,?_⟩
    simp only [List.length_nil,lams,NativeRelationalRead.read,NativeReadCorridorTransfer.read,
      NativeBalancedFanRead.decode.eq_2,terminal,index]
  | follow move _ ih =>
    obtain ⟨fuel,hit⟩ := ih terminal index
    refine ⟨fuel+1,?_⟩
    simpa only [NativeRelationalRead.read,NativeReadCorridorTransfer.read,NativeBalancedFanRead.decode.eq_2,move]
      using hit
  | lam move _ ih =>
    obtain ⟨fuel,hit⟩ := ih terminal index
    refine ⟨fuel+1,?_⟩
    simpa only [List.length_append,List.length_singleton,lams,NativeRelationalRead.read,
      NativeReadCorridorTransfer.read,NativeBalancedFanRead.decode.eq_2,move,Option.map_some]
      using congrArg (Option.map Term.lam) hit

private theorem read_unique (left : read m k p = some a) (right : read m l p = some b) : a = b := by
  have one := NativeReadCorridorTransfer.mono left (Nat.le_max_left k l)
  have two := NativeReadCorridorTransfer.mono right (Nat.le_max_right k l)
  exact Option.some.inj (one.symm.trans two)

/-- Every successful read along a unary spine has the constructed shape.
The terminal singleton is inferred from old success, not supplied separately. -/
theorem Spine.read_shape (path : Spine m p owners z)
    (terminal : step m z = (.binder owner,next))
    (hit : read m fuel p = some term) :
    ∃ i, positions z.env owner = [i] ∧ term = lams owners.length (.var i) := by
  classical
  obtain ⟨remaining,body,seen⟩ := path.toTrace.readable hit
  obtain ⟨i,index,_⟩ := NativeLamPathEnvironment.binder_singleton terminal seen
  obtain ⟨_,canonical⟩ := path.complete terminal index
  exact ⟨i,index,read_unique hit canonical⟩

/-- Old and new finite unary paths may have different transparent hops,
contexts and owner numbers. Equal entered-lambda counts and equal terminal
position lists suffice to transfer any old success with the same term. -/
theorem Spine.forward (old : Spine l p owners z) (new : Spine r q owners' z')
    (count : owners.length = owners'.length)
    (terminalOld : step l z = (.binder owner,next))
    (terminalNew : step r z' = (.binder owner',next'))
    (indices : positions z.env owner = positions z'.env owner')
    (hit : read l fuel p = some term) : ∃ fuel', read r fuel' q = some term := by
  obtain ⟨i,index,shape⟩ := old.read_shape terminalOld hit
  obtain ⟨fuel',seen⟩ := new.complete terminalNew (indices.symm.trans index)
  refine ⟨fuel',?_⟩
  simpa only [← count,← shape] using seen

/-- Bidirectional readability of the same source term under the same local
terminal-scope condition. No read is stored in either spine. -/
theorem Spine.iff_readable (old : Spine l p owners z) (new : Spine r q owners' z')
    (count : owners.length = owners'.length)
    (terminalOld : step l z = (.binder owner,next))
    (terminalNew : step r z' = (.binder owner',next'))
    (indices : positions z.env owner = positions z'.env owner') :
    (∃ fuel, read l fuel p = some term) ↔ (∃ fuel', read r fuel' q = some term) :=
  ⟨fun ⟨_,hit⟩ => old.forward new count terminalOld terminalNew indices hit,
   fun ⟨_,hit⟩ => new.forward old count.symm terminalNew terminalOld indices.symm hit⟩

end S8S10.PortOrigin.NativeLamReadSpine
