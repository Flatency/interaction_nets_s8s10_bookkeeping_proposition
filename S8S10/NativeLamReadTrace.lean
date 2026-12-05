import S8S10.NativeRelationalRead
import S8S10.NativeLamPathEnvironment

/-! Actual lexical descent through the executable reader. The recorded
owner word is derived from abstraction layers, including those reached
through arbitrary finite transparent hops. -/
namespace S8S10.PortOrigin.NativeLamReadTrace

open NativeReadCorridorTransfer (Move)
open NativeRelationalRead (Point step read reposition under)

/-- A finite recursive child path. The word records entered lambda owners
in final environment order. Application children use the same returned
context; no function-child output context flows into the argument. -/
inductive Trace (m : Move K) : Point K → List Nat → Point K → Prop where
  | refl : Trace m p [] p
  | follow (move : step m p = (.follow e,ctx))
      (tail : Trace m (reposition p (e,ctx)) owners z) : Trace m p owners z
  | lam (move : step m p = (.abstraction n,ctx))
      (tail : Trace m (under p n ctx) owners z) : Trace m p (owners ++ [n]) z
  | app_fn (move : step m p = (.application fn arg,ctx))
      (tail : Trace m (reposition p (fn,ctx)) owners z) : Trace m p owners z
  | app_arg (move : step m p = (.application fn arg,ctx))
      (tail : Trace m (reposition p (arg,ctx)) owners z) : Trace m p owners z

/-- The lexical environment equation follows from actual abstraction
steps, not from an independently supplied environment correspondence. -/
theorem Trace.environment (path : Trace m p owners z) : z.env = owners ++ p.env := by
  induction path with
  | refl => rfl
  | follow _ _ ih => exact ih
  | lam _ _ ih => simpa only [under,List.append_assoc,List.singleton_append] using ih
  | app_fn _ _ ih => exact ih
  | app_arg _ _ ih => exact ih

/-- Every recursive descendant of a successful complete read has a finite
successful read. This follows both application branches and all follow hops. -/
theorem Trace.readable (path : Trace m p owners z) (hit : read m fuel p = some term) :
    ∃ remaining body, read m remaining z = some body := by
  induction path generalizing fuel term with
  | refl => exact ⟨fuel,term,hit⟩
  | follow move _ ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [NativeRelationalRead.read,NativeReadCorridorTransfer.read,NativeBalancedFanRead.decode.eq_2,move] at hit
      exact ih hit
  | lam move _ ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [NativeRelationalRead.read,NativeReadCorridorTransfer.read,NativeBalancedFanRead.decode.eq_2,move] at hit
      obtain ⟨body,seen,_⟩ := Option.map_eq_some_iff.mp hit
      exact ih seen
  | app_fn move _ ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [NativeRelationalRead.read,NativeReadCorridorTransfer.read,NativeBalancedFanRead.decode.eq_2,move] at hit
      obtain ⟨fn,seen,_⟩ := Option.bind_eq_some_iff.mp hit
      exact ih seen
  | app_arg move _ ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [NativeRelationalRead.read,NativeReadCorridorTransfer.read,NativeBalancedFanRead.decode.eq_2,move] at hit
      obtain ⟨fn,_,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,seen,_⟩ := Option.map_eq_some_iff.mp rest
      exact ih seen

/-- If the terminal layer successfully reads an owner already present at
the start, no abstraction along this path can introduce that owner again.
Other owners may repeat; no global uniqueness of the environment is assumed. -/
theorem Trace.no_owner_of_binder_success (path : Trace m p owners z)
    (initial : p.env = owner :: env)
    (terminal : step m z = (.binder owner,next)) (hit : read m fuel z = some term) :
    owner ∉ owners := by
  classical
  have environments := path.environment
  rw [initial] at environments
  change NativeBalancedFanRead.decode m fuel z.env z.cursor.2 z.cursor.1 = some term at hit
  rw [environments] at hit
  exact (NativeLamPathEnvironment.actual_binder_success terminal hit).1

/-- Starting read success supplies the terminal success automatically.
The terminal view must be THIS binder, not merely any successful variable. -/
theorem Trace.no_owner_of_readable_terminal (path : Trace m p owners z)
    (initial : p.env = owner :: env) (hit : read m fuel p = some term)
    (terminal : step m z = (.binder owner,next)) : owner ∉ owners := by
  obtain ⟨remaining,body,seen⟩ := path.readable hit
  exact path.no_owner_of_binder_success initial terminal seen

/-- A path omitting an owner cannot start at that owner's abstraction and
finish at its binder. The reflexive case is ruled out by the terminal view. -/
theorem Trace.start_not_owner_abstraction (path : Trace m p owners z)
    (absent : owner ∉ owners) (terminal : step m z = (.binder owner,next)) :
    ∀ ctx, step m p ≠ (.abstraction owner,ctx) := by
  intro ctx same
  cases path with
  | refl => cases (congrArg Prod.fst (terminal.symm.trans same))
  | follow move _ => cases (congrArg Prod.fst (move.symm.trans same))
  | lam move _ =>
    have ids := Readback.View.abstraction.inj (congrArg Prod.fst (move.symm.trans same))
    apply absent
    simp [← ids]
  | app_fn move _ => cases (congrArg Prod.fst (move.symm.trans same))
  | app_arg move _ => cases (congrArg Prod.fst (move.symm.trans same))

end S8S10.PortOrigin.NativeLamReadTrace
