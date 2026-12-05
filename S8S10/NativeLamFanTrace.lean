import S8S10.NativeLamFanEvents
import S8S10.NativeLamFanWord
import S8S10.NativeLamReadTrace

/-! Extract a physical fan-event word from an actual finite reader descent.
The word is computed from the inspected endpoint at each recursive step;
its execution and resulting stack are conclusions, not path premises. -/
namespace S8S10.PortOrigin.NativeLamFanTrace

open NativeBalancedFanRead (rawMove)
open NativeRelationalRead (Point step reposition under)
open NativeLamReadTrace (Trace)
open NativeLamNonfrontPath (Child)
open NativeLamFanEvents (Event eventAt step_effect)
open NativeLamFanWord (run)

variable [DecidableEq K]

/-- Trace with the physical event of each actual descent recorded in traversal
order. As in Trace, lambda owners are recorded in final environment order;
application arguments start with their parent's returned context. -/
inductive Events (g : Net Tag) (key : Nat → Tag → K) (target : K) :
    Point K → List Nat → List Event → Point K → Prop where
  | refl : Events g key target p [] [] p
  | follow (move : step (rawMove g key) p = (.follow e,ctx))
      (tail : Events g key target (reposition p (e,ctx)) owners word z) :
      Events g key target p owners (eventAt g key target p.cursor.1 :: word) z
  | lam (move : step (rawMove g key) p = (.abstraction n,ctx))
      (tail : Events g key target (under p n ctx) owners word z) :
      Events g key target p (owners ++ [n]) (eventAt g key target p.cursor.1 :: word) z
  | app_fn (move : step (rawMove g key) p = (.application fn arg,ctx))
      (tail : Events g key target (reposition p (fn,ctx)) owners word z) :
      Events g key target p owners (eventAt g key target p.cursor.1 :: word) z
  | app_arg (move : step (rawMove g key) p = (.application fn arg,ctx))
      (tail : Events g key target (reposition p (arg,ctx)) owners word z) :
      Events g key target p owners (eventAt g key target p.cursor.1 :: word) z

/-- Erasing events recovers exactly the original actual lexical trace. -/
theorem Events.forget {key : Nat → Tag → K} (path : Events g key target p owners word z) :
    Trace (rawMove g key) p owners z := by
  induction path with
  | refl => exact .refl
  | follow move _ ih => exact .follow move ih
  | lam move _ ih => exact .lam move ih
  | app_fn move _ ih => exact .app_fn move ih
  | app_arg move _ ih => exact .app_arg move ih

/-- Every finite actual reader descent admits its physically extracted word.
No balance condition or desired output stack is needed for extraction. -/
theorem extract {key : Nat → Tag → K} (target : K)
    (path : Trace (rawMove g key) p owners z) :
    ∃ word, Events g key target p owners word z := by
  induction path with
  | refl => exact ⟨[],.refl⟩
  | follow move _ ih =>
    obtain ⟨word,path⟩ := ih
    exact ⟨_,.follow move path⟩
  | lam move _ ih =>
    obtain ⟨word,path⟩ := ih
    exact ⟨_,.lam move path⟩
  | app_fn move _ ih =>
    obtain ⟨word,path⟩ := ih
    exact ⟨_,.app_fn move path⟩
  | app_arg move _ ih =>
    obtain ⟨word,path⟩ := ih
    exact ⟨_,.app_arg move path⟩

/-- Executing the extracted word gives exactly the chosen key's final stack.
A positive pop cannot underflow along an actual recursive child step. -/
theorem Events.effect {key : Nat → Tag → K} (path : Events g key target p owners word z) :
    run word (p.cursor.2 target) = some (z.cursor.2 target) := by
  induction path with
  | refl => rfl
  | follow move _ ih =>
    have actual := step_effect target move Child.follow
    simpa only [run,actual,Option.bind_some,reposition] using ih
  | lam move _ ih =>
    have actual := step_effect target move Child.lam
    simpa only [run,actual,Option.bind_some,under] using ih
  | app_fn move _ ih =>
    have actual := step_effect target move Child.app_fn
    simpa only [run,actual,Option.bind_some,reposition] using ih
  | app_arg move _ ih =>
    have actual := step_effect target move Child.app_arg
    simpa only [run,actual,Option.bind_some,reposition] using ih

end S8S10.PortOrigin.NativeLamFanTrace
