import S8S10.NativeLamReadTrace

namespace S8S10.PortOrigin.NativeLamReadTrace

open NativeReadCorridorTransfer (Move)
open NativeRelationalRead (Point step reposition under)

/-- Later lambda owners precede earlier ones because the word is stored in
    final lexical-environment order. -/
theorem Trace.trans (first : Trace m p owners q) (second : Trace m q added z) :
    Trace m p (added ++ owners) z := by
  induction first with
  | refl => simpa only [List.append_nil] using second
  | follow move tail ih => exact .follow move (ih second)
  | lam move tail ih =>
    simpa only [List.append_assoc] using Trace.lam move (ih second)
  | app_fn move tail ih => exact .app_fn move (ih second)
  | app_arg move tail ih => exact .app_arg move (ih second)

/-- Append one actual transparent reader descent. -/
theorem Trace.snoc_follow (path : Trace m p owners q)
    (move : step m q = (.follow e,ctx)) :
    Trace m p owners (reposition q (e,ctx)) :=
  path.trans (.follow move .refl)

/-- Append one actual lambda descent. Its owner becomes the head of the
    final-environment owner word. -/
theorem Trace.snoc_lam (path : Trace m p owners q)
    (move : step m q = (.abstraction n,ctx)) :
    Trace m p (n :: owners) (under q n ctx) :=
  path.trans (.lam move .refl)

/-- Append the function child of an actual application layer. -/
theorem Trace.snoc_app_fn (path : Trace m p owners q)
    (move : step m q = (.application fn arg,ctx)) :
    Trace m p owners (reposition q (fn,ctx)) :=
  path.trans (.app_fn move .refl)

/-- Append the argument child, using the same context returned by the
    application layer rather than any function-child output context. -/
theorem Trace.snoc_app_arg (path : Trace m p owners q)
    (move : step m q = (.application fn arg,ctx)) :
    Trace m p owners (reposition q (arg,ctx)) :=
  path.trans (.app_arg move .refl)

end S8S10.PortOrigin.NativeLamReadTrace
