import S8S10.NativeLamDynamicRead

/-! A finite executable old-tree class whose variable leaves all query
retained owners. The copied lambda may be revisited, and applications check
both actual children. The real request push discharges copied-frame setup;
no marker condition, supplied DynamicCheck, or new read is assumed. -/
namespace S8S10.PortOrigin.NativeLamRetainedBinderRead

open NativeBalancedFanRead (rawMove rawRead action)
open NativeRetainedFanNames (labelKey)
open NativeLamIdentityRead (Key)
open NativeReadCorridorTransfer (Cursor)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamDynamicCheck (Check)
open NativeLamDynamicFrames (Valid)
open NativeLamObservedGeometry
open NativeLamNonfrontPath (Child)
open FanContext (push)
open FanNativeWires (route)

/-- Check only the variable leaves of the actual finite old read tree.
Copied-lambda visits and same-key fan steps are unrestricted. A successful
old read at this same fuel excludes truncation and stuck leaves. -/
def OnlyRetainedBinders (r : RefState) (f : Frame) : Nat → Cursor Key → Prop
  | 0, _ => True
  | fuel+1, (e,ctx) =>
    match rawMove r.net (labelKey r) e ctx with
    | (.binder owner,_) => owner ≠ f.positiveId
    | (.abstraction owner,next) => OnlyRetainedBinders r f fuel (.port owner 2,next)
    | (.application fn arg,next) =>
        OnlyRetainedBinders r f fuel (fn,next) ∧ OnlyRetainedBinders r f fuel (arg,next)
    | (.follow out,next) => OnlyRetainedBinders r f fuel (out,next)
    | (.stuck,_) => True

instance instDecidableOnlyRetainedBinders (r : RefState) (f : Frame)
    (fuel : Nat) (cursor : Cursor Key) : Decidable (OnlyRetainedBinders r f fuel cursor) := by
  induction fuel generalizing cursor with
  | zero => exact isTrue trivial
  | succ fuel ih =>
    letI (cursor : Cursor Key) : Decidable (OnlyRetainedBinders r f fuel cursor) := ih cursor
    unfold OnlyRetainedBinders
    split <;> infer_instance

/-- The old-tree leaf condition implies the entire dynamic check at any
routed entrance. Frames may be arbitrary here: no copied-binder query uses
them. At a request auxiliary the actual push and following lambda jointly
supply a nonempty head, before recursion returns to the routed body. -/
theorem check_of_only_retained (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hit : rawRead r.net (labelKey r) fuel env ctx e = some term)
    (only : OnlyRetainedBinders r f fuel (e,ctx)) : Check r f fuel frames (e,ctx) := by
  induction fuel using Nat.strongRecOn generalizing env frames e e' ctx term with
  | ind fuel ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rcases move : rawMove r.net (labelKey r) e ctx with ⟨view,next⟩
      have good : view ≠ Readback.View.stuck := by
        intro bad
        subst view
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,move] at hit
        contradiction
      obtain ⟨n,slot,tag,mate,label⟩ := raw_nonstuck move good
      have wire := PassiveReadNormal.mate_wire mate
      by_cases hp : n = f.positiveId
      · subst n
        have oldLabel := (NativeLamIdentityPorts.old_labels edge act wf).1
        have localMove : action (some (.lam,labelKey r f.positiveId .lam))
            f.positiveId slot ctx = (view,next) := by
          simpa only [rawMove,mate,oldLabel,Option.map_some] using move
        rcases slot with _ | _ | slot
        · have noRoute := NativeLamDynamicPorts.owner_principal_unrouted edge act wf mate
          rw [noRoute] at transport
          contradiction
        · have oldMove : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,ctx) := by
            simp only [rawMove,mate,oldLabel,Option.map_some]
            rfl
          simp only [OnlyRetainedBinders,oldMove] at only
          exact (only rfl).elim
        · have bad : view = .stuck := by
            simpa [action,NativeOrdinaryComponentRead.classify] using congrArg Prod.fst localMove.symm
          exact (good bad).elim
      by_cases hn : n = f.negativeId
      · subst n
        have reqLabel := (NativeLamIdentityPorts.old_labels edge act wf).2
        have localMove : action (some (.dupNeg,labelKey r f.negativeId .dupNeg))
            f.negativeId slot ctx = (view,next) := by
          simpa only [rawMove,mate,reqLabel,Option.map_some] using move
        have branch : ∃ b : Bool, slot = b.toNat+1 := by
          rcases slot with _ | _ | _ | slot
          · exact (good (by simpa [action,NativeOrdinaryComponentRead.classify]
              using congrArg Prod.fst localMove.symm)).elim
          · exact ⟨false,rfl⟩
          · exact ⟨true,rfl⟩
          · exact (good (by simpa [action,NativeOrdinaryComponentRead.classify]
              using congrArg Prod.fst localMove.symm)).elim
        obtain ⟨b,rfl⟩ := branch
        have enter := (NativeLamDynamicPorts.request_route_layers edge act wf b wire transport ctx).1
        have oldLam := NativeLamRequestGeometry.request_principal edge act wf
          (push (labelKey r f.negativeId .dupNeg) b ctx)
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,enter] at hit
        simp only [OnlyRetainedBinders,enter] at only
        simp only [Check,enter]
        cases fuel with
        | zero => contradiction
        | succ fuel =>
          simp only [NativeBalancedFanRead.decode.eq_2,oldLam] at hit
          obtain ⟨body,bodyHit,_⟩ := Option.map_eq_some_iff.mp hit
          simp only [OnlyRetainedBinders,oldLam] at only
          simp only [Check,oldLam,push,ite_true]
          exact ih fuel (by omega) (NativeLamChainPorts.route_old_body f) bodyHit only
      have childRoute {out : Endpoint} (child : Child view out) :
          route .lam f.positiveId f.negativeId f.before.nextId out = some out := by
        obtain ⟨s,rfl⟩ := raw_child_port mate move child
        exact NativeLamChainPorts.route_retained_port hp hn s
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,move] at hit
      simp only [OnlyRetainedBinders,move] at only
      simp only [Check,move]
      cases view with
      | stuck => exact (good rfl).elim
      | binder owner => simp only [if_neg only]
      | abstraction owner =>
        have same := raw_abstraction_owner mate move
        subst owner
        simp only [if_neg hp]
        obtain ⟨body,bodyHit,_⟩ := Option.map_eq_some_iff.mp hit
        exact ih fuel (by omega) (childRoute .lam) bodyHit only
      | application fn arg =>
        obtain ⟨fnValue,fnHit,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨argValue,argHit,_⟩ := Option.map_eq_some_iff.mp rest
        exact ⟨ih fuel (by omega) (childRoute .app_fn) fnHit only.1,
          ih fuel (by omega) (childRoute .app_arg) argHit only.2⟩
      | follow out => exact ih fuel (by omega) (childRoute .follow) hit only

/-- General finite read transfer at an actual routed entrance. The only
extra old-tree condition excludes copied-owner variable leaves; lambda
revisits, applications and retained fan choices are handled automatically. -/
theorem forward (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames)
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term)
    (only : OnlyRetainedBinders r f fuel (e,ctx)) :
    ∃ newFuel, rawRead u.net (labelKey u) newFuel (frames.map Prod.snd) ctx e' = some term :=
  NativeLamDynamicRead.forward_checked closed pre edge act valid transport hit
    (check_of_only_retained edge act (reference_compiled_wellFormed closed pre) transport hit only)

/-- Public boundary preservation has no supplied dynamic check or frame
relation. Only the actual old successful tree's binder-owner test is needed. -/
theorem boundary_forward (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (hit : rawRead r.net (labelKey r) fuel [] ctx (.pin pin) = some term)
    (only : OnlyRetainedBinders r f fuel (.pin pin,ctx)) :
    ∃ newFuel, rawRead u.net (labelKey u) newFuel [] ctx (.pin pin) = some term :=
  forward closed pre edge act Valid.nil rfl hit only

end S8S10.PortOrigin.NativeLamRetainedBinderRead
