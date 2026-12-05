import S8S10.NativeLamDynamicRead
import S8S10.NativeLamLatestCopiedFrame

/-! Complete one-way finite root-read preservation for a real non-front
LAM-copy request. Actual producer history isolates its key. A small latest
copied-frame invariant tolerates repeated lambda visits; only successful
old binder lookup turns that invariant into a unique branch choice. -/
namespace S8S10.PortOrigin.NativeLamNonfrontRead

open NativeBalancedFanRead (rawMove rawRead action setStack)
open NativeRetainedFanNames (record labelKey)
open NativeLamIdentityRead (Key)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamDynamicCheck (Check)
open NativeLamDynamicFrames (Valid Choice)
open NativeLamLatestCopiedFrame (Tracked)
open NativeLamObservedGeometry
open NativeLamNonfrontPath (Child)
open LampingReadbackConstruction (fork)
open FanContext (Context push)
open FanNativeWires (route)

/-- Every other actually inspected node has an annotation distinct from
the request key. The non-front wrapper derives this from producer history. -/
def Isolated (r : RefState) (f : Frame) (q : Key) : Prop :=
  ∀ n tag, Readback.label r.net n = some tag → n ≠ f.negativeId → labelKey r n tag ≠ q

private theorem action_other [DecidableEq K] (away : key ≠ req)
    (tag : Tag) (n slot : Nat) (ctx : Context K) :
    (action (some (tag,key)) n slot ctx).2 req = ctx req := by
  cases tag <;> rcases slot with _ | _ | _ | slot <;> try rfl
  all_goals try simp [action,push,Ne.symm away]
  cases hit : ctx key with
  | nil => rfl
  | cons b tail => simp [setStack,Ne.symm away]

/-- Retained physical inspections preserve the complete isolated stack,
including both fan polarities and arbitrary incoming older stack entries. -/
theorem Isolated.retained_stack (isolated : Isolated r f q)
    (mate : Readback.mate r.net e = some (.port n slot))
    (away : n ≠ f.negativeId) (ctx : Context Key) :
    (rawMove r.net (labelKey r) e ctx).2 q = ctx q := by
  simp only [rawMove,mate]
  cases label : Readback.label r.net n with
  | none => rfl
  | some tag => exact action_other (isolated n tag label away) tag n slot ctx

/-- Old successful lookup supplies uniqueness. The tracked latest copied
frame then gives the actual current head and Choice, rather than requiring
either as a leaf premise. Older repeated copied frames need not be tracked. -/
theorem tracked_binder_choice (tracked : Tracked f q frames ctx)
    (layer : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,next))
    (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term) :
    ∃ b tail, ctx q = b::tail ∧ Choice f frames b := by
  obtain ⟨i,found,_⟩ := NativeLamPathEnvironment.binder_singleton layer hit
  have one : (frames.map Prod.fst).count f.positiveId = 1 := by
    rw [← NativeLamPathEnvironment.positions_length_count,found]
    rfl
  exact tracked.choice_of_count_one one

/-- The dynamic check is derived over the entire actual successful old
read tree. A request push followed by its lambda replaces the latest frame;
retained inspections preserve its key stack. At a copied-binder leaf old
success forces exactly one copied frame, so its Choice is automatic. -/
theorem check_of_isolated (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (request : labelKey r f.negativeId .dupNeg = q) (isolated : Isolated r f q)
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (tracked : Tracked f q frames ctx)
    (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term) :
    Check r f fuel frames (e,ctx) := by
  induction fuel using Nat.strongRecOn generalizing frames e e' ctx term with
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
          obtain ⟨b,tail,top,choice⟩ := tracked_binder_choice tracked oldMove hit
          simpa only [Check,oldMove,ite_true,request,top] using choice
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
        simp only [Check,enter]
        cases fuel with
        | zero => contradiction
        | succ fuel =>
          simp only [NativeBalancedFanRead.decode.eq_2,oldLam] at hit
          obtain ⟨body,bodyHit,_⟩ := Option.map_eq_some_iff.mp hit
          have pushed : (push (labelKey r f.negativeId .dupNeg) b ctx) q = b::ctx q := by
            simp only [request,push,ite_true]
          have newest : Tracked f q ((f.positiveId,f.before.nextId+b.toNat)::frames)
              (push (labelKey r f.negativeId .dupNeg) b ctx) := .copied pushed
          simp only [Check,oldLam,push,ite_true]
          exact ih fuel (by omega) (NativeLamChainPorts.route_old_body f) newest bodyHit
      have childRoute {out : Endpoint} (child : Child view out) :
          route .lam f.positiveId f.negativeId f.before.nextId out = some out := by
        obtain ⟨s,rfl⟩ := raw_child_port mate move child
        exact NativeLamChainPorts.route_retained_port hp hn s
      have same : next q = ctx q := by
        simpa only [move] using isolated.retained_stack mate hn ctx
      have nextTracked : Tracked f q frames next := tracked.transport same
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,move] at hit
      simp only [Check,move]
      cases view with
      | stuck => exact (good rfl).elim
      | binder owner =>
        have sameOwner := raw_binder_owner mate move
        subst owner
        simp only [if_neg hp]
      | abstraction owner =>
        have sameOwner := raw_abstraction_owner mate move
        subst owner
        simp only [if_neg hp]
        obtain ⟨body,bodyHit,_⟩ := Option.map_eq_some_iff.mp hit
        exact ih fuel (by omega) (childRoute .lam) (.kept hp nextTracked) bodyHit
      | application fn arg =>
        obtain ⟨fnValue,fnHit,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨argValue,argHit,_⟩ := Option.map_eq_some_iff.mp rest
        exact ⟨ih fuel (by omega) (childRoute .app_fn) nextTracked fnHit,
          ih fuel (by omega) (childRoute .app_arg) nextTracked argHit⟩
      | follow out => exact ih fuel (by omega) (childRoute .follow) nextTracked hit

/-- Actual non-front producer history supplies the whole isolation premise.
No general agreement of public reports or all-node successful naming is used. -/
theorem nonfront_isolated (target : record r f.negativeId .dupNeg = some tree)
    (decoded : fork tree = some (q,false)) : Isolated r f (some q) := by
  intro n tag _ away
  exact NativeLamNonfrontKeys.other_labelKey_ne target decoded away

/-- Expose the internal latest-frame condition for arbitrary routed starts.
At a public root the condition is discharged by the empty frame list. -/
theorem nonfront_check (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd)
    (target : record r f.negativeId .dupNeg = some tree)
    (decoded : fork tree = some (q,false))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (tracked : Tracked f (some q) frames ctx)
    (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term) :
    Check r f fuel frames (e,ctx) :=
  check_of_isolated edge act wf (NativeLamNonfrontKeys.request_labelKey target decoded)
    (nonfront_isolated target decoded) transport tracked hit

/-- The generic isolated-key root theorem requires only old finite success,
actual source reachability and physical firing. All frames, Check and the
new root result are derived. Incoming contexts may contain arbitrary stacks. -/
theorem boundary_of_isolated (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (request : labelKey r f.negativeId .dupNeg = q) (isolated : Isolated r f q)
    (hit : rawRead r.net (labelKey r) fuel [] ctx (.pin pin) = some term) :
    ∃ newFuel, rawRead u.net (labelKey u) newFuel [] ctx (.pin pin) = some term :=
  NativeLamDynamicRead.boundary_forward closed pre edge act hit
    (check_of_isolated edge act (reference_compiled_wellFormed closed pre)
      request isolated rfl .nil hit)

/-- Every actual reachable non-front LAM-copy preserves each successful
finite old public root read. Copied-binder leaves, repeated copied-lambda
visits and both application branches are covered; no Shape, Check, marked
word, no-reentry assertion, or post-copy read is a premise. -/
theorem boundary_forward (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (target : record r f.negativeId .dupNeg = some tree)
    (decoded : fork tree = some (q,false))
    (hit : rawRead r.net (labelKey r) fuel [] ctx (.pin pin) = some term) :
    ∃ newFuel, rawRead u.net (labelKey u) newFuel [] ctx (.pin pin) = some term :=
  boundary_of_isolated closed pre edge act (NativeLamNonfrontKeys.request_labelKey target decoded)
    (nonfront_isolated target decoded) hit

end S8S10.PortOrigin.NativeLamNonfrontRead
