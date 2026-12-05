import S8S10.NativeLamDynamicCheck
import S8S10.NativeLamDynamicPorts
import S8S10.NativeLamObservedGeometry
import S8S10.NativeLamRequestGeometry
import S8S10.NativeLamFanBodyRead

/-! Actual LAM-copy read transfer with dynamic lexical frame pairing.
The finite certificate follows the old successful reader, allows repeated
copied-owner visits, and checks branch agreement only at copied-binder leaves.
No front flag, no-reentry premise or new read result is assumed. -/
namespace S8S10.PortOrigin.NativeLamDynamicRead

open NativeBalancedFanRead (rawMove rawRead setStack action)
open NativeRetainedFanNames (labelKey)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamIdentityRead (Key)
open NativeLamFramePositions (Frames)
open NativeLamDynamicFrames (Valid Choice)
open NativeLamDynamicCheck (Check)
open NativeLamObservedGeometry
open NativeRelationalRead (Point Alignment Layer)
open NativeReadCorridorTransfer (Skip)
open NativeLamNonfrontPath (Child)
open FanContext (Context push)
open FanNativeWires (route)

inductive Related (r : RefState) (f : Frame) : Point Key → Point Key → Prop where
  | routed (frames : Frames) (e e' : Endpoint) (ctx : Context Key)
      (valid : Valid r f frames)
      (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
      (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term)
      (checked : Check r f fuel frames (e,ctx)) :
      Related r f ⟨frames.map Prod.fst,(e,ctx)⟩ ⟨frames.map Prod.snd,(e',ctx)⟩
  | entered (frames : Frames) (b : Bool) (ctx : Context Key)
      (valid : Valid r f ((f.positiveId,f.before.nextId+b.toNat)::frames))
      (hit : rawRead r.net (labelKey r) fuel (f.positiveId::frames.map Prod.fst)
        (push (labelKey r f.negativeId .dupNeg) b ctx) (.port f.positiveId 2) = some term)
      (checked : Check r f fuel ((f.positiveId,f.before.nextId+b.toNat)::frames)
        (.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) b ctx)) :
      Related r f ⟨f.positiveId::frames.map Prod.fst,
          (.port f.positiveId 2,push (labelKey r f.negativeId .dupNeg) b ctx)⟩
        ⟨(f.before.nextId+b.toNat)::frames.map Prod.snd,(.port (f.before.nextId+b.toNat) 2,ctx)⟩

/-- Only at this actual copied-binder leaf do we impose the branch choice.
The actual installed front supplies the new owner; dynamic frames then
preserve all positions of this selected query. -/
theorem binder_layer (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames) (b : Bool)
    (wire : r.net.HasWire e (.port f.positiveId 1))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (top : ctx (labelKey r f.negativeId .dupNeg) = b::tail) (choice : Choice f frames b) :
    ∃ final, Skip (rawMove u.net (labelKey u)) 1 (e',ctx) final ∧
      Layer (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u)) (Related r f)
        ⟨frames.map Prod.fst,(e,ctx)⟩ ⟨frames.map Prod.snd,final⟩ := by
  have wf := reference_compiled_wellFormed closed pre
  have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
  have label := (NativeLamIdentityPorts.old_labels edge act wf).1
  have oldMove : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,ctx) := by
    simp only [rawMove,mate,label,Option.map_some]
    rfl
  let rest := setStack ctx (labelKey r f.negativeId .dupNeg) tail
  have restore : push (labelKey r f.negativeId .dupNeg) b rest = ctx :=
    NativeLamFanStack.push_setStack_of_cons top
  have exit := NativeLamCopyLocalRead.binder_exit closed pre edge act
    (NativeLamChainPorts.old_binder_mate edge act wf wire transport) b rest
  rw [restore] at exit
  refine ⟨(.port (f.before.nextId+2) (b.toNat+1),rest),.next exit .nil,?_⟩
  exact .binder oldMove (NativeLamCopyLocalRead.selected_binder closed pre edge act b rest)
    (NativeLamFramePositions.positions_eq (NativeLamDynamicFrames.copied_query edge act valid choice))

/-- A request visit becomes the corresponding new lambda, with one dynamic
frame added. The check derives that frame's branch from the actual push;
it does not ask for a static old-owner renaming. -/
theorem request_layer (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames) (b : Bool)
    (wire : r.net.HasWire e (.port f.negativeId (b.toNat+1)))
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term)
    (checked : Check r f fuel frames (e,ctx)) :
    ∃ pc, Skip (rawMove r.net (labelKey r)) 1 (e,ctx) pc ∧
      Layer (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u)) (Related r f)
        ⟨frames.map Prod.fst,pc⟩ ⟨frames.map Prod.snd,(e',ctx)⟩ := by
  have wf := reference_compiled_wellFormed closed pre
  obtain ⟨enter,newLam⟩ := NativeLamDynamicPorts.request_route_layers edge act wf b wire transport ctx
  have oldLam := NativeLamRequestGeometry.request_principal edge act wf
    (push (labelKey r f.negativeId .dupNeg) b ctx)
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,enter] at hit
    simp only [Check,enter] at checked
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [NativeBalancedFanRead.decode.eq_2,oldLam] at hit
      obtain ⟨body,bodyHit,_⟩ := Option.map_eq_some_iff.mp hit
      simp only [Check,oldLam,push,ite_true] at checked
      exact ⟨(.port f.negativeId 0,push (labelKey r f.negativeId .dupNeg) b ctx),
        .next enter .nil,.lam oldLam newLam
          (.entered frames b ctx (Valid.cons (.copied b) valid) bodyHit checked)⟩

/-- Every layer of the actual checked old read has an installed counterpart.
Only real retained nodes keep their owner ID; request visits introduce a
fresh dynamic copied frame, and only copied-binder queries use Choice. -/
theorem routed_layer (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames)
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term)
    (checked : Check r f fuel frames (e,ctx)) :
    ∃ n m pc qc, Skip (rawMove r.net (labelKey r)) n (e,ctx) pc ∧
      Skip (rawMove u.net (labelKey u)) m (e',ctx) qc ∧
      Layer (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u)) (Related r f)
        ⟨frames.map Prod.fst,pc⟩ ⟨frames.map Prod.snd,qc⟩ := by
  have wf := reference_compiled_wellFormed closed pre
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    rcases move : rawMove r.net (labelKey r) e ctx with ⟨view,next⟩
    have good : view ≠ Readback.View.stuck := fun bad => by
      subst view
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,move] at hit
      contradiction
    obtain ⟨n,slot,tag,mate,label⟩ := raw_nonstuck move good
    have live := PassiveReadNormal.label_live label
    have wire := PassiveReadNormal.mate_wire mate
    by_cases hp : n = f.positiveId
    · subst n
      have oldLabel := (NativeLamIdentityPorts.old_labels edge act wf).1
      have localMove : action (some (.lam,labelKey r f.positiveId .lam)) f.positiveId slot ctx = (view,next) := by
        simpa only [rawMove,mate,oldLabel,Option.map_some] using move
      rcases slot with _ | _ | slot
      · have noRoute := NativeLamDynamicPorts.owner_principal_unrouted edge act wf mate
        rw [noRoute] at transport
        contradiction
      · have oldMove : rawMove r.net (labelKey r) e ctx = (.binder f.positiveId,ctx) := by
          simp only [rawMove,mate,oldLabel,Option.map_some]
          rfl
        simp only [Check,oldMove] at checked
        cases top : ctx (labelKey r f.negativeId .dupNeg) with
        | nil => simp only [top,ite_true] at checked
        | cons b tail =>
          simp only [top,ite_true] at checked
          obtain ⟨final,skip,layer⟩ := binder_layer closed pre edge act valid b wire transport top checked
          exact ⟨0,1,(e,ctx),final,.nil,skip,layer⟩
      · have bad : view = .stuck := by
          simpa [action,NativeOrdinaryComponentRead.classify] using congrArg Prod.fst localMove.symm
        exact (good bad).elim
    by_cases hn : n = f.negativeId
    · subst n
      have reqLabel := (NativeLamIdentityPorts.old_labels edge act wf).2
      have localMove : action (some (.dupNeg,labelKey r f.negativeId .dupNeg)) f.negativeId slot ctx = (view,next) := by
        simpa only [rawMove,mate,reqLabel,Option.map_some] using move
      rcases slot with _ | _ | _ | slot
      · exact (good (by simpa [action,NativeOrdinaryComponentRead.classify] using congrArg Prod.fst localMove.symm)).elim
      · obtain ⟨pc,skip,layer⟩ := request_layer closed pre edge act valid false wire transport hit checked
        exact ⟨1,0,pc,(e',ctx),skip,.nil,layer⟩
      · obtain ⟨pc,skip,layer⟩ := request_layer closed pre edge act valid true wire transport hit checked
        exact ⟨1,0,pc,(e',ctx),skip,.nil,layer⟩
      · exact (good (by simpa [action,NativeOrdinaryComponentRead.classify] using congrArg Prod.fst localMove.symm)).elim
    have layers := NativeLamFanBodyPorts.retained_action_layers edge act wf live wire transport hp hn ctx
    have newMove := layers.2.trans (layers.1.symm.trans move)
    have childRoute {out : Endpoint} (child : Child view out) :
        route .lam f.positiveId f.negativeId f.before.nextId out = some out := by
      obtain ⟨s,rfl⟩ := raw_child_port mate move child
      exact NativeLamChainPorts.route_retained_port hp hn s
    refine ⟨0,0,(e,ctx),(e',ctx),.nil,.nil,?_⟩
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,move] at hit
    simp only [Check,move] at checked
    cases view with
    | stuck => exact (good rfl).elim
    | binder owner =>
      have same := raw_binder_owner mate move
      subst owner
      exact .binder move newMove
        (NativeLamFramePositions.positions_eq (NativeLamDynamicFrames.retained_query edge act valid live hp hn))
    | abstraction owner =>
      have same := raw_abstraction_owner mate move
      subst owner
      simp only [if_neg hp] at checked
      obtain ⟨body,bodyHit,_⟩ := Option.map_eq_some_iff.mp hit
      exact .lam move newMove
        (.routed ((n,n)::frames) (.port n 2) (.port n 2) next
          (Valid.cons (.kept live hp hn) valid) (childRoute .lam) bodyHit checked)
    | application fn arg =>
      obtain ⟨fnValue,fnHit,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨argValue,argHit,_⟩ := Option.map_eq_some_iff.mp rest
      exact .app move newMove
        (.routed frames fn fn next valid (childRoute .app_fn) fnHit checked.1)
        (.routed frames arg arg next valid (childRoute .app_arg) argHit checked.2)
    | follow out =>
      exact .follow move newMove
        (.routed frames out out next valid (childRoute .follow) hit checked)

/-- This is built from actual local layers above, not supplied as a premise.
The entered state moves the push across the selected lambda and then
returns to ordinary routed comparison with its dynamic frame recorded. -/
theorem alignment (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy) :
    Alignment (rawMove r.net (labelKey r)) (rawMove u.net (labelKey u)) (Related r f) := by
  intro p q pair
  cases pair with
  | routed frames e e' ctx valid transport hit checked =>
    exact routed_layer closed pre edge act valid transport hit checked
  | entered frames b ctx valid hit checked =>
    obtain ⟨n,m,pc,qc,left,right,layer⟩ := routed_layer closed pre edge act valid
      (NativeLamChainPorts.route_old_body f) hit checked
    exact ⟨n,m+1,pc,qc,left,
      .next (q := (.port (f.before.nextId+3) 0,push (labelKey r f.negativeId .dupNeg) b ctx))
        (NativeLamCopyLocalRead.body_enter closed pre edge act b ctx) right,layer⟩

/-- One-way finite read transfer for a real reachable LAM-copy, with no
restriction on its decoded front flag. Only the old executed tree is
checked. The actual new reader, keys, net and result are all conclusions. -/
theorem forward_checked (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames)
    (transport : route .lam f.positiveId f.negativeId f.before.nextId e = some e')
    (hit : rawRead r.net (labelKey r) fuel (frames.map Prod.fst) ctx e = some term)
    (checked : Check r f fuel frames (e,ctx)) :
    ∃ newFuel, rawRead u.net (labelKey u) newFuel (frames.map Prod.snd) ctx e' = some term :=
  NativeRelationalRead.forward (alignment closed pre edge act)
    (.routed frames e e' ctx valid transport hit checked) hit

/-- Every public boundary pin has its unchanged physical route. The empty
lexical stack needs no supplied frame correspondence. -/
theorem boundary_forward (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (hit : rawRead r.net (labelKey r) fuel [] ctx (.pin pin) = some term)
    (checked : Check r f fuel [] (.pin pin,ctx)) :
    ∃ newFuel, rawRead u.net (labelKey u) newFuel [] ctx (.pin pin) = some term :=
  forward_checked closed pre edge act Valid.nil rfl hit checked

end S8S10.PortOrigin.NativeLamDynamicRead
