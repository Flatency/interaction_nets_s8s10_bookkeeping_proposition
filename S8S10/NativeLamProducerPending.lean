import S8S10.NativeLamPendingFrame
import S8S10.NativeAppCopySurvivingCorridor
import S8S10.NativeAppLamProducerCorridor

/-! Real producer rectangles carry a borrowed bit in their selected physical
branch while the executable request stack contains only the tail. The key is
obtained from producer history; the bit is shared by the installer endpoints.
No final-head test or complete reader preservation certificate is assumed. -/
namespace S8S10.PortOrigin.NativeLamProducerPending

open NativeLamIdentityRead (Key)
open NativeLamLatestCopiedFrame (Tracked)
open NativeLamPendingFrame (Pending AtResult)
open NativeLamFramePositions (Frames)
open NativeReadCorridorTransfer (Move)
open NativeBalancedFanRead (rawMove setStack)
open NativeRetainedFanNames (labelKey)
open NativeAppCopyPorts (appCopy)
open NativeLamCopyPorts (lambdaCopy)
open FanContext (Context push)

/-- The middle context belongs to both actual APP children. Only the argument
child is asserted to reach the matching return front. In particular, the
function child may terminate at a retained binder while this bit is pending. -/
structure AppProgress (m : Move Key) (target : Frame) (q : Key) (frames : Frames)
    (producer : Frame) (b : Bool) (tail : List Bool) (e : Endpoint)
    (ctx : Context Key) : Prop where
  pop : m e ctx =
    (.follow (.port (producer.before.nextId+3) (b.toNat+1)),setStack ctx q tail)
  borrowed : Pending target q frames b (setStack ctx q tail)
  application : m (.port (producer.before.nextId+3) (b.toNat+1)) (setStack ctx q tail) =
    (.application (.port (producer.before.nextId+b.toNat) 0)
      (.port (producer.before.nextId+b.toNat) 1),setStack ctx q tail)
  returnPush : m (.port (producer.before.nextId+b.toNat) 1) (setStack ctx q tail) =
    (.follow (.port (producer.before.nextId+2) 0),ctx)
  restored : push q b (setStack ctx q tail) = ctx

/-- Physical result auxiliary b records the pending bit without requiring b
to be the head of the post-pop executable stack. -/
theorem AppProgress.at_result (path : AppProgress m target q frames producer b tail e ctx) :
    AtResult target q frames producer (.port (producer.before.nextId+3) (b.toNat+1))
      (setStack ctx q tail) := ⟨b,rfl,path.borrowed⟩

/-- The real matching push returns the borrowed bit to the tracked frame. -/
theorem AppProgress.ready (path : AppProgress m target q frames producer b tail e ctx) :
    Tracked target q frames ctx := by
  simpa only [path.restored] using path.borrowed.release

/-- Actual APP installation, its actual producer records and an actual
selected head suffice for every intermediate phase. -/
theorem app_progress (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r producer u) (act : producer.action = appCopy)
    (entry : u.net.HasWire e (.port (producer.before.nextId+3) 0))
    (ctx : Context Key)
    (top : ctx (labelKey r producer.positiveId .dupPos) = b::tail)
    (tracked : Tracked target (labelKey r producer.positiveId .dupPos) frames ctx) :
    AppProgress (rawMove u.net (labelKey u)) target
      (labelKey r producer.positiveId .dupPos) frames producer b tail e ctx := by
  obtain ⟨pop,app,fan⟩ := NativeAppCopyProducerCorridor.restoring_layers_of_steps
    closed pre fire act (reference_compiled_wellFormed closed pre) entry ctx top
  exact ⟨pop,Pending.borrow tracked top,app,fan,NativeLamFanStack.push_setStack_of_cons top⟩

/-- All intermediate phases persist across arbitrary real firings outside
exactly the selected APP and its two fronts. No post-history key equality is
assumed: layer_trace preserves actual resident producer records. -/
theorem app_progress_after_trace (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r producer u) (act : producer.action = appCopy)
    (delay : Schedule.Trace (RefFire laterOracle) fs u v)
    (entry : u.net.HasWire e (.port (producer.before.nextId+3) 0))
    (away : ∀ frame ∈ fs, e.away frame.positiveId frame.negativeId ∧
      ∀ n ∈ NativeAppCopySurvivingCorridor.support producer b,
        n ≠ frame.positiveId ∧ n ≠ frame.negativeId)
    (ctx : Context Key)
    (top : ctx (labelKey r producer.positiveId .dupPos) = b::tail)
    (tracked : Tracked target (labelKey r producer.positiveId .dupPos) frames ctx) :
    AppProgress (rawMove v.net (labelKey v)) target
      (labelKey r producer.positiveId .dupPos) frames producer b tail e ctx := by
  have wf := reference_compiled_wellFormed closed pre
  have wfNew := fire.wellFormed wf
  obtain ⟨appLabel,negLabel,posLabel⟩ := NativeAppCopyPorts.installed_labels fire act wf b
  obtain ⟨argWire,resultWire⟩ := NativeAppCopyPorts.installed_wires fire act b
  have keepPop := NativeResidentReadSurvival.layer_trace delay wfNew
    (PassiveReadNormal.label_live posLabel) entry
    (fun frame mem => ⟨(away frame mem).1,(away frame mem).2 _
      (by simp [NativeAppCopySurvivingCorridor.support])⟩) ctx
  let mid := setStack ctx (labelKey r producer.positiveId .dupPos) tail
  have keepApp := NativeResidentReadSurvival.layer_trace delay wfNew
    (PassiveReadNormal.label_live appLabel) (resultWire.elim Or.inr Or.inl)
    (fun frame mem => ⟨(away frame mem).2 _ (by simp [NativeAppCopySurvivingCorridor.support]),
      (away frame mem).2 _ (by simp [NativeAppCopySurvivingCorridor.support])⟩) mid
  have keepPush := NativeResidentReadSurvival.layer_trace delay wfNew
    (PassiveReadNormal.label_live negLabel) argWire
    (fun frame mem => ⟨(away frame mem).2 _ (by simp [NativeAppCopySurvivingCorridor.support]),
      (away frame mem).2 _ (by simp [NativeAppCopySurvivingCorridor.support])⟩) mid
  have phases := app_progress closed pre fire act entry ctx top tracked
  exact ⟨keepPop.trans phases.pop,phases.borrowed,keepApp.trans phases.application,
    keepPush.trans phases.returnPush,phases.restored⟩

/-- A second real LAM-copy replaces the argument-front suffix. Both its
entry lambda and its negative body auxiliary have the same installed b.
The added lexical frame is retained relative to the target copy. -/
structure AppLamProgress (m : Move Key) (target : Frame) (q : Key) (frames : Frames)
    (producer lam : Frame) (b : Bool) (tail : List Bool) (e : Endpoint)
    (ctx : Context Key) : Prop where
  pop : m e ctx =
    (.follow (.port (producer.before.nextId+3) (b.toNat+1)),setStack ctx q tail)
  borrowed : Pending target q frames b (setStack ctx q tail)
  application : m (.port (producer.before.nextId+3) (b.toNat+1)) (setStack ctx q tail) =
    (.application (.port (producer.before.nextId+b.toNat) 0)
      (.port (producer.before.nextId+b.toNat) 1),setStack ctx q tail)
  abstraction : m (.port (producer.before.nextId+b.toNat) 1) (setStack ctx q tail) =
    (.abstraction (lam.before.nextId+b.toNat),setStack ctx q tail)
  underLambda : Pending target q
    ((lam.before.nextId+b.toNat,lam.before.nextId+b.toNat)::frames) b (setStack ctx q tail)
  returnPush : m (.port (lam.before.nextId+b.toNat) 2) (setStack ctx q tail) =
    (.follow (.port (lam.before.nextId+3) 0),ctx)
  restored : push q b (setStack ctx q tail) = ctx

/-- The new retained lexical frame remains tracked once its physical body
front has returned the borrowed branch. -/
theorem AppLamProgress.ready
    (path : AppLamProgress m target q frames producer lam b tail e ctx) :
    Tracked target q ((lam.before.nextId+b.toNat,lam.before.nextId+b.toNat)::frames) ctx := by
  simpa only [path.restored] using path.underLambda.release

/-- Actual APP and LAM producer records imply the matching return key;
installer geometry, rather than key equality alone, supplies the same bit.
The local owner guard is necessary only to classify the added frame as
retained with respect to the independently chosen target copy. -/
theorem app_lam_progress (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (appFire : RefFire o r producer u) (appAct : producer.action = appCopy)
    (lamFire : RefFire o u lam v) (lamAct : lam.action = lambdaCopy)
    (contact : lam.negativeId = producer.before.nextId+2)
    (entry : v.net.HasWire e (.port (producer.before.nextId+3) 0))
    (ctx : Context Key)
    (top : ctx (labelKey v (producer.before.nextId+3) .dupPos) = b::tail)
    (tracked : Tracked target (labelKey v (producer.before.nextId+3) .dupPos) frames ctx)
    (retained : lam.before.nextId+b.toNat ≠ target.positiveId) :
    AppLamProgress (rawMove v.net (labelKey v)) target
      (labelKey v (producer.before.nextId+3) .dupPos) frames producer lam b tail e ctx := by
  obtain ⟨pop,app,abs,fan⟩ := NativeAppLamProducerCorridor.restoring_layers
    closed pre appFire appAct lamFire lamAct contact entry ctx top
  have pending := Pending.borrow tracked top
  exact ⟨pop,pending,app,abs,pending.retained_cons retained,fan,
    NativeLamFanStack.push_setStack_of_cons top⟩

/-- An owner already resident before the APP production is strictly older
than every lambda allocated by the subsequent LAM-copy. It need not be
assumed to survive the APP firing, and no manual fresh-ID inequality is used. -/
theorem new_lambda_ne_resident
    (appFire : RefFire o r producer u) (appAct : producer.action = appCopy)
    (lamFire : RefFire o u lam v) (lamAct : lam.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (resident : (owner,tag) ∈ r.net.nodes)
    (b : Bool) : lam.before.nextId+b.toNat ≠ owner := by
  have old := r.net.lt_nextId_of_mem resident
  have front := PassiveReadNormal.label_live
    (NativeAppCopyPorts.installed_labels appFire appAct wf false).2.2
  have fresh := u.net.lt_nextId_of_mem front
  have beforeApp := (NativeAppCopyPorts.after_fire appFire appAct).1
  have beforeLam := (NativeLamCopyPorts.after_fire lamFire lamAct).1
  rw [beforeApp] at fresh
  rw [beforeLam]
  omega

/-- The source-resident target owner supplies the retained-frame guard
without a separately asserted noncollision at the new lambda. -/
theorem app_lam_progress_of_resident (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (appFire : RefFire o r producer u) (appAct : producer.action = appCopy)
    (lamFire : RefFire o u lam v) (lamAct : lam.action = lambdaCopy)
    (contact : lam.negativeId = producer.before.nextId+2)
    (entry : v.net.HasWire e (.port (producer.before.nextId+3) 0))
    (ctx : Context Key)
    (top : ctx (labelKey v (producer.before.nextId+3) .dupPos) = b::tail)
    (tracked : Tracked target (labelKey v (producer.before.nextId+3) .dupPos) frames ctx)
    (resident : (target.positiveId,tag) ∈ r.net.nodes) :
    AppLamProgress (rawMove v.net (labelKey v)) target
      (labelKey v (producer.before.nextId+3) .dupPos) frames producer lam b tail e ctx :=
  app_lam_progress closed pre appFire appAct lamFire lamAct contact entry ctx top tracked
    (new_lambda_ne_resident appFire appAct lamFire lamAct
      (reference_compiled_wellFormed closed pre) resident b)

/-- Exactly the selected APP, the old result front, the selected lambda and
its negative body front support the four observations. The unused siblings
and the new positive binder front are not inspected by this macro. -/
def appLamSupport (producer lam : Frame) (b : Bool) : List Nat :=
  [producer.before.nextId+b.toNat,producer.before.nextId+3,
    lam.before.nextId+b.toNat,lam.before.nextId+3]

/-- Arbitrary subsequent native history preserves both the physical branch
encoding and all Pending phases when it avoids the four observed owners.
This uses actual complete-layer preservation, including retained keys. -/
theorem app_lam_progress_after_trace (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (appFire : RefFire o r producer u) (appAct : producer.action = appCopy)
    (lamFire : RefFire o u lam v) (lamAct : lam.action = lambdaCopy)
    (contact : lam.negativeId = producer.before.nextId+2)
    (delay : Schedule.Trace (RefFire laterOracle) fs v w)
    (entry : v.net.HasWire e (.port (producer.before.nextId+3) 0))
    (away : ∀ frame ∈ fs, e.away frame.positiveId frame.negativeId ∧
      ∀ n ∈ appLamSupport producer lam b, n ≠ frame.positiveId ∧ n ≠ frame.negativeId)
    (ctx : Context Key)
    (top : ctx (labelKey v (producer.before.nextId+3) .dupPos) = b::tail)
    (tracked : Tracked target (labelKey v (producer.before.nextId+3) .dupPos) frames ctx)
    (retained : lam.before.nextId+b.toNat ≠ target.positiveId) :
    AppLamProgress (rawMove w.net (labelKey w)) target
      (labelKey v (producer.before.nextId+3) .dupPos) frames producer lam b tail e ctx := by
  have wf := reference_compiled_wellFormed closed pre
  have wfNew := lamFire.wellFormed (appFire.wellFormed wf)
  obtain ⟨appLabel,posLabel,lamLabel,negLabel⟩ :=
    NativeAppLamCopyPorts.branch_labels appFire appAct lamFire lamAct wf b
  obtain ⟨appWire,lamWire,bodyWire⟩ :=
    NativeAppLamCopyPorts.branch_wires appFire appAct lamFire lamAct wf contact b
  have keepPop := NativeResidentReadSurvival.layer_trace delay wfNew
    (PassiveReadNormal.label_live posLabel) entry
    (fun frame mem => ⟨(away frame mem).1,(away frame mem).2 _ (by simp [appLamSupport])⟩) ctx
  let mid := setStack ctx (labelKey v (producer.before.nextId+3) .dupPos) tail
  have keepApp := NativeResidentReadSurvival.layer_trace delay wfNew
    (PassiveReadNormal.label_live appLabel) appWire
    (fun frame mem => ⟨(away frame mem).2 _ (by simp [appLamSupport]),
      (away frame mem).2 _ (by simp [appLamSupport])⟩) mid
  have keepLam := NativeResidentReadSurvival.layer_trace delay wfNew
    (PassiveReadNormal.label_live lamLabel) lamWire
    (fun frame mem => ⟨(away frame mem).2 _ (by simp [appLamSupport]),
      (away frame mem).2 _ (by simp [appLamSupport])⟩) mid
  have keepPush := NativeResidentReadSurvival.layer_trace delay wfNew
    (PassiveReadNormal.label_live negLabel) bodyWire
    (fun frame mem => ⟨(away frame mem).2 _ (by simp [appLamSupport]),
      (away frame mem).2 _ (by simp [appLamSupport])⟩) mid
  have phases := app_lam_progress closed pre appFire appAct lamFire lamAct contact
    entry ctx top tracked retained
  exact ⟨keepPop.trans phases.pop,phases.borrowed,keepApp.trans phases.application,
    keepLam.trans phases.abstraction,phases.underLambda,
    keepPush.trans phases.returnPush,phases.restored⟩

end S8S10.PortOrigin.NativeLamProducerPending
