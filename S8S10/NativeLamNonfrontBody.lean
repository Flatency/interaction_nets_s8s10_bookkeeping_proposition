import S8S10.NativeLamFanBodyRead
import S8S10.NativeLamNonfrontKeys

/-! A non-front request's actual producer history discharges the keyed
stack obligations of finite shared-body geometry. -/
namespace S8S10.PortOrigin.NativeLamNonfrontBody

open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (fork)
open NativeBalancedFanRead (rawRead setStack)
open NativeLamCopyPorts (lambdaCopy)
open NativeLamIdentityRead (Key)
open FanContext (Context push)
open NativeLamFanBodyRead (Body)

variable {b : Bool}

/-- Finite old-wire geometry only: no contexts, decoded-key inequalities,
selected-head assertions, successful reads or new wires. Positive fans
supply both physical successors, so this shape works for all input stacks. -/
inductive Shape (r : RefState) (f : Frame) : Endpoint → Prop where
  | outer (wire : r.net.HasWire e (.port f.positiveId 1)) : Shape r f e
  | binder (live : (n,Tag.lam) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 1)) : Shape r f e
  | lam (live : (n,Tag.lam) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 0)) (body : Shape r f (.port n 2)) : Shape r f e
  | app (live : (n,Tag.app) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 2))
      (fn : Shape r f (.port n 0)) (arg : Shape r f (.port n 1)) : Shape r f e
  | lapp (live : (n,Tag.lapp) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 0))
      (fn : Shape r f (.port n 2)) (arg : Shape r f (.port n 1)) : Shape r f e
  | dupNeg {c : Bool} (live : (n,Tag.dupNeg) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n (c.toNat+1)))
      (body : Shape r f (.port n 0)) : Shape r f e
  | dupPos (live : (n,Tag.dupPos) ∈ r.net.nodes) (hp : n ≠ f.positiveId) (hn : n ≠ f.negativeId)
      (wire : r.net.HasWire e (.port n 0))
      (left : Shape r f (.port n 1)) (right : Shape r f (.port n 2)) : Shape r f e

/-- Ordinary body geometry embeds without adding stack or key fields. -/
theorem Shape.of_tree (tree : NativeLamBodyTreeRead.BodyTree r f e) : Shape r f e := by
  induction tree with
  | outer wire => exact .outer wire
  | binder live hp hn wire => exact .binder live hp hn wire
  | lam live hp hn wire _ ih => exact .lam live hp hn wire ih
  | app live hp hn wire _ _ ih₁ ih₂ => exact .app live hp hn wire ih₁ ih₂
  | lapp live hp hn wire _ _ ih₁ ih₂ => exact .lapp live hp hn wire ih₁ ih₂

/-- History-derived isolation propagates the selected request head through
all old fan actions. Neither per-fan key inequalities nor per-leaf selected
head conditions are fields of Shape. The initial selected head is the only
stack premise, supplied by the actual copying entrance in certificate. -/
theorem Shape.to_body (target : record r f.negativeId .dupNeg = some tree)
    (decoded : fork tree = some (q,false)) (shape : Shape r f e)
    (selected : ∃ tail, ctx (labelKey r f.negativeId .dupNeg) = b :: tail) : Body r f b e ctx := by
  have request := NativeLamNonfrontKeys.request_labelKey target decoded
  induction shape generalizing ctx with
  | outer wire => exact .outer wire selected
  | binder live hp hn wire => exact .binder live hp hn wire
  | lam live hp hn wire _ ih => exact .lam live hp hn wire (ih selected)
  | app live hp hn wire _ _ ih₁ ih₂ => exact .app live hp hn wire (ih₁ selected) (ih₂ selected)
  | lapp live hp hn wire _ _ ih₁ ih₂ => exact .lapp live hp hn wire (ih₁ selected) (ih₂ selected)
  | @dupNeg n e c live hp hn wire body ih =>
    apply Body.dupNeg live hp hn wire
    apply ih
    obtain ⟨tail,top⟩ := selected
    refine ⟨tail,?_⟩
    have different := NativeLamNonfrontKeys.other_labelKey_ne (kind := Tag.dupNeg) target decoded hn
    simpa only [push,request,if_neg (Ne.symm different)] using (request ▸ top)
  | @dupPos n e live hp hn wire left right ih₁ ih₂ =>
    have different := NativeLamNonfrontKeys.other_labelKey_ne (kind := Tag.dupPos) target decoded hn
    cases stack : ctx (labelKey r n .dupPos) with
    | nil => exact .empty live hp hn wire stack
    | cons c tail =>
      have keep : ∃ rest, setStack ctx (labelKey r n .dupPos) tail
          (labelKey r f.negativeId .dupNeg) = b :: rest := by
        obtain ⟨rest,top⟩ := selected
        refine ⟨rest,?_⟩
        simpa only [setStack,request,if_neg (Ne.symm different)] using (request ▸ top)
      cases c with
      | false => exact .dupPos live hp hn wire stack (ih₁ keep)
      | true => exact .dupPos live hp hn wire stack (ih₂ keep)

/-- For every incoming context, actual non-front history plus finite old
geometry constructs the full keyed certificate. In particular the copied
binder's selected-head obligations are conclusions, not assumptions. -/
theorem certificate (target : record r f.negativeId .dupNeg = some tree)
    (decoded : fork tree = some (q,false)) (shape : Shape r f (.port f.positiveId 2))
    (b : Bool) (ctx : Context Key) :
    Body r f b (.port f.positiveId 2) (push (labelKey r f.negativeId .dupNeg) b ctx) :=
  shape.to_body target decoded ⟨ctx (labelKey r f.negativeId .dupNeg),by simp [push]⟩

/-- A real LAM-copy whose request publicly decodes non-front preserves
complete finite readback on every selected branch and common input stack,
assuming only the stated finite old-wire geometry and owner freshness.
No arbitrary front=true request is covered by this history argument. -/
theorem iff_readable (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (target : record r f.negativeId .dupNeg = some tree)
    (decoded : fork tree = some (q,false))
    (shape : Shape r f (.port f.positiveId 2))
    (entry : r.net.HasWire root (.port f.negativeId (b.toNat+1)))
    (away : root.away f.positiveId f.negativeId)
    (oldFresh : f.positiveId ∉ env) (newFresh : f.before.nextId+b.toNat ∉ env)
    (ctx : Context Key) :
    (∃ fuel, rawRead r.net (labelKey r) fuel env ctx root = some term) ↔
      (∃ fuel, rawRead u.net (labelKey u) fuel env ctx root = some term) :=
  NativeLamFanBodyRead.iff_readable closed pre edge act (certificate target decoded shape b ctx)
    entry away oldFresh newFresh

end S8S10.PortOrigin.NativeLamNonfrontBody
