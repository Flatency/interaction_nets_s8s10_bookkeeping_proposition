import S8S10.NativeLamPendingFrontWitness

/-! A fixed extension of the existing closed-source five-step fixture.
The explicit reference oracle selects COMM at the already active pair 25/21.
This is not asserted to be a public-rule run, a successful complete-root read,
or a counterexample to LAM-copy readback preservation. -/
namespace S8S10.PortOrigin.NativeLamPendingOverlapWitness

open NativeLamBalancedFrontWitness (source s0 s1 s2 s3 s4 s5 f0 f1 f2 f3 f4 closed requestKey)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)
open NativeBalancedFanRead (rawMove rawRead setStack)
open NativeRelationalRead (Point)
open NativeLamReadTrace (Trace)
open NativeLamFanTrace (Events)
open NativeLamFanEvents (Event)
open FanContext (Context push)

abbrev Key := Option ForkKey
def oracle : Oracle := fun _ p n => !(p == 25 && n == 21)
def commFrame := frameOf oracle s5 25 21 .dupPos .dupNeg
def after : RefState :=
  ⟨contract nativeSignature s5.net 25 21 .dupPos .dupNeg
    ((nativeRhs false .dupPos .dupNeg).getD default),commFrame :: s5.past⟩

theorem pre5 : Schedule.Steps (RefStep oracle) 5 (refInit (fun _ => true) source) s5 := by
  have e0 : RefFire oracle s0 f0 s1 := by
    apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
  have e1 : RefFire oracle s1 f1 s2 := by
    apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
  have e2 : RefFire oracle s2 f2 s3 := by
    apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
  have e3 : RefFire oracle s3 f3 s4 := by
    apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
  have e4 : RefFire oracle s4 f4 s5 := by
    apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
  exact .cons ⟨f0,e0⟩ (.cons ⟨f1,e1⟩ (.cons ⟨f2,e2⟩ (.cons ⟨f3,e3⟩ (.cons ⟨f4,e4⟩ .nil))))

theorem comm_fire : RefFire oracle s5 commFrame after := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem compiled_reachable : source.Closed ∧
    Schedule.Steps (RefStep oracle) 6 (refInit (fun _ => true) source) after ∧
    commFrame.action = actionOf .dupPos .dupNeg false :=
  ⟨closed,pre5.snoc ⟨commFrame,comm_fire⟩,rfl⟩

theorem target_still_active : ActiveAt nativeSignature after.net 6 13 .lam .dupNeg := by
  unfold ActiveAt Net.HasWire
  decide +kernel

/-- The still-pending copy request has the same actual front=true key. -/
theorem actual_request_key :
    (record after 13 .dupNeg).bind fork = some (requestKey,true) := rfl

theorem actual_front_keys :
    (record after 17 .dupPos).bind fork = some (requestKey,true) ∧
    (record after 24 .dupNeg).bind fork = some (requestKey,true) ∧
    (record after 26 .dupNeg).bind fork = some (requestKey,true) ∧
    (record after 27 .dupNeg).bind fork = some (requestKey,true) ∧
    (record after 28 .dupPos).bind fork = some (requestKey,true) ∧
    (record after 29 .dupPos).bind fork = some (requestKey,true) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

abbrev move := rawMove after.net (labelKey after)
abbrev q : Key := some requestKey

private theorem pop_push (b : Bool) (ctx : Context Key) :
    setStack (push q b ctx) q (ctx q) = ctx := by
  funext k
  by_cases same : k = q <;> simp [setStack,push,same]

theorem outer_pop (b : Bool) (ctx : Context Key) :
    move (.port 6 2) (push q b ctx) =
      (.follow (.port 17 (b.toNat+1)),ctx) := by
  have layer : move (.port 6 2) (push q b ctx) =
      (.follow (.port 17 (b.toNat+1)),setStack (push q b ctx) q (ctx q)) := by
    cases b <;> rfl
  simpa only [pop_push] using layer

theorem outer_application (b : Bool) (ctx : Context Key) :
    move (.port 17 (b.toNat+1)) ctx =
      (.application (.port (14+b.toNat) 0) (.port (14+b.toNat) 1),ctx) := by
  cases b <;> rfl

theorem intermediate_lambda (b : Bool) (ctx : Context Key) :
    move (.port (14+b.toNat) 1) ctx = (.abstraction (18+b.toNat),ctx) := by
  cases b <;> rfl

theorem inner_pop (b c : Bool) (ctx : Context Key) :
    move (.port (18+b.toNat) 2) (push q c ctx) =
      (.follow (.port (28+b.toNat) (c.toNat+1)),ctx) := by
  have layer : move (.port (18+b.toNat) 2) (push q c ctx) =
      (.follow (.port (28+b.toNat) (c.toNat+1)),setStack (push q c ctx) q (ctx q)) := by
    cases b <;> cases c <;> rfl
  simpa only [pop_push] using layer

theorem grid_push (b c : Bool) (ctx : Context Key) :
    move (.port (28+b.toNat) (c.toNat+1)) ctx =
      (.follow (.port (26+c.toNat) 0),push q b ctx) := by
  cases b <;> cases c <;> rfl

theorem inner_application (c : Bool) (ctx : Context Key) :
    move (.port (26+c.toNat) 0) ctx =
      (.application (.port (22+c.toNat) 0) (.port (22+c.toNat) 1),ctx) := by
  cases c <;> rfl

theorem final_push (c : Bool) (ctx : Context Key) :
    move (.port (22+c.toNat) 1) ctx =
      (.follow (.port 24 0),push q c ctx) := by
  cases c <;> rfl

def bodyPoint (b c : Bool) (ctx : Context Key) : Point Key :=
  ⟨[6,10+b.toNat],(.port 6 2,push q b (push q c ctx))⟩
def binderPoint (b c : Bool) (ctx : Context Key) : Point Key :=
  ⟨[18+b.toNat,6,10+b.toNat],(.port 24 0,push q c (push q b ctx))⟩
def overlapPoint (b c : Bool) (ctx : Context Key) : Point Key :=
  ⟨[18+b.toNat,6,10+b.toNat],(.port (28+b.toNat) (c.toNat+1),ctx)⟩

/-- An actual intermediate descent already contains two pops and no push.
The older tail is exposed while both selected positive-front loans are open. -/
theorem overlap_prefix (b c : Bool) (ctx : Context Key) :
    Events after.net (labelKey after) q (bodyPoint b c ctx) [18+b.toNat]
      [.pop,.idle,.idle,.pop] (overlapPoint b c ctx) := by
  have path := Events.follow (g := after.net) (key := labelKey after) (target := q)
    (p := bodyPoint b c ctx) (outer_pop b (push q c ctx))
    (Events.app_arg (outer_application b (push q c ctx))
      (Events.lam (owners := []) (intermediate_lambda b (push q c ctx))
        (Events.follow (inner_pop b c ctx) Events.refl)))
  cases b <;> cases c <;> exact path

def word (b c : Bool) : List Event :=
  [.pop,.idle,.idle,.pop,.push b,.idle,.push c]

/-- Both pops precede either restoring push on this actual child descent.
The constructor indices compute eventAt from the actual net and keys. -/
theorem body_events (b c : Bool) (ctx : Context Key) :
    Events after.net (labelKey after) q (bodyPoint b c ctx) [18+b.toNat]
      (word b c) (binderPoint b c ctx) := by
  have path := Events.follow (g := after.net) (key := labelKey after) (target := q)
    (p := bodyPoint b c ctx) (outer_pop b (push q c ctx))
    (Events.app_arg (outer_application b (push q c ctx))
      (Events.lam (owners := []) (intermediate_lambda b (push q c ctx))
        (Events.follow (inner_pop b c ctx)
          (Events.follow (grid_push b c ctx)
            (Events.app_arg (inner_application c (push q b ctx))
              (Events.follow (final_push c (push q b ctx)) Events.refl))))))
  cases b <;> cases c <;> exact path

theorem body_trace (b c : Bool) (ctx : Context Key) :
    Trace move (bodyPoint b c ctx) [18+b.toNat] (binderPoint b c ctx) :=
  (body_events b c ctx).forget

/-- The body entrance is reached from the actual public boundary with one
additional incoming q bit. This is a descent, not complete root success. -/
theorem root_to_body (b c : Bool) (ctx : Context Key) :
    Trace move ⟨[],(.pin 0,push q c ctx)⟩ [6,10+b.toNat] (bodyPoint b c ctx) := by
  refine .follow (e := .port 0 0) (ctx := push q c ctx) rfl ?_
  cases b
  · refine .app_fn rfl ?_
    refine .lam (owners := [6]) rfl ?_
    refine .follow rfl ?_
    exact .lam (owners := []) rfl .refl
  · refine .app_arg rfl ?_
    refine .lam (owners := [6]) rfl ?_
    refine .follow rfl ?_
    exact .lam (owners := []) rfl .refl

theorem terminal_binder (ctx : Context Key) : move (.port 24 0) ctx = (.binder 6,ctx) := rfl

theorem stack_exchange (b c : Bool) (ctx : Context Key) :
    (bodyPoint b c ctx).cursor.2 q = b::c::ctx q ∧
    (binderPoint b c ctx).cursor.2 q = c::b::ctx q := by
  simp [bodyPoint,binderPoint,push]

/-- Equal bits still give two physical positive pops before either push;
this selected complete body is readable. No complete-root success follows. -/
theorem equal_bit_body_read (b : Bool) (ctx : Context Key) :
    rawRead after.net (labelKey after) 8 [6,10+b.toNat]
      (push q b (push q b ctx)) (.port 6 2) =
      some (.app (.var 1) (.lam (.app (.var 0) (.var 1)))) := by
  cases b <;> rfl

/-- Different bits select the other retained inner binder, which is absent
from this path's environment. Thus the argument descent is not evidence of
complete old-body success in the unequal-bit case. -/
theorem different_bit_function_fails (b c : Bool) (different : b ≠ c)
    (ctx : Context Key) (fuel : Nat) :
    rawRead after.net (labelKey after) fuel [18+b.toNat,6,10+b.toNat]
      ctx (.port (22+c.toNat) 0) = none := by
  cases fuel <;> cases b <;> cases c <;>
    first | exact False.elim (different rfl) | rfl

end S8S10.PortOrigin.NativeLamPendingOverlapWitness
