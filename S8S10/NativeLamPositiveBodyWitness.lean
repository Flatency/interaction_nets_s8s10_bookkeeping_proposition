import S8S10.NativeLamNonfrontWitness
import S8S10.NativeLamReadTrace
import S8S10.NativeLamObservedCheck

/-! A deterministic closed compiled source whose pending outer copy has a
body with a genuinely executed positive-fan selection. -/
namespace S8S10.PortOrigin.NativeLamPositiveBodyWitness

open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)
open NativeBalancedFanRead (rawMove rawRead setStack)
open FanContext (Context push)
open NativeRelationalRead (Point)
open NativeLamReadTrace (Trace)

abbrev Key := Option ForkKey
def oracle : Oracle := fun _ _ _ => true
-- (lambda h. h h) (lambda x. (lambda g. g g) (lambda z. z x))
def source : Term := .app (.lam (.app (.var 0) (.var 0)))
  (.lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 1)))))
def advance (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf oracle r i j a b :: r.past⟩
def s0 : RefState := ⟨compileRoot (fun _ => true) source,[]⟩
def f0 := frameOf oracle s0 2 1 .lam .app
def s1 := advance s0 2 1 .lam .app
def f1 := frameOf oracle s1 7 6 .lam .app
def s2 := advance s1 7 6 .lam .app
def f2 := frameOf oracle s2 10 9 .lam .dupNeg
def s3 := advance s2 10 9 .lam .dupNeg

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]
theorem fire0 : RefFire oracle s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire1 : RefFire oracle s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire2 : RefFire oracle s2 f2 s3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem pre3 : Schedule.Steps (RefStep oracle) 3 (refInit (fun _ => true) source) s3 :=
  .cons ⟨f0,fire0⟩ (.cons ⟨f1,fire1⟩ (.cons ⟨f2,fire2⟩ .nil))

theorem outer_active : ActiveAt nativeSignature s3.net 5 4 .lam .dupNeg := by
  unfold ActiveAt Net.HasWire
  decide +kernel

def outerKey : ForkKey := .input (.site [.fn] (.fork []))
def innerKey : ForkKey := .input (.site [.arg,.body,.fn] (.fork []))

theorem outer_nonfront : (record s3 4 .dupNeg).bind fork = some (outerKey,false) := rfl
theorem actual_fronts :
    (record s3 14 .dupPos).bind fork = some (innerKey,true) ∧
    (record s3 15 .dupNeg).bind fork = some (innerKey,true) := ⟨rfl,rfl⟩

def bodyValue : Term := .app (.lam (.app (.var 0) (.var 1))) (.lam (.app (.var 0) (.var 1)))

theorem body_read (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 6 [5] ctx (.port 5 2) = some bodyValue := rfl

theorem branch_read (b : Bool) (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 8 [] ctx (.port 3 b.toNat) = some (.lam bodyValue) := by
  cases b <;> rfl

abbrev move := rawMove s3.net (labelKey s3)
def bodyRoot (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[5],(.port 5 2,push (labelKey s3 4 .dupNeg) b ctx)⟩
def positivePoint (b c : Bool) (ctx : Context Key) : Point Key :=
  ⟨[12+c.toNat,5],(.port 11 0,push (some innerKey) c (push (labelKey s3 4 .dupNeg) b ctx))⟩

/-- Either application child reaches the shared positive fan with the
branch introduced by that child's actual new lambda body entrance. -/
theorem to_positive (b c : Bool) (ctx : Context Key) :
    Trace move (bodyRoot b ctx) [12+c.toNat] (positivePoint b c ctx) := by
  cases c
  · refine .app_fn rfl ?_
    refine .lam (owners := []) rfl ?_
    refine .follow rfl ?_
    exact .app_fn rfl .refl
  · refine .app_arg rfl ?_
    refine .lam (owners := []) rfl ?_
    refine .follow rfl ?_
    exact .app_fn rfl .refl

/-- The real selected successor succeeds; the other physical successor
would fail with this same environment. It is not evaluated on this branch. -/
theorem positive_selection (c : Bool) (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 2 [12+c.toNat,5]
      (push (some innerKey) c ctx) (.port 11 0) = some (.var 0) ∧
    rawRead s3.net (labelKey s3) 1 [12+c.toNat,5] ctx
      (.port 14 (if c then 1 else 2)) = none := by
  cases c <;> constructor <;> rfl


/-- The pending outer copy is now supplied as an actual native step. -/
def outerFrame := frameOf oracle s3 5 4 .lam .dupNeg
def s4 := advance s3 5 4 .lam .dupNeg

theorem outerFire : RefFire oracle s3 outerFrame s4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)

theorem outer_action : outerFrame.action = NativeLamCopyPorts.lambdaCopy := rfl

theorem outer_record : record s3 outerFrame.negativeId .dupNeg =
    some (.input (.site [.fn] (.fork []))) := rfl

theorem outer_entry (b : Bool) :
    s3.net.HasWire (.port 3 b.toNat) (.port outerFrame.negativeId (b.toNat+1)) := by
  cases b <;> unfold Net.HasWire <;> decide +kernel

theorem outer_away (b : Bool) :
    (Endpoint.port 3 b.toNat).away outerFrame.positiveId outerFrame.negativeId := by
  unfold Endpoint.away
  cases b <;> decide

/-- Six actual old body layers suffice. Each positive fan is inspected only
with the branch pushed by that child's body entrance. -/
theorem checked (b : Bool) (ctx : Context Key) :
    NativeLamReadNoReentryCheck.Avoid move 5 6
      (NativeLamObservedRead.bodyPoint s3 outerFrame b [] ctx) := by
  change (12 ≠ 5 ∧ (True ∧ True)) ∧ (13 ≠ 5 ∧ (True ∧ True))
  decide

/-- The finite old check and old successful read supply the hypotheses of
the generic transfer; no post-state read is used as an assumption. -/
theorem transferred_read (b : Bool) (ctx : Context Key) :
    ∃ fuel, rawRead s4.net (labelKey s4) fuel [] ctx (.port 3 b.toNat) = some (.lam bodyValue) := by
  exact NativeLamObservedCheck.forward_checked (q := outerKey)
    closed pre3 outerFire outer_action outer_record rfl (outer_entry b) (outer_away b)
    (by intro n member; cases member) (branch_read b ctx) (checked b ctx)

/-- At one positive-fan visit, the unselected physical binder is absent
from this lexical environment. Extra fuel cannot make that lookup succeed.
The other application child selects it under a different environment. -/
theorem unselected_fails (c : Bool) (ctx : Context Key) (fuel : Nat) :
    rawRead s3.net (labelKey s3) fuel [12+c.toNat,5] ctx
      (.port 14 (if c then 1 else 2)) = none := by
  cases fuel with
  | zero => rfl
  | succ fuel => cases c <;> rfl

end S8S10.PortOrigin.NativeLamPositiveBodyWitness
