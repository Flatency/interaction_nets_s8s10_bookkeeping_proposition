import S8S10.NativeLamDynamicRead
import S8S10.NativeLamReadTrace

/-! A fixed closed compiled prefix with a live front=true lambda request
and a distinct retained same-key negative/positive fan pair on an actual
path to the copied binder. No source or schedule enumeration is used. -/
namespace S8S10.PortOrigin.NativeLamBalancedFrontWitness

open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)
open NativeBalancedFanRead (rawMove rawRead setStack)
open FanContext (Context push)
open NativeRelationalRead (Point)
open NativeLamReadTrace (Trace)

abbrev Key := Option ForkKey
def oracle : Oracle := fun _ _ _ => true
def operand : Term := .lam (.lam (.app (.var 1) (.lam (.app (.var 0) (.var 1)))))
def source : Term := .app (.lam (.app (.var 0) (.var 0))) operand

def advance (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf oracle r i j a b :: r.past⟩
def s0 : RefState := ⟨compileRoot (fun _ => true) source,[]⟩
def f0 := frameOf oracle s0 2 1 .lam .app
def s1 := advance s0 2 1 .lam .app
def f1 := frameOf oracle s1 5 4 .lam .dupNeg
def s2 := advance s1 5 4 .lam .dupNeg
def f2 := frameOf oracle s2 12 7 .dupPos .app
def s3 := advance s2 12 7 .dupPos .app
def f3 := frameOf oracle s3 8 16 .lam .dupNeg
def s4 := advance s3 8 16 .lam .dupNeg
def f4 := frameOf oracle s4 20 9 .dupPos .app
def s5 := advance s4 20 9 .dupPos .app

theorem closed : source.Closed := by simp [source,operand,Term.Closed,Term.Scoped]
theorem fire0 : RefFire oracle s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire1 : RefFire oracle s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire2 : RefFire oracle s2 f2 s3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire3 : RefFire oracle s3 f3 s4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire4 : RefFire oracle s4 f4 s5 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem pre5 : Schedule.Steps (RefStep oracle) 5 (refInit (fun _ => true) source) s5 :=
  .cons ⟨f0,fire0⟩ (.cons ⟨f1,fire1⟩ (.cons ⟨f2,fire2⟩ (.cons ⟨f3,fire3⟩ (.cons ⟨f4,fire4⟩ .nil))))

/-- Both the lambda request and the local balanced fan pair remain active. -/
theorem live_pairs :
    ActiveAt nativeSignature s5.net 6 13 .lam .dupNeg ∧
    ActiveAt nativeSignature s5.net 25 21 .dupPos .dupNeg := by
  unfold ActiveAt Net.HasWire
  decide +kernel

def requestKey : ForkKey := .input (.site [.fn] (.fork []))

/-- All five fan records are decoded from the actual producer history. -/
theorem actual_keys :
    (record s5 13 .dupNeg).bind fork = some (requestKey,true) ∧
    (record s5 17 .dupPos).bind fork = some (requestKey,true) ∧
    (record s5 21 .dupNeg).bind fork = some (requestKey,true) ∧
    (record s5 25 .dupPos).bind fork = some (requestKey,true) ∧
    (record s5 24 .dupNeg).bind fork = some (requestKey,true) := ⟨rfl,rfl,rfl,rfl,rfl⟩

abbrev move := rawMove s5.net (labelKey s5)

private theorem pop_push (b : Bool) (ctx : Context Key) :
    setStack (push (some requestKey) b ctx) (some requestKey) (ctx (some requestKey)) = ctx := by
  funext key
  by_cases h : key = some requestKey <;> simp [setStack,push,h]

/-- The copied body's return front first consumes the chosen request bit. -/
theorem outer_pop (b : Bool) (ctx : Context Key) :
    move (.port 6 2) (push (some requestKey) b ctx) =
      (.follow (.port 17 (b.toNat+1)),ctx) := by
  have layer : move (.port 6 2) (push (some requestKey) b ctx) =
      (.follow (.port 17 (b.toNat+1)),
        setStack (push (some requestKey) b ctx) (some requestKey) (ctx (some requestKey))) := by
    cases b <;> rfl
  simpa only [pop_push] using layer

/-- This retained negative front introduces a bit with the very same key
as the pending copy request, not merely some independent internal key. -/
theorem local_push (b : Bool) (ctx : Context Key) :
    move (.port (18+b.toNat) 2) ctx =
      (.follow (.port 21 0),push (some requestKey) b ctx) := by
  cases b <;> rfl

/-- The next actual move crosses its principal mate, the same-key positive
front, and removes exactly that bit, restoring the complete input context. -/
theorem local_pop (b : Bool) (ctx : Context Key) :
    move (.port 21 0) (push (some requestKey) b ctx) =
      (.follow (.port 25 (b.toNat+1)),ctx) := by
  have layer : move (.port 21 0) (push (some requestKey) b ctx) =
      (.follow (.port 25 (b.toNat+1)),
        setStack (push (some requestKey) b ctx) (some requestKey) (ctx (some requestKey))) := by
    cases b <;> rfl
  simpa only [pop_push] using layer

/-- The final retained negative front restores the branch before querying
the copied binder. Its principal is directly wired to that binder. -/
theorem final_push (b : Bool) (ctx : Context Key) :
    move (.port (22+b.toNat) 1) ctx =
      (.follow (.port 24 0),push (some requestKey) b ctx) := by
  cases b <;> rfl

theorem copied_binder (ctx : Context Key) : move (.port 24 0) ctx = (.binder 6,ctx) := rfl

theorem principal_mates :
    Readback.mate s5.net (.port 21 0) = some (.port 25 0) ∧
    Readback.mate s5.net (.port 24 0) = some (.port 6 1) := ⟨rfl,rfl⟩

def rootPoint (ctx : Context Key) : Point Key := ⟨[],(.pin 0,ctx)⟩
def binderPoint (b : Bool) (ctx : Context Key) : Point Key :=
  ⟨[18+b.toNat,6,10+b.toNat],(.port 24 0,push (some requestKey) b ctx)⟩

/-- Each application branch has a genuine root-to-copied-binder descent.
The balanced pair and final branch restoration occur on this same path. -/
theorem to_copied_binder (b : Bool) (ctx : Context Key) :
    Trace move (rootPoint ctx) [18+b.toNat,6,10+b.toNat] (binderPoint b ctx) := by
  refine .follow (ctx := ctx) (e := .port 0 0) rfl ?_
  cases b
  · refine .app_fn rfl ?_
    refine .lam (owners := [18,6]) rfl ?_
    refine .follow rfl ?_
    refine .lam (owners := [18]) rfl ?_
    refine .follow (outer_pop false ctx) ?_
    refine .app_arg rfl ?_
    refine .lam (owners := []) rfl ?_
    refine .follow (local_push false ctx) ?_
    refine .follow (local_pop false ctx) ?_
    refine .app_arg rfl ?_
    exact .follow (final_push false ctx) .refl
  · refine .app_arg rfl ?_
    refine .lam (owners := [19,6]) rfl ?_
    refine .follow rfl ?_
    refine .lam (owners := [19]) rfl ?_
    refine .follow (outer_pop true ctx) ?_
    refine .app_arg rfl ?_
    refine .lam (owners := []) rfl ?_
    refine .follow (local_push true ctx) ?_
    refine .follow (local_pop true ctx) ?_
    refine .app_arg rfl ?_
    exact .follow (final_push true ctx) .refl

/-- Complete old reading succeeds for every incoming stack. -/
theorem root_read (ctx : Context Key) :
    rawRead s5.net (labelKey s5) 13 [] ctx (.pin 0) = some (.app operand operand) := rfl

theorem terminal_read (b : Bool) (ctx : Context Key) :
    rawRead s5.net (labelKey s5) 1 [18+b.toNat,6,10+b.toNat]
      (push (some requestKey) b ctx) (.port 24 0) = some (.var 1) := by
  cases b <;> rfl


/-- The matching branch is an actual chain through ordinary syntax, not
an asserted direct wire between the fan auxiliaries. -/
theorem same_branch_mates (b : Bool) :
    Readback.mate s5.net (.port 17 (b.toNat+1)) = some (.port (14+b.toNat) 2) ∧
    Readback.mate s5.net (.port (14+b.toNat) 1) = some (.port (18+b.toNat) 0) ∧
    Readback.mate s5.net (.port (18+b.toNat) 2) = some (.port 21 (b.toNat+1)) ∧
    Readback.mate s5.net (.port 25 (b.toNat+1)) = some (.port (22+b.toNat) 2) ∧
    Readback.mate s5.net (.port (22+b.toNat) 1) = some (.port 24 (b.toNat+1)) := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- After the outer pop, ordinary application/lambda descent leaves the
context unchanged until the negative front on the matching branch. -/
theorem between_outer_and_local (b : Bool) (env : List Nat) (ctx : Context Key) :
    Trace move ⟨env,(.port 17 (b.toNat+1),ctx)⟩ [18+b.toNat]
      ⟨(18+b.toNat)::env,(.port (18+b.toNat) 2,ctx)⟩ := by
  cases b <;> exact .app_arg rfl (.lam (owners := []) rfl .refl)

/-- After the local positive pop, the actual application argument leads
to the matching final negative auxiliary without changing the context. -/
theorem between_local_and_final (b : Bool) (env : List Nat) (ctx : Context Key) :
    Trace move ⟨env,(.port 25 (b.toNat+1),ctx)⟩ []
      ⟨env,(.port (22+b.toNat) 1,ctx)⟩ := by
  cases b <;> exact .app_arg rfl .refl

/-- The extra retained lambda does not duplicate the copied owner. -/
theorem binder_positions (b : Bool) :
    NativeBalancedFanRead.positions [18+b.toNat,6,10+b.toNat] 6 = [1] ∧
    [18+b.toNat,6,10+b.toNat].Nodup := by
  cases b <;> constructor <;> decide

end S8S10.PortOrigin.NativeLamBalancedFrontWitness
