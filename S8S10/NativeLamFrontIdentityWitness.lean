import S8S10.NativeLamRequestRevisitWitness

/-! A fixed reachable front=true copy whose old body really reads the
copied binder: delta (lambda u. lambda v. v). -/
namespace S8S10.PortOrigin.NativeLamFrontIdentityWitness

open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)
open NativeBalancedFanRead (rawMove rawRead)
open FanContext (Context)

abbrev Key := Option ForkKey
def oracle : Oracle := fun _ _ _ => true
def source : Term := .app (.lam (.app (.var 0) (.var 0))) (.lam (.lam (.var 0)))
def advance (r : RefState) (i j : Nat) (a b : Tag) : RefState :=
  ⟨contract nativeSignature r.net i j a b ((nativeRhs true a b).getD default),
    frameOf oracle r i j a b :: r.past⟩
def s0 : RefState := ⟨compileRoot (fun _ => true) source,[]⟩
def f0 := frameOf oracle s0 2 1 .lam .app
def s1 := advance s0 2 1 .lam .app
def f1 := frameOf oracle s1 5 4 .lam .dupNeg
def s2 := advance s1 5 4 .lam .dupNeg
def f2 := frameOf oracle s2 8 3 .lam .app
def s3 := advance s2 8 3 .lam .app
def targetFrame := frameOf oracle s3 6 11 .lam .dupNeg
def s4 := advance s3 6 11 .lam .dupNeg

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]
theorem fire0 : RefFire oracle s0 f0 s1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire1 : RefFire oracle s1 f1 s2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem fire2 : RefFire oracle s2 f2 s3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem pre3 : Schedule.Steps (RefStep oracle) 3 (refInit (fun _ => true) source) s3 :=
  .cons ⟨f0,fire0⟩ (.cons ⟨f1,fire1⟩ (.cons ⟨f2,fire2⟩ .nil))

theorem targetFire : RefFire oracle s3 targetFrame s4 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
theorem target_action : targetFrame.action = NativeLamCopyPorts.lambdaCopy := rfl
theorem target_base : targetFrame.before.nextId = 12 := rfl

def requestKey : ForkKey := .input (.site [.fn] (.fork []))
def requestTree : TotalProducerHistory.Tree CompiledSiteNames.Name :=
  .output f1.action 3 (.input (.site [.arg] .syntax))
    (.input (.site [.fn] (.fork [])))

theorem request_record : record s3 11 .dupNeg = some requestTree := rfl
theorem request_front : fork requestTree = some (requestKey,true) := rfl
theorem request_key : labelKey s3 11 .dupNeg = some requestKey := rfl

/-- The actual old body is the identity wire of the consumed lambda 6. -/
theorem body_wire : s3.net.HasWire (.port 6 2) (.port 6 1) := by
  unfold Net.HasWire
  decide +kernel

theorem body_move (ctx : Context Key) :
    rawMove s3.net (labelKey s3) (.port 6 2) ctx = (.binder 6,ctx) := rfl

theorem copied_binder_read (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 1 [6] ctx (.port 6 2) = some (.var 0) := rfl

/-- Public root traversal includes the initial demand wrapper, then the
real request auxiliary and lambda before the copied-binder leaf. -/
theorem root_mates :
    Readback.mate s3.net (.pin 0) = some (.port 0 1) ∧
    Readback.mate s3.net (.port 0 0) = some (.port 11 1) ∧
    Readback.mate s3.net (.port 11 0) = some (.port 6 0) ∧
    Readback.mate s3.net (.port 6 2) = some (.port 6 1) := ⟨rfl,rfl,rfl,rfl⟩

theorem old_root_read (ctx : Context Key) :
    rawRead s3.net (labelKey s3) 4 [] ctx (.pin 0) = some (.lam (.var 0)) := rfl

/-- Independent execution confirms the actual target. This equation is
available as a fixture check, not as a premise for a generic transfer. -/
theorem new_root_read (ctx : Context Key) :
    rawRead s4.net (labelKey s4) 5 [] ctx (.pin 0) = some (.lam (.var 0)) := rfl

theorem target_fronts :
    (record s4 14 .dupPos).bind fork = some (requestKey,true) ∧
    (record s4 15 .dupNeg).bind fork = some (requestKey,true) := ⟨rfl,rfl⟩

end S8S10.PortOrigin.NativeLamFrontIdentityWitness
