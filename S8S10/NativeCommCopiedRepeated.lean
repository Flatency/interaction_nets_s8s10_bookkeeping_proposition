import S8S10.NativeCommCopiedPath
import S8S10.RepeatedTrace

/-! A compiled ten-step witness for the support-excluded subclass.
The two fan decisions are explicit oracle data, not a public pairing theorem.
All key and read assertions use NativeRetainedFanNames / NativeBalancedFanRead. -/
namespace S8S10.PortOrigin.NativeCommCopiedRepeated
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (fork ForkKey)
open NativeCommCopiedDomain

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def oracle : Oracle := fun _ p n => p == 32 && n == 33

def fanStep (r : RefState) (p n : Nat) : RefState :=
  ⟨contract nativeSignature r.net p n .dupPos .dupNeg
    ((nativeRhs (oracle r p n) .dupPos .dupNeg).getD default),
   frameOf oracle r p n .dupPos .dupNeg :: r.past⟩

def before : RefState := fanStep RepeatedTrace.canonical 32 33
def after : RefState := fanStep before 28 15
def annFrame := frameOf oracle RepeatedTrace.canonical 32 33 .dupPos .dupNeg
def commFrame := frameOf oracle before 28 15 .dupPos .dupNeg

def p : ForkKey := .input (.site [.fn] (.fork []))
def q : ForkKey := .input (.site [.arg,.body,.fn] (.fork []))

private instance (g : Net Tag) (i j : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g i j a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

theorem ann_fire : RefFire oracle RepeatedTrace.canonical annFrame before :=
  .fire RepeatedTrace.simultaneous_meetings.2.1 (by rfl)

theorem comm_fire : RefFire oracle before commFrame after :=
  .fire (by decide +kernel) (by rfl)

theorem reachable : Schedule.Steps (RefStep oracle) 10 RepeatedTrace.initial after :=
  ((RepeatedTrace.canonical_reachable oracle).snoc ⟨_,ann_fire⟩).snoc ⟨_,comm_fire⟩

theorem before_wf : before.net.WellFormed nativeSignature [.neg] :=
  ann_fire.wellFormed RepeatedTrace.wellFormed.2.1

theorem recovered : (record before 28 .dupPos).bind fork = some (p,true) ∧
    (record before 15 .dupNeg).bind fork = some (q,false) := by decide +kernel

theorem distinct : p ≠ q := by decide +kernel

theorem no_consumers : NoRetainedConsumers before commFrame p q := by
  have nodes : before.net.nodes.all (fun nt => nt.2 != .dupPos || nt.1 == 20 || nt.1 == 28) = true := by decide +kernel
  have key20 : labelKey before 20 .dupPos = some p := by decide +kernel
  intro n node hp _
  have id : n = 20 ∨ n = 28 := by
    simpa using (List.all_eq_true.mp nodes (n,.dupPos) node)
  rcases id with rfl | rfl
  · rw [key20]
    exact positive_outside distinct
  · exact False.elim (hp rfl)

theorem installed_keys :
    labelKey after 38 .dupNeg = some (.copy p false q) ∧
    labelKey after 39 .dupNeg = some (.copy p true q) ∧
    labelKey after 40 .dupPos = some p ∧ labelKey after 41 .dupPos = some p := by
  obtain ⟨x,hx,px⟩ := Option.bind_eq_some_iff.mp recovered.1
  obtain ⟨y,hy,qy⟩ := Option.bind_eq_some_iff.mp recovered.2
  have base : before.net.nextId = 38 := by decide +kernel
  have ff := NativeCommCopiedLocal.installed_keys comm_fire rfl hx hy px qy false false
  have tt := NativeCommCopiedLocal.installed_keys comm_fire rfl hx hy px qy true true
  simpa only [commFrame,frameOf,base,Bool.toNat_false,Bool.toNat_true,Nat.add_zero] using
    (show _ ∧ _ ∧ _ ∧ _ from ⟨ff.2.2.1,tt.2.2.1,ff.2.2.2,tt.2.2.2⟩)

theorem root_equiv (ctx : FanContext.Context (Option ForkKey)) :
    (∃ fuel, NativeBalancedFanRead.rawRead before.net (labelKey before) fuel [] ctx (.pin 0) = some term) ↔
    (∃ fuel, NativeBalancedFanRead.rawRead after.net (labelKey after) fuel [] ctx (.pin 0) = some term) := by
  obtain ⟨x,hx,px⟩ := Option.bind_eq_some_iff.mp recovered.1
  obtain ⟨y,hy,qy⟩ := Option.bind_eq_some_iff.mp recovered.2
  exact root_equiv_no_consumers before_wf comm_fire rfl hx hy px qy distinct no_consumers ctx

/-- The finite closure of the actual old root under the support checker.
It includes both possible exits of the fired pair, not just a tested read. -/
def rootPorts : List Endpoint :=
  [.pin 0, .port 0 0, .port 3 2, .port 4 2, .port 4 1,
   .port 5 2, .port 5 1, .port 23 2, .port 23 1, .port 22 2,
   .port 22 1, .port 27 2, .port 31 2, .port 26 2, .port 30 2,
   .port 35 2, .port 35 1, .port 34 2, .port 34 1, .port 37 0,
   .port 36 0, .port 28 1, .port 28 2]

theorem path_checked :
    NativeCommCopiedPath.check before [.neg] commFrame p q rootPorts = true := by
  decide +kernel

/-- Independently derive the regression's preservation from the finite path
certificate, without using its whole-net exclusion theorem. -/
theorem root_equiv_by_path (ctx : FanContext.Context (Option ForkKey)) :
    (∃ fuel, NativeBalancedFanRead.rawRead before.net (labelKey before) fuel [] ctx (.pin 0) = some term) ↔
    (∃ fuel, NativeBalancedFanRead.rawRead after.net (labelKey after) fuel [] ctx (.pin 0) = some term) := by
  obtain ⟨x,hx,px⟩ := Option.bind_eq_some_iff.mp recovered.1
  obtain ⟨y,hy,qy⟩ := Option.bind_eq_some_iff.mp recovered.2
  exact NativeCommCopiedPath.root_equiv before_wf comm_fire rfl hx hy px qy distinct
    path_checked (by simp [rootPorts]) ctx

def expected : Term := .lam (.app (.app (.var 0)
  (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 0))))
  (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 0))))

theorem before_read : NativeBalancedFanRead.rawRead before.net (labelKey before) 100 []
    (fun _ => []) (.pin 0) = some expected := by decide +kernel

theorem after_read : ∃ fuel, NativeBalancedFanRead.rawRead after.net (labelKey after) fuel []
    (fun _ => []) (.pin 0) = some expected :=
  (root_equiv_by_path (fun _ => [])).mp ⟨100,before_read⟩

end S8S10.PortOrigin.NativeCommCopiedRepeated
