import S8S10.NativeCommCopiedDomain

/-! Finite, executable path-support certificates for front=false COMM.
The certificate checks actual mates and reader children, not readback results.
Excluded-key positive consumers outside the certified domain are unrestricted. -/
namespace S8S10.PortOrigin.NativeCommCopiedPath
open NativeBalancedFanRead (action rawMove)
open NativeCommFrontAlignment (Key move Valid)
open NativeCommCopiedLocal (Family SafeNext)
open NativeCommCopiedDomain (ClosedDomain)
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (ForkKey fork)
open NativeReadCorridorTransfer (Children)
open NativeAnnCorridor (slot)
open CommInstalledPorts (comm)

/-- Only the recursive reader exits; binder/stuck layers have none. -/
def children : Readback.View → List Endpoint
  | .abstraction n => [.port n 2]
  | .application f a => [f,a]
  | .follow e => [e]
  | _ => []

theorem children_iff : Children D v ↔ ∀ e ∈ children v, D e := by
  cases v <;> simp [Children,children]

/-- One action inspects at most a single stack head. Three constant sample
contexts therefore cover ALL its possible views, not just a finite fuel run. -/
theorem action_samples [DecidableEq K] (entry : Option (Tag × K)) (n s : Nat)
    (ctx : FanContext.Context K) :
    (action entry n s ctx).1 = (action entry n s (fun _ => [])).1 ∨
    (action entry n s ctx).1 = (action entry n s (fun _ => [false])).1 ∨
    (action entry n s ctx).1 = (action entry n s (fun _ => [true])).1 := by
  cases entry with
  | none => exact .inl rfl
  | some pair =>
    rcases pair with ⟨tag,key⟩
    cases tag <;> rcases s with _ | (_ | (_ | s)) <;> try exact .inl rfl
    cases top : ctx key with
    | nil => exact .inl (by simp [action,top])
    | cons b tail =>
      cases b
      · exact .inr (.inl (by simp [action,top]))
      · exact .inr (.inr (by simp [action,top]))

theorem move_samples (ctx : FanContext.Context Key) :
    (move r e ctx).1 = (move r e (fun _ => [])).1 ∨
    (move r e ctx).1 = (move r e (fun _ => [false])).1 ∨
    (move r e ctx).1 = (move r e (fun _ => [true])).1 := by
  unfold move rawMove
  cases Readback.mate r.net e with
  | none => exact .inl rfl
  | some ep =>
    cases ep with
    | pin => exact .inl rfl
    | port n s => exact action_samples _ n s ctx

def samples (r : RefState) (e : Endpoint) : List Endpoint :=
  children (move r e (fun _ => [])).1 ++
  children (move r e (fun _ => [false])).1 ++
  children (move r e (fun _ => [true])).1

theorem samples_cover (ctx : FanContext.Context Key) :
    ∀ d ∈ children (move r e ctx).1, d ∈ samples r e := by
  intro d hd
  rcases move_samples (r := r) (e := e) ctx with h | h | h
  all_goals rw [h] at hd
  · simp only [samples,List.mem_append]; exact .inl (.inl hd)
  · simp only [samples,List.mem_append]; exact .inl (.inr hd)
  · simp only [samples,List.mem_append]; exact .inr hd

/-- Recognize a real old negative auxiliary entrance into the fired pair. -/
def enters (r : RefState) (f : Frame) (e : Endpoint) : Bool :=
  match Readback.mate r.net e with
  | some (.port n s) => n == f.negativeId && (s == 1 || s == 2)
  | _ => false

/-- A COMM crossing closes at either old P auxiliary; otherwise take every
possible actual one-layer child. The internal N principal is not a domain exit. -/
def next (r : RefState) (f : Frame) (e : Endpoint) : List Endpoint :=
  if enters r f e then [.port f.positiveId 1,.port f.positiveId 2] else samples r e

def safe (r : RefState) (p q : ForkKey) (e : Endpoint) : Bool :=
  match Readback.mate r.net e with
  | some (.port n 0) =>
    if Readback.label r.net n == some .dupPos then
      !(labelKey r n .dupPos == some q ||
        labelKey r n .dupPos == some (.copy p false q) ||
        labelKey r n .dupPos == some (.copy p true q))
    else true
  | _ => true

theorem safe_iff : safe r p q e = true ↔ SafeNext r.net (labelKey r) (Family p q) e := by
  unfold safe SafeNext
  cases mate : Readback.mate r.net e with
  | none => simp
  | some ep =>
    cases ep with
    | pin => simp
    | port n s =>
      cases s with
      | zero =>
        cases lab : Readback.label r.net n with
        | none => simp [lab,NativeCommCopiedLocal.SafeAction]
        | some tag => cases tag <;> simp [lab,NativeCommCopiedLocal.SafeAction,Family,and_assoc]
      | succ s =>
        cases lab : Readback.label r.net n with
        | none => simp [lab,NativeCommCopiedLocal.SafeAction]
        | some tag => cases tag <;> simp [lab,NativeCommCopiedLocal.SafeAction]

/-- Finite structural checker. Every candidate entrance has negative polarity,
passes the support test, and contains all its actual possible exits. -/
def check (r : RefState) (bd : List Polarity) (f : Frame) (p q : ForkKey)
    (ports : List Endpoint) : Bool :=
  ports.all fun e => decide ((e,.neg) ∈ r.net.portList nativeSignature bd) &&
    decide (e ≠ .port f.negativeId 0) && safe r p q e &&
    (next r f e).all (fun d => ports.contains d)

/-- A successful finite check supplies the semantic closed-domain interface.
The domain need not include positive consumers in unrelated components. -/
theorem check_sound (wf : r.net.WellFormed nativeSignature bd)
    (checked : check r bd f p q ports = true) :
    ClosedDomain r bd f p q (fun e => e ∈ ports) := by
  have facts := checked
  simp only [check,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.contains_iff_mem] at facts
  have valid : ∀ e, e ∈ ports → Valid r.net bd f e := by
    intro e mem
    exact ⟨NativeAnnEntryGeometry.sign_mem.mp (facts e mem).1.1.1,(facts e mem).1.1.2⟩
  refine ⟨valid,fun e mem => safe_iff.mp (facts e mem).1.2,?_,?_⟩
  · intro e d mem wire outside ctx
    have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
    have noEntry : enters r f e = false := by
      cases d with
      | pin => simp [enters,mate]
      | port n s => simp [enters,mate,outside.2]
    apply children_iff.mpr
    intro child hc
    have found := samples_cover (r := r) (e := e) ctx child hc
    apply (facts e mem).2 child
    simpa only [next,noEntry,Bool.false_eq_true,ite_false] using found
  · intro e j mem wire i
    have mate := ReadbackSockets.mate_of_wire (FanNativeWires.Regular.of_wellFormed wf) wire
    have yesEntry : enters r f e = true := by cases j <;> simp [enters,mate,slot]
    apply (facts e mem).2 (.port f.positiveId (slot i))
    cases i <;> simp [next,yesEntry,slot]

/-- Path-supported conditional root theorem. It permits related positive
consumers outside ports, and does not assume equal recursive results. -/
theorem root_equiv (wf : r.net.WellFormed nativeSignature [.neg])
    (fire : RefFire o r f u) (act : f.action = comm)
    (left : record r f.positiveId .dupPos = some x)
    (right : record r f.negativeId .dupNeg = some y)
    (px : fork x = some (p,front)) (qy : fork y = some (q,false)) (ne : p ≠ q)
    (checked : check r [.neg] f p q ports = true) (root : .pin 0 ∈ ports)
    (ctx : FanContext.Context Key) :
    (∃ fuel, NativeBalancedFanRead.rawRead r.net (labelKey r) fuel [] ctx (.pin 0) = some term) ↔
    (∃ fuel, NativeBalancedFanRead.rawRead u.net (labelKey u) fuel [] ctx (.pin 0) = some term) :=
  NativeCommCopiedDomain.root_equiv wf fire act left right px qy ne (check_sound wf checked) root ctx

end S8S10.PortOrigin.NativeCommCopiedPath
