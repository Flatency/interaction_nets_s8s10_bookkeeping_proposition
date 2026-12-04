import S8S10.VerifiedReplay
import S8S10.RepeatedInterleavings
import S8S10.PassiveGraph

namespace S8S10.PortOrigin.HistoryOracle.RepeatedFullRuns

open VerifiedReplay (run step)
open RepeatedInterleavings (PrefixOrder orders pos neg script)
open PassiveGraph (passive)

def normalForm : Term := .lam (.app (.app (.var 0) RepeatedSource.idTerm) RepeatedSource.idTerm)

theorem source_normal : RepeatedSource.source.NormalFormOf normalForm := by
  apply Term.normalizeFor_sound (fuel := 7)
  decide

private theorem clear_of_passive (g : Net Tag) (h : g.wires.all passive) :
    NoActivePair nativeSignature g := by
  intro i j a b active
  rcases active.2.2.2.2.2 with w | w <;> exact Bool.noConfusion (List.all_eq_true.mp h _ w)

def physicalBetas (r : RefState) : Nat :=
  r.past.countP fun f => f.action.positive == .lam && f.action.negative == .app

def physicalFans (r : RefState) (ann : Bool) : Nat :=
  r.past.countP fun f => f.action.pairing == some ann

/-- The endpoint has no principal-to-principal wire anywhere in the graph. -/
def Final (r : RefState) : Prop :=
  NoActivePair nativeSignature r.net ∧ ReadsRoot r.net normalForm ∧
  r.net.WellFormed nativeSignature [.neg] ∧ physicalBetas r = 7 ∧
  physicalFans r true = 5 ∧ physicalFans r false = 1 ∧ r.net.wires.all passive = true

theorem Final.passive_wires (h : Final r) : r.net.wires.all passive = true :=
  h.2.2.2.2.2.2

private def checkFinal (r : RefState) : Bool :=
  r.net.wires.all passive && ((Readback.readAt r.net 8 [] (.pin 0) == some normalForm) &&
  (r.net.wellFormedB nativeSignature [.neg] && ((physicalBetas r == 7) &&
  ((physicalFans r true == 5) && (physicalFans r false == 1)))))

private theorem checkFinal_sound (h : checkFinal r = true) : Final r := by
  simp only [checkFinal, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨clear_of_passive _ h.1, ⟨_,h.2.1⟩,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,h.1⟩

def pair (order : PrefixOrder) (w : List Bool) (i : Bool) : Nat × Nat :=
  (pos order w i, neg order w i)

/-- A scheduling choice uses only physical wires and principal signs. The
    checked step itself reads the actual labels and validates the choice. -/
private def orient (r : RefState) : Wire → Option (Nat × Nat)
  | (.port p 0, .port n 0) => do
    let tag ← r.net.nodes.lookup p
    return if tag.principal == .pos then (p,n) else (n,p)
  | _ => none

private def next (r : RefState) : Option {u // VerifiedStep r u} :=
  r.net.wires.findSome? fun wire => do
    let addr ← orient r wire
    let u ← (step r addr).toOption
    return ⟨u.val, by obtain ⟨f,h,_⟩ := u.property; exact ⟨f,h⟩⟩

private def finish : (k : Nat) → (s : RefState) →
    Option {r // Schedule.Steps VerifiedStep k s r}
  | 0, s => some ⟨s,.nil⟩
  | k+1, s => do
    let ⟨u,h⟩ ← next s
    let ⟨r,hs⟩ ← finish k u
    return ⟨r,.cons h hs⟩

private def LastAnn (r : RefState) : Prop :=
  r.past.head?.bind (·.action.pairing) = some true

private instance (r : RefState) : Decidable (LastAnn r) := by unfold LastAnn; infer_instance

def AnnAt (r : RefState) (address : Nat × Nat) (u : RefState) : Prop :=
  ∃ f, VerifiedFire r f u ∧ (f.positiveId,f.negativeId) = address ∧ f.action.pairing = some true

private theorem ann_of_last (edge : VerifiedReplay.AtAddress r a u) (ann : LastAnn u) :
    AnnAt r a u := by
  obtain ⟨f,h,ha⟩ := edge
  obtain ⟨o,fire⟩ := h.1
  exact ⟨f,h,ha, by cases fire; exact ann⟩

/-- The 23-step schedule, the two requested ANN steps in call order, and
    fourteen subsequent physical steps ending at the source normal form. -/
structure Complete (order : PrefixOrder) (w : List Bool) : Prop where
  path : ∃ meeting left both terminal,
    Schedule.Trace VerifiedReplay.AtAddress (script order w) RepeatedTrace.initial meeting ∧
    (script order w).length = 23 ∧
    AnnAt meeting (pair order w false) left ∧ AnnAt left (pair order w true) both ∧
    Schedule.Steps VerifiedStep 14 both terminal ∧ Final terminal

private def check (order : PrefixOrder) (w : List Bool) : Bool :=
  match run RepeatedTrace.initial (script order w) with
  | .error _ => false
  | .ok s =>
    match step s (pair order w false) with
    | .error _ => false
    | .ok l =>
      match step l.val (pair order w true) with
      | .error _ => false
      | .ok b =>
        (script order w).length == 23 && decide (LastAnn l.val) && decide (LastAnn b.val) &&
          (finish 14 b.val).any (fun t => checkFinal t.val)

private theorem of_check (ok : check order w = true) : Complete order w := by
  unfold check at ok
  split at ok
  next => contradiction
  next s hs =>
    split at ok
    next => contradiction
    next l _ =>
      split at ok
      next => contradiction
      next b _ =>
        cases ht : finish 14 b.val with
        | none => simp [ht] at ok
        | some t =>
          simp only [ht, Option.any_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
          exact ⟨s,l.val,b.val,t.val,VerifiedReplay.exact_trace hs,ok.1.1.1,
            ann_of_last l.property ok.1.1.2,ann_of_last b.property ok.1.2,t.property,checkFinal_sound ok.2⟩

private theorem join (a : Schedule.Steps VerifiedStep k r s) (b : Schedule.Steps VerifiedStep n s t) :
    Schedule.Steps VerifiedStep (k+n) r t := by
  induction a with
  | nil => simpa using b
  | cons edge _ ih => simpa [Nat.succ_add] using Schedule.Steps.cons edge (ih b)

theorem Complete.terminal_run (h : Complete order w) :
    ∃ r, Schedule.Steps VerifiedStep 39 RepeatedTrace.initial r ∧ Final r := by
  obtain ⟨s,l,b,r,path,len,⟨f,hf,_⟩,⟨g,hg,_⟩,last,done⟩ := h.path
  have first := VerifiedReplay.trace_steps path
  rw [len] at first
  exact ⟨r, join ((first.snoc ⟨f,hf⟩).snoc ⟨g,hg⟩) last,done⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certificate (order : PrefixOrder) : orders.all (check order) = true := by
  obtain ⟨calls,copies⟩ := order
  cases calls <;> cases copies <;> decide +kernel

/-- Four independently ordered prefixes times the twenty interleavings of the
    two call chains. All fan decisions on all 39 steps come from the source query. -/
theorem all_orders (order : PrefixOrder) (w : List Bool) (member : w ∈ orders) :
    Complete order w :=
  of_check (List.all_eq_true.mp (certificate order) w member)

end S8S10.PortOrigin.HistoryOracle.RepeatedFullRuns
