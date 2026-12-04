import S8S10.TraceBindingTables

namespace S8S10.PortOrigin.ProducerBindingTransport

open SocketCausality (Tree atNode)
open TraceBindingTables (Saved Identifies)
open SourceHistoryJoin (Contact)
open HistoryOracle (LiveFan)
open FiniteSourceHistory (run initial)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace)

abbrev Key := Tree × Tree

/-- Ordered principal producers. Only the ancestors' actual actions and
    output slots are present. The current step and its pairing bit are absent. -/
def key (r : RefState) (p n : Nat) : Option Key := do
  return (← atNode r p .dupPos, ← atNode r n .dupNeg)

theorem key_iff : key r p n = some k ↔
    atNode r p .dupPos = some k.1 ∧ atNode r n .dupNeg = some k.2 := by
  obtain ⟨x,y⟩ := k
  cases h : atNode r p .dupPos <;> cases j : atNode r n .dupNeg <;> simp [key,h,j]

/-- A missing lookup on both sides does not identify two contacts. -/
def Same (r : RefState) (p n : Nat) (u : RefState) (a b : Nat) : Prop :=
  ∃ k, key r p n = some k ∧ key u a b = some k

theorem cells (base : r.initialNet = u.initialNet)
    (left : LiveFan r p n) (right : LiveFan u a b) (same : Same r p n u a b) :
    FanJointWitness.cells r p n = FanJointWitness.cells u a b := by
  obtain ⟨k,h,j⟩ := same
  obtain ⟨x,y⟩ := key_iff.mp h
  obtain ⟨z,w⟩ := key_iff.mp j
  have dyn : DynamicBinderMeeting.locate r p n = DynamicBinderMeeting.locate u a b := by
    apply Option.ext
    intro d
    rw [DynamicBinderMeeting.locate_iff,DynamicBinderMeeting.locate_iff]
    constructor
    · rintro ⟨_,⟨l,hl,dl⟩,⟨v,hv,dv⟩⟩
      exact ⟨right,⟨l,z.trans (x.symm.trans hl),base ▸ dl⟩,⟨v,w.trans (y.symm.trans hv),base ▸ dv⟩⟩
    · rintro ⟨_,⟨l,hl,dl⟩,⟨v,hv,dv⟩⟩
      exact ⟨left,⟨l,x.trans (z.symm.trans hl),base.symm ▸ dl⟩,⟨v,y.trans (w.symm.trans hv),base.symm ▸ dv⟩⟩
  have frozen : FrozenFanContact.locate r p n = FrozenFanContact.locate u a b := by
    simp [FrozenFanContact.locate,left,right,x,y,z,w,base,guard]
  simp only [FanJointWitness.cells,dyn,frozen]

theorem saved_iff (base : c.state.initialNet = d.state.initialNet)
    (left : LiveFan c.state c.positive c.negative) (right : LiveFan d.state d.positive d.negative)
    (same : Same c.state c.positive c.negative d.state d.positive d.negative) :
    Saved c t xs table ↔ Saved d t xs table := by
  simp only [Saved,cells base left right same]

/-- The source scripts may differ as well as the native histories, handles,
    trace lengths and recorded bits. Each side supplies only a complete report. -/
theorem same_table (base : c.state.initialNet = d.state.initialNet)
    (left : LiveFan c.state c.positive c.negative) (right : LiveFan d.state d.positive d.negative)
    (same : Same c.state c.positive c.negative d.state d.positive d.negative)
    (first : Saved c t xs table) (second : Saved d t ys other) : table = other :=
  TraceBindingTables.unique ((saved_iff base left right same).mp first) second

/-- At the second live pair derive both the table and the physical choice
    from the first source observation. No matching candidate bits are needed. -/
theorem transport (ct : t.Closed) (pre : Steps (RefStep o) l (refInit A t) r)
    (base : c.state.initialNet = r.initialNet) (left : LiveFan c.state c.positive c.negative)
    (right : LiveFan r p n) (same : Same c.state c.positive c.negative r p n)
    (observed : Identifies c t xs table) :
    compareRequests r p n = c.answer ∧ Identifies ⟨r,p,n,c.answer⟩ t xs table := by
  let d : Contact := ⟨r,p,n,c.answer⟩
  have move := saved_iff (c := c) (d := d) (t := t) (xs := xs) (table := table) base left right same
  have newTable : Identifies d t xs table :=
    ⟨move.mp observed.1,fun _ _ other => TraceBindingTables.unique other (move.mp observed.1),observed.2.2⟩
  have seen := (TraceBindingTables.identifies_iff (RefState.source_of_steps ct pre)).mp ⟨table,newTable⟩
  obtain ⟨hist,wit⟩ := FanBindingSearch.support_iff.mp (FanBindingPrefix.support_iff.mpr ⟨xs,seen⟩)
  change FanBindingSearch.Witness r p n hist c.answer at wit
  refine ⟨?_,newTable⟩
  cases answer : c.answer with
  | false =>
    rw [answer] at wit
    exact (DynamicBinderSpec.agreement ct pre ⟨hist,false,wit⟩).2
  | true =>
    rw [answer] at wit
    exact (FanBindingSearch.agreement ct pre ⟨hist,wit⟩).2

/-- Every successful dynamic/frozen witness supplies both causal producers.
    Naming is a consequence of a successful source observation. -/
theorem named_of_seen {c : Contact} (obs : c.seen xs) : (key c.state c.positive c.negative).isSome = true := by
  obtain ⟨ms,hit⟩ := FanBindingSearch.support_iff.mp (FanBindingPrefix.support_iff.mpr ⟨xs,obs⟩)
  cases bit : c.answer with
  | false =>
    rw [bit] at hit
    obtain ⟨_,found,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,⟨_,p,_⟩,⟨_,n,_⟩⟩ := DynamicBinderMeeting.locate_iff.mp found
    simp [key,p,n]
  | true =>
    rw [bit] at hit
    obtain ⟨_,_,_,found,_,_,_,_⟩ := FrozenFanContact.query_hit hit
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,p,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,n,_⟩ := Option.bind_eq_some_iff.mp rest
    simp [key,p,n]

end S8S10.PortOrigin.ProducerBindingTransport
