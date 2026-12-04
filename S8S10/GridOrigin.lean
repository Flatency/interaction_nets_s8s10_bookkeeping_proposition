import S8S10.RepeatedGridPorts
import S8S10.FanChainFrames

namespace S8S10.PortOrigin.GridOrigin

open RepeatedGridPorts (End traceUse birthUse matchesAt)
open Schedule (Steps)

private theorem guard_ok {α : Type} {x : α} {P : Prop} [Decidable P] {tail : PUnit → Option α}
    (h : (guard P >>= tail) = some x) : P := by
  by_cases ok : P
  · exact ok
  simp [guard,ok,failure] at h

theorem fork_layout {id : Nat} (born : birthUse .fork f past id = some j) :
    f.before.nextId ≤ id ∧ f.action.positive = .dupPos ∧ f.action.negative = .dupNeg ∧
    f.action.pairing.getD false = false ∧ (id - f.before.nextId = 2 ∨ id - f.before.nextId = 3) ∧
    RepeatedBinderPorts.matches ⟨f.before,past⟩ f.positiveId f.negativeId = true := by
  unfold birthUse at born
  obtain bound := guard_ok born
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp born
  obtain ⟨patch,hp,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  have tag := guard_ok h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨point,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases point <;> try contradiction
  have both := guard_ok h
  simp only [Bool.and_eq_true,beq_iff_eq] at both
  obtain ⟨pos,neg⟩ := both
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  have cross := guard_ok h
  have tag := beq_iff_eq.mp tag
  have mem : (id - f.before.nextId, End.fork.tag) ∈ patch.nodes := by
    obtain ⟨left,right,nodes,_⟩ := List.lookup_eq_some_iff.mp tag
    simp [nodes]
  rw [pos,neg] at hp
  cases bit : f.action.pairing.getD false <;> rw [bit] at hp <;> cases Option.some.inj hp
  · change (_,Tag.dupPos) ∈ [(0,Tag.dupNeg),(1,.dupNeg),(2,.dupPos),(3,.dupPos)] at mem
    exact ⟨bound,pos,neg,rfl,by simpa using mem,cross⟩
  · contradiction

theorem application_layout {id : Nat} (born : birthUse .application f past id = some j) :
    f.before.nextId ≤ id ∧ f.action.positive = .lapp ∧ f.action.negative = .dupNeg := by
  unfold birthUse at born
  have bound := guard_ok born
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp born
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨point,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases point <;> try contradiction
  have tests := guard_ok h
  simp only [Bool.and_eq_true,beq_iff_eq] at tests
  exact ⟨bound,tests.1⟩

theorem comm_bit (fire : RefFire o s f u)
    (pos : f.action.positive = .dupPos) (neg : f.action.negative = .dupNeg)
    (bit : f.action.pairing.getD false = false) : f.action.pairing = some false := by
  cases fire with
  | fire _ _ =>
    simp only [frameOf,actionOf] at pos neg bit ⊢
    simp_all

/-- A recognized use grid contains an actual earlier COMM at a recognized
    binder crossing, independently of every oracle choice on the prefix. -/
theorem prior_comm (pre : Steps (RefStep o) k RepeatedTrace.initial r)
    (seen : matchesAt r p n j = true) :
    ∃ f ∈ r.past, f.action.pairing = some false := by
  obtain ⟨later,f,older,eq,_,_,born⟩ :=
    RepeatedGridPorts.traceUse_iff.mp (RepeatedGridPorts.births seen).1
  obtain ⟨_,pos,neg,bit,_⟩ := fork_layout born
  obtain ⟨_,_,_,fire⟩ := refFire_at_history pre eq
  have pair : f.action.pairing = some false := comm_bit fire pos neg bit
  exact ⟨f,by simp [eq],pair⟩

end S8S10.PortOrigin.GridOrigin
