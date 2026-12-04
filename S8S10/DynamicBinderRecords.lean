import S8S10.DynamicBinderContact

namespace S8S10.PortOrigin.DynamicBinderRecords

open GroupedRequestOrigins (History Request)

structure Describes (q : Request) (f : DynamicBinderPorts.Fork) : Prop where
  marks : q.owner.marks = [f.owner]
  origins : ∀ b, q.uses.get b = [(f.uses.get b).origin]
  copies : ∀ b, (f.uses.get b).copies = f.owner.copies

def Single : History → Prop
  | .source _ => True
  | .copy _ sites _ => sites.length = 1

theorem copy_base (a : Describes q f) (single : Single h) : q.copyBase h = h := by
  cases h with
  | source => rfl
  | copy parent sites obj =>
    change sites.length = 1 at single
    have len : q.segment.length = 2 := by simp [Request.segment,
      show q.uses.first = _ from a.origins false,show q.uses.second = _ from a.origins true]
    have ne : sites ≠ q.segment := fun eq => by rw [eq,len] at single; contradiction
    simp [Request.copyBase,History.intervalBase,ne]

theorem described_copy (a : Describes q f) (b : Describes z h) (single : Single z.owner) (i : Bool) :
    Describes {z with owner := q.through i z.owner} (h.copy (f.uses.get i)) := by
  have cm := GroupedRequestOrigins.through_marks_single q i a.marks ((copy_base a single).symm ▸ b.marks)
  constructor
  · rw [a.origins i] at cm
    simpa [DynamicBinderPorts.Fork.copy,← a.copies i] using cm
  · intro j
    cases j <;> exact b.origins _
  · intro j
    cases j <;> simp [DynamicBinderPorts.Fork.copy,Lineage.inserted,Branches.get,
      show h.uses.first.copies = h.owner.copies from b.copies false,
      show h.uses.second.copies = h.owner.copies from b.copies true]

def unpack (q : Request) : Option DynamicBinderPorts.Fork := do
  let [o] := q.owner.marks | none
  let [l] := q.uses.first | none
  let [r] := q.uses.second | none
  return ⟨o,⟨⟨l,o.copies⟩,⟨r,o.copies⟩⟩⟩

theorem unpack_eq (h : Describes q f) : unpack q = some f := by
  cases f with
  | mk o uses =>
    obtain ⟨l,r⟩ := uses
    have l' := h.copies false
    have r' := h.copies true
    change l.copies = o.copies at l'
    change r.copies = o.copies at r'
    simp [unpack,h.marks,show q.uses.first = _ from h.origins false,show q.uses.second = _ from h.origins true,Branches.get]
    exact ⟨by rw [← l'],by rw [← r']⟩

/-- Read both physical records, including the lambda anchor and both
    ordered branch pairs. The initial graph and the history are absent
    from this reader. -/
def physicalPorts (g : Net GroupedRequestMachine.Node) (p n : Nat) := do
  let some (.core .dupPos (some (.front q (some (h,.binder))))) := g.nodes.lookup p | none
  let some (.core .dupNeg (some (.fork z))) := g.nodes.lookup n | none
  let [target] := h.marks | none
  return (target,← unpack q,← unpack z)

end S8S10.PortOrigin.DynamicBinderRecords
