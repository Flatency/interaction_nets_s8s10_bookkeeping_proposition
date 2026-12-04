import S8S10.LocalRequestMachine
import S8S10.LineageSquare

namespace S8S10.PortOrigin.LocalRequestSimulation

open LocalRequestMachine (Record Node decorate localNewborn machine)

def shadow (I : Lineage.Input) (r : RefState) : Net Node :=
  decorate r.net fun id _ => (Lineage.history I r.past).lookup id

theorem shadow_initial (I : Lineage.Input) :
    shadow I ⟨I.net, []⟩ = LocalRequestMachine.init I := rfl

private theorem decorate_next (g : Net Tag) (record : Nat → Tag → Record) :
    (decorate g record).nextId = g.nextId := by
  rcases g with ⟨nodes,wires⟩
  induction nodes with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨i,a⟩
    change max (i+1) ((decorate ⟨rest,wires⟩ record).nextId) =
      max (i+1) ((⟨rest,wires⟩ : Net Tag).nextId)
    rw [ih]

/-- The allocator depends only on node IDs. The contraction can change a record
    only at an allocated slot; all the internal and external wires agree exactly. -/
theorem contract_decorate (g rhs : Net Tag) (i j : Nat) (a b : Tag)
    (old born next : Nat → Tag → Record)
    (keep : ∀ k tag, (k,tag) ∈ g.nodes → k ≠ i → k ≠ j → old k tag = next k tag)
    (fresh : ∀ k tag, (k,tag) ∈ rhs.nodes → born k tag = next (g.nextId+k) tag) :
    contract (cellSignature Record Empty) (decorate g old) i j (.core a (old i a))
      (.core b (old j b)) (decorate rhs born) =
    decorate (contract nativeSignature g i j a b rhs) next := by
  unfold contract
  rw [decorate_next]
  unfold decorate
  rw [Net.mk.injEq]
  refine ⟨?_,rfl⟩
  simp only [List.map_append, List.filter_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    rintro ⟨k,t⟩ hk
    obtain ⟨member,away⟩ := List.mem_filter.mp hk
    change (k != i && k != j) = true at away
    simp only [Bool.and_eq_true, bne_iff_ne] at away
    change (_, Cell.core t (old k t)) = (_, Cell.core t (next k t))
    rw [keep _ _ member away.1 away.2]
  · apply List.map_congr_left
    rintro ⟨k,t⟩ hk
    change (_, Cell.core t (born k t)) = (_, Cell.core t (next (g.nextId+k) t))
    rw [fresh _ _ hk]

private theorem active_decorate (h : ActiveAt nativeSignature g i j a b) (old : Nat → Tag → Record) :
    ActiveAt (cellSignature Record Empty) (decorate g old) i j
      (.core a (old i a)) (.core b (old j b)) :=
  ⟨h.1, List.mem_map.mpr ⟨(i,a), h.2.1, rfl⟩, List.mem_map.mpr ⟨(j,b), h.2.2.1, rfl⟩,
    h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem simulate (support : Lineage.Supported I r) (step : RefFire o r f u)
    (agrees : ∀ c, f.action.pairing = some c →
      LocalRequestChoice.choose ((Lineage.history I r.past).lookup f.positiveId)
        ((Lineage.history I r.past).lookup f.negativeId) = some c) :
    Fire machine (graphOf (shadow I r)) ⟨some f.action,0⟩ (graphOf (shadow I u)) := by
  cases step with
  | @fire i j a b rhs enabled selected =>
    let old := fun (id : Nat) (_ : Tag) => (Lineage.history I r.past).lookup id
    let f := frameOf o r i j a b
    let u : RefState := ⟨contract nativeSignature r.net i j a b rhs, f :: r.past⟩
    let born := fun (slot : Nat) (_ : Tag) => localNewborn a b (old i a) (old j b) rhs slot
    let next := fun (id : Nat) (_ : Tag) => (Lineage.history I u.past).lookup id
    let patch : S8S10.Patch Record Empty := ⟨decorate rhs born, some f.action⟩
    have real : RefFire o r f u := .fire enabled selected
    have matching : LocalRequestMachine.decision a b (old i a) (old j b) =
        some (f.action.pairing.getD false) := by
      by_cases fan : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := fan
        exact agrees _ rfl
      · simp [LocalRequestMachine.decision, f, frameOf, actionOf, fan]
    have native : nativeRhs (f.action.pairing.getD false) a b = some rhs :=
      (Lineage.actual_patch ..).trans selected
    have commit : actionOf a b (f.action.pairing.getD false) = f.action := by
      simp only [f, frameOf, actionOf]
      split <;> rfl
    have rule : machine.rule (.core a (old i a)) (.core b (old j b)) = some patch := by
      simp [machine, LocalRequestMachine.rule, matching, native, commit, patch, born]
    have same : contract (cellSignature Record Empty) (decorate r.net old) i j
        (.core a (old i a)) (.core b (old j b)) patch.rhs = shadow I u := by
      apply contract_decorate (next := next)
      · intro k t mem hp hn
        exact (Lineage.history_after_other (I := I) real mem hp hn).symm
      · intro k t mem
        exact (LocalRequestMachine.localNewborn_eq (Lineage.history I r.past) f rhs k).trans
          (Lineage.Square.birth_lookup real support native mem).symm
    have physical := Fire.fire (active_decorate enabled old) rule
    rw [same, noManagers] at physical
    exact physical

end S8S10.PortOrigin.LocalRequestSimulation
