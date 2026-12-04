import S8S10.DemandPhaseColor
import S8S10.WireColor
import S8S10.ReachableNodeIds
import S8S10.ReachableSlots

namespace S8S10.DemandPhase

open ContractWire
open FanNativeWires (ends end_of_wire)

private theorem same_tag {ns : List (Nat × Tag)} (ids : (ns.map Prod.fst).Nodup)
    (left : (i,t) ∈ ns) (right : (i,u) ∈ ns) : t = u := by
  induction ns with
  | nil => contradiction
  | cons row ns ih =>
    obtain ⟨n,v⟩ := row
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp ids
    have absent (z : Tag) (h : (n,z) ∈ ns) : False :=
      fresh (List.mem_map_of_mem (f := Prod.fst) (a := (n,z)) h)
    simp only [List.mem_cons,Prod.mk.injEq] at left right
    grind

private def updateBirth (base : Nat) (old fresh : Nat → Bool) (n : Nat) : Bool :=
  if n < base then old n else fresh (n-base)

private def updateColor (base : Nat) (old fresh : Endpoint → Bool) : Endpoint → Bool
  | .pin k => old (.pin k)
  | .port n k => if n < base then old (.port n k) else fresh (.port (n-base) k)

private theorem above (n k : Nat) : ¬ n+k < n := by omega

/-- Extend the old demand coloring over the concrete native contractum. Fresh
    offsets are interpreted relative to this step's own allocation base. -/
theorem extendPatch (live : ActiveAt nativeSignature g i j a b)
    (c : Coloring g) (p : PatchColor a b (c.nodePhase i) (c.nodePhase j) rhs)
    (ids : (g.nodes.map Prod.fst).Nodup)
    (slots : ReachableSlots.Declared g) :
    ∃ d : Coloring (contract nativeSignature g i j a b rhs),
      (∀ n t, (n,t) ∈ g.nodes → d.nodePhase n = c.nodePhase n) ∧
      (∀ k, d.nodePhase (g.nextId+k) = p.birth k) := by
  obtain ⟨distinct,ha,hb,_,_,wire⟩ := live
  let birth := updateBirth g.nextId c.nodePhase p.birth
  let color := updateColor g.nextId c.color p.color
  let paint : Joint → Bool
    | .outer e => color e
    | .socket k => p.color (.pin k)
  have fromOld (e : Endpoint) (present : e ∈ ends g.wires) (x : Joint)
      (whereFrom : oldEnd i j a.aux.length e = some x) : paint x = c.color e := by
    cases e with
    | pin k => cases whereFrom; rfl
    | port n k =>
      obtain ⟨t,node,bound⟩ := slots present
      have below := g.lt_nextId_of_mem node
      by_cases left : n = i
      · subst n
        obtain rfl := same_tag ids ha node
        cases k with
        | zero => simp [oldEnd] at whereFrom
        | succ k =>
          have inside : k < a.aux.length := by omega
          simp [oldEnd] at whereFrom
          subst x
          change p.color (.pin k) = _
          rw [p.pin, c.ports _ _ ha]
          simp [pinPhase,inside]
      · by_cases right : n = j
        · subst n
          cases k with
          | zero => simp [oldEnd,left] at whereFrom
          | succ k =>
            simp [oldEnd,left] at whereFrom
            subst x
            change p.color (.pin (a.aux.length + k)) = _
            rw [p.pin, c.ports _ _ hb]
            simp [pinPhase,above]
        · simp [oldEnd,left,right] at whereFrom
          subst x
          simp [paint,color,updateColor,below]
  have fromPatch (e : Endpoint) : paint (newEnd g.nextId e) = p.color e := by
    cases e <;> simp [paint,newEnd,color,updateColor,above]
  refine ⟨⟨birth,color,c.pin,?_,?_,?_⟩,
    fun n t h => by simp [birth,updateBirth,g.lt_nextId_of_mem h],
    fun k => by simp [birth,updateBirth,above]⟩
  · intro n tag node k
    rcases List.mem_append.mp node with old | fresh
    · have member := (List.mem_filter.mp old).1
      simp [color,birth,updateColor,updateBirth,g.lt_nextId_of_mem member,c.ports _ _ member]
    · obtain ⟨⟨offset,t⟩,member,eq⟩ := List.mem_map.mp fresh
      cases eq
      simp [color,birth,updateColor,updateBirth,above,p.port member]
  · intro n tag node
    rcases List.mem_append.mp node with old | fresh
    · have member := (List.mem_filter.mp old).1
      simpa [birth,updateBirth,g.lt_nextId_of_mem member] using c.allowed _ _ member
    · obtain ⟨⟨offset,t⟩,member,eq⟩ := List.mem_map.mp fresh
      cases eq
      simpa [birth,updateBirth,above] using p.allowed member
  · apply color_contract paint
    · intro u v edge x y hx hy
      rw [fromOld u (end_of_wire (Or.inl edge)) x hx,fromOld v (end_of_wire (Or.inr edge)) y hy]
      exact c.wires _ _ edge
    · intro u v edge
      rw [fromPatch,fromPatch]
      exact p.wire edge

theorem aligned (live : ActiveAt nativeSignature g i j a b) (c : Coloring g) :
    portPhase a (c.nodePhase i) 0 = portPhase b (c.nodePhase j) 0 := by
  rw [← c.ports _ _ live.2.1, ← c.ports _ _ live.2.2.1]
  rcases live.2.2.2.2.2 with w | w
  · exact c.wires _ _ w
  · exact (c.wires _ _ w).symm

theorem colored_contract (live : ActiveAt nativeSignature g i j a b)
    (choice : nativeRhs bit a b = some rhs) (input : Colored g)
    (ids : (g.nodes.map Prod.fst).Nodup)
    (slots : ReachableSlots.Declared g) :
    Colored (contract nativeSignature g i j a b rhs) := by
  obtain ⟨c⟩ := input
  obtain ⟨p⟩ := patchColor (c.allowed _ _ live.2.1) (c.allowed _ _ live.2.2.1) (aligned live c) choice
  exact ⟨(extendPatch live c p ids slots).choose⟩

theorem colored_fire (step : RefFire o r f u) (input : Colored r.net)
    (ids : (r.net.nodes.map Prod.fst).Nodup) (slots : ReachableSlots.Declared r.net) :
    Colored u.net := by
  cases step with
  | fire active rule => exact colored_contract active rule input ids slots

/-- Each finite prefix admits a demand coloring under either fan choice,
    including prefixes ending in disconnected garbage or a divergent run. -/
theorem colored_steps (run : Schedule.Steps (RefStep o) k s t) (initial : Colored s.net)
    (ids : (s.net.nodes.map Prod.fst).Nodup) (slots : ReachableSlots.Declared s.net) :
    Colored t.net := by
  induction run with
  | nil => exact initial
  | cons edge _ ih =>
    obtain ⟨f,step⟩ := edge
    exact ih (colored_fire step initial ids slots)
      (ReachableNodeIds.ref_prefix (.cons ⟨f,step⟩ .nil) ids) (ReachableSlots.fire step slots)

end S8S10.DemandPhase
