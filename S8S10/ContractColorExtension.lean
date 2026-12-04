import S8S10.ContractWirePath
import S8S10.WireColor

namespace S8S10.ContractColorExtension

open ContractWire ContractWire.Connectivity

def Mono (color : Endpoint → Bool) (ws : List Wire) : Prop :=
  ∀ u v, (u,v) ∈ ws → color u = color v

def lift (color : Endpoint → Bool) (sockets : Nat → Bool) : Joint → Bool
  | .outer e => color e
  | .socket k => sockets k

def oldColor (i j width : Nat) (color : Endpoint → Bool) (sockets : Nat → Bool)
    (principal : Bool) (e : Endpoint) : Bool :=
  ((oldEnd i j width e).map (lift color sockets)).getD principal

def rhsColor (base : Nat) (color : Endpoint → Bool) (sockets : Nat → Bool) (e : Endpoint) : Bool :=
  lift color sockets (newEnd base e)

private theorem walk_equal (mono : Monochrome paint ws) (path : Walk ws u v) : paint u = paint v := by
  induction path with
  | refl => rfl
  | edge edge => exact mono _ _ edge
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

/-- A boundary assignment extends precisely if it agrees on every connected
    pair of exterior endpoints. Components without an exterior can be cold. -/
theorem extension_iff (ws : List Link) (color : Endpoint → Bool) :
    (∃ sockets, Monochrome (lift color sockets) ws) ↔
      ∀ u v, Walk ws (.outer u) (.outer v) → color u = color v := by
  constructor
  · rintro ⟨paint,good⟩ u v path
    exact walk_equal good path
  · intro agrees
    classical
    let hot (j : Joint) := ∃ e, Walk ws j (.outer e) ∧ color e = true
    have outer (e : Endpoint) : hot (.outer e) ↔ color e = true :=
      ⟨fun ⟨f,path,lit⟩ => (agrees _ _ path).trans lit, fun lit => ⟨e,.refl _,lit⟩⟩
    let sockets (k : Nat) := decide (hot (.socket k))
    have assigned (j : Joint) : lift color sockets j = true ↔ hot j := by
      cases j with
      | outer e => exact (outer e).symm
      | socket k => exact decide_eq_true_iff
    refine ⟨sockets,fun u v edge => ?_⟩
    have path := Walk.edge edge
    have same : hot u ↔ hot v :=
      ⟨fun ⟨e,p,lit⟩ => ⟨e,path.symm.trans p,lit⟩,fun ⟨e,p,lit⟩ => ⟨e,path.trans p,lit⟩⟩
    exact Bool.eq_iff_iff.mpr ((assigned u).trans (same.trans (assigned v).symm))

/-- The executable seam, including closed components and unused endpoints.
    Its visible Boolean observations are exactly the restrictions of the
    monochrome assignments to the unglued links. -/
theorem glue_iff (hs : List Nat) (uniq : hs.Nodup)
    (count : ∀ k, FanNativeWires.deg (.socket k) ws = if k ∈ hs then 2 else 0)
    (linear : ∀ e, FanNativeWires.deg (.outer e) ws ≤ 1) (color : Endpoint → Bool) :
    Mono color ((hs.foldl (fun links k => suppress k links) ws).filterMap leave) ↔
      ∃ sockets, Monochrome (lift color sockets) ws := by
  constructor
  · intro mono
    apply (extension_iff ws color).mpr
    intro u v path
    by_cases eq : u = v
    · exact congrArg color eq
    · rcases (glued_wire_iff hs uniq count linear eq).mpr path with h | h
      · exact mono _ _ h
      · exact (mono _ _ h).symm
  · rintro ⟨sockets,ok⟩
    exact color_glue ok hs

private theorem paired_none (input : g.WellFormed sig boundary) (active : ActiveAt sig g i j a b)
    (edge : g.HasWire u v) :
    oldEnd i j width u = none → oldEnd i j width v = none := by
  have dropped (e : Endpoint) : oldEnd i j width e = none ↔ e = .port i 0 ∨ e = .port j 0 := by
    cases e with
    | pin => simp [oldEnd]
    | port n k =>
      by_cases hi : n = i <;> by_cases hj : n = j <;> cases k <;> simp_all [oldEnd]
  have uniq : (FanNativeWires.ends g.wires).Nodup := by
    simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true,decide_eq_true_eq] at input
    exact input.1.1.2
  rw [dropped,dropped]
  rintro (rfl|rfl)
  · exact Or.inr (unique_mate uniq edge active.2.2.2.2.2)
  · exact Or.inl (unique_mate uniq edge active.2.2.2.2.2.symm)

/-- Pull a given final coloring back through one physical replacement. The
    free variables are the colors at individual sockets. The old principal
    pair is isolated from the seam and may be given either common color. -/
theorem contract_iff {g rhs : Net α} (input : g.WellFormed sig boundary)
    (active : ActiveAt sig g i j a b) (typed : ValidRHS sig a b rhs)
    (color : Endpoint → Bool) (principal : Bool) :
    Mono color (contract sig g i j a b rhs).wires ↔ ∃ sockets,
      Mono (oldColor i j (sig.aux a).length color sockets principal) g.wires ∧
      Mono (rhsColor g.nextId color sockets) rhs.wires := by
  let ws := ContractWirePath.staged sig g i j a rhs
  let width := (sig.aux a).length
  constructor
  · intro final
    have agrees (u v) (path : Walk ws (.outer u) (.outer v)) : color u = color v := by
      by_cases eq : u = v
      · exact congrArg color eq
      · rcases (ContractWirePath.hasWire_iff input active typed u v).mpr ⟨eq,path⟩ with edge | edge
        · exact final _ _ edge
        · exact (final _ _ edge).symm
    obtain ⟨sockets,ok⟩ := (extension_iff ws color).mpr agrees
    refine ⟨sockets,?_,?_⟩
    · intro u v edge
      change oldColor i j width color sockets principal u = oldColor i j width color sockets principal v
      cases left : oldEnd i j width u with
      | none =>
        have right := paired_none input active (Or.inl edge) left
        simp [oldColor,left,right]
      | some x =>
        cases right : oldEnd i j width v with
        | none => have bad := paired_none input active (Or.inr edge) right; simp [left] at bad
        | some y =>
          have keep : (x,y) ∈ ws :=
            List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,edge,by simp [both,left,right,width] at *⟩)
          simpa [oldColor,left,right] using ok x y keep
    · intro u v mem
      exact ok _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
  · rintro ⟨sockets,old,patch⟩
    apply color_contract (lift color sockets) _ (fun u v m => patch u v m)
    intro u v mem x y left right
    simpa [oldColor,left,right] using old u v mem

end S8S10.ContractColorExtension
