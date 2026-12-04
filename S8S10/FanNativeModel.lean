import S8S10.FanNativeLayout

namespace S8S10.FanNativeWires

def routedEdge (f : Endpoint → Option Endpoint) (w : Wire) : Option Wire := do
  return (← f w.1, ← f w.2)

def gridWires (base : Nat) : List Wire :=
  [(.port (base+0) 1, .port (base+2) 1),
   (.port (base+0) 2, .port (base+3) 1),
   (.port (base+1) 1, .port (base+2) 2),
   (.port (base+1) 2, .port (base+3) 2)]

def model (g : Net Tag) (p n : Nat) (a : Tag) : List Wire :=
  g.wires.filterMap (routedEdge (route a p n g.nextId)) ++ gridWires g.nextId


private theorem exists_two (P : Nat → Prop) : (∃ k, k < 2 ∧ P k) ↔ P 0 ∨ P 1 := by
  constructor
  · rintro ⟨k,small,ok⟩
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp [ok]
  · rintro (h | h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩

private theorem grid_wire_iff (b : Nat) (u v : Endpoint) :
    ((u,v) ∈ gridWires b ∨ (v,u) ∈ gridWires b) ↔ Grid b u v := by
  have grid : Grid b u v ↔ ∃ i, i < 2 ∧ ∃ j, j < 2 ∧
      ((u = .port (b+i) (j+1) ∧ v = .port (b+(2+j)) (i+1)) ∨
       (v = .port (b+i) (j+1) ∧ u = .port (b+(2+j)) (i+1))) := by
    unfold Grid; grind
  rw [grid]
  simp only [exists_two,gridWires,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

private theorem routed_eq {f : Endpoint → Option Endpoint} {e d u v : Endpoint} :
    routedEdge f (e,d) = some (u,v) ↔ f e = some u ∧ f d = some v := by
  cases he : f e <;> cases hd : f d <;> simp [routedEdge,he,hd]

/-- Decompose the explicit wire list into a substituted old edge or a
    copy-to-front grid edge, with either orientation on the original list. -/
theorem model_wire_iff (g : Net Tag) (p n : Nat) (a : Tag) (u v : Endpoint) :
    ((u,v) ∈ model g p n a ∨ (v,u) ∈ model g p n a) ↔
      (∃ e d, g.HasWire e d ∧ route a p n g.nextId e = some u ∧
        route a p n g.nextId d = some v) ∨ Grid g.nextId u v := by
  simp only [model,List.mem_append,List.mem_filterMap,Prod.exists,routed_eq]
  rw [← grid_wire_iff]
  unfold Net.HasWire
  constructor
  · rintro ((⟨e,d,ed,eu,dv⟩ | ug) | (⟨d,e,de,dv,eu⟩ | vg))
    · exact .inl ⟨e,d,.inl ed,eu,dv⟩
    · exact .inr (.inl ug)
    · exact .inl ⟨e,d,.inr de,eu,dv⟩
    · exact .inr (.inr vg)
  · rintro (⟨e,d,ed|de,eu,dv⟩ | ug | vg)
    · exact .inl (.inl ⟨e,d,ed,eu,dv⟩)
    · exact .inr (.inl ⟨d,e,de,dv,eu⟩)
    · exact .inl (.inr ug)
    · exact .inr (.inr vg)

end S8S10.FanNativeWires
