import S8S10.Readback
import S8S10.FanNativeLayout

namespace S8S10.ReadbackSockets

open FanNativeWires (Regular ends)

private def entries [DecidableEq α] (k : α) (xs : List (α × β)) : List β :=
  xs.filterMap fun (a,b) => if a = k then some b else none

private theorem entries_none [DecidableEq α] {xs : List (α × β)} (absent : k ∉ xs.map Prod.fst) :
    entries k xs = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨a,b⟩ inside
  have ne : a ≠ k := fun eq => absent (eq ▸ List.mem_map_of_mem (f := Prod.fst) inside)
  simp [ne]

private theorem entries_single [DecidableEq α] {xs : List (α × β)}
    (unique : (xs.map Prod.fst).Nodup) (inside : (k,v) ∈ xs) : entries k xs = [v] := by
  induction xs with
  | nil => contradiction
  | cons head xs ih =>
    obtain ⟨a,b⟩ := head
    obtain ⟨skip,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp inside with eq | mem
    · cases eq
      simpa [entries] using congrArg (v :: ·) (entries_none skip)
    · have ne : a ≠ k := fun eq => skip (eq ▸ List.mem_map_of_mem (a := (k,v)) (f := Prod.fst) mem)
      simpa [entries,ne] using ih tail mem

/-- With unique node IDs the readback's ambiguity check yields the stored tag. -/
theorem label_of_mem (reg : Regular g) (node : (n,t) ∈ g.nodes) : Readback.label g n = some t :=
  Readback.label_of_single g n t (entries_single reg.nodes node)

private def directed (ws : List Wire) := ws.flatMap fun (u,v) => [(u,v),(v,u)]

private theorem endpoints (ws : List Wire) : (directed ws).map Prod.fst = ends ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [directed,ends] at ih ⊢; exact ih

private theorem incidence (k : Endpoint) {ws : List Wire} (unique : (ends ws).Nodup) :
    (ws.filterMap fun (a,b) => if a = k then some b else if b = k then some a else none) =
      entries k (directed ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    change (a::b::ends ws).Nodup at unique
    obtain ⟨notA,tail⟩ := List.nodup_cons.mp unique
    have ne : a ≠ b := fun eq => notA (eq ▸ List.mem_cons_self)
    have prev := ih (List.nodup_cons.mp tail).2
    by_cases ak : a = k <;> by_cases bk : b = k <;>
      simp_all [entries,directed]

/-- A real wire in a regular graph uniquely determines the readback mate,
    including when the input table stores its reverse. -/
theorem mate_of_wire (reg : Regular g) (wire : g.HasWire sink other) : Readback.mate g sink = some other := by
  apply Readback.mate_of_single
  rw [incidence sink reg.unique]
  apply entries_single (by rw [endpoints]; exact reg.unique)
  rcases wire with forward | back
  · exact List.mem_flatMap.mpr ⟨_,forward,by simp⟩
  · exact List.mem_flatMap.mpr ⟨_,back,by simp⟩

/-- Existential fuel bounds the depth of this observation in the given binder environment. -/
def ReadsAt (g : Net Tag) (env : List Nat) (sink : Endpoint) (t : Term) :=
  ∃ fuel, Readback.readAt g fuel env sink = some t

theorem lam (reg : Regular g) (wire : g.HasWire sink (.port n 0)) (node : (n,.lam) ∈ g.nodes)
    (body : ReadsAt g (n::env) (.port n 2) b) : ReadsAt g env sink (.lam b) := by
  obtain ⟨k,h⟩ := body
  exact ⟨k+1,by rw [Readback.readAt_lam_port (mate_of_wire reg wire) (label_of_mem reg node),h]; rfl⟩

private theorem common_fuel (fn : ReadsAt g env fnPort f) (arg : ReadsAt g env argPort a) :
    ∃ k, Readback.readAt g k env fnPort = some f ∧ Readback.readAt g k env argPort = some a := by
  obtain ⟨i,p⟩ := fn
  obtain ⟨j,q⟩ := arg
  exact ⟨max i j,Readback.readAt_mono p (Nat.le_max_left ..),Readback.readAt_mono q (Nat.le_max_right ..)⟩

theorem app (reg : Regular g) (wire : g.HasWire sink (.port n 2)) (node : (n,.app) ∈ g.nodes)
    (fn : ReadsAt g env (.port n 0) f) (arg : ReadsAt g env (.port n 1) a) : ReadsAt g env sink (.app f a) := by
  obtain ⟨k,h₁,h₂⟩ := common_fuel fn arg
  exact ⟨k+1,by rw [Readback.readAt_app_port (mate_of_wire reg wire) (label_of_mem reg node),h₁,h₂]; rfl⟩

theorem lapp (reg : Regular g) (wire : g.HasWire sink (.port n 0)) (node : (n,.lapp) ∈ g.nodes)
    (fn : ReadsAt g env (.port n 2) f) (arg : ReadsAt g env (.port n 1) a) : ReadsAt g env sink (.app f a) := by
  obtain ⟨k,h₁,h₂⟩ := common_fuel fn arg
  exact ⟨k+1,by rw [Readback.readAt_lapp_port (mate_of_wire reg wire) (label_of_mem reg node),h₁,h₂]; rfl⟩

theorem fan (reg : Regular g) (wire : g.HasWire sink (.port n j)) (node : (n,.dupNeg) ∈ g.nodes)
    (slot : j = 1 ∨ j = 2) (principal : ReadsAt g env (.port n 0) t) : ReadsAt g env sink t := by
  obtain ⟨k,h⟩ := principal
  exact ⟨k+1,(Readback.readAt_fan_port (mate_of_wire reg wire) (label_of_mem reg node) slot).trans h⟩

theorem var {env : List Nat} {k : Fin env.length} (reg : Regular g) (wire : g.HasWire sink (.port n 1)) (node : (n,.lam) ∈ g.nodes)
    (index : env.finIdxOf? n = some k) : ReadsAt g env sink (.var k.val) := by
  exact ⟨1,by rw [Readback.readAt_binder_port (mate_of_wire reg wire) (label_of_mem reg node),index]; rfl⟩

end S8S10.ReadbackSockets
