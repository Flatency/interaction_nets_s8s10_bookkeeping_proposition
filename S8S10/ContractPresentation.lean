import S8S10.FanNativeWires
import S8S10.Isomorphism

namespace S8S10.ContractPresentation

open ContractWire
open FanNativeWires (EdgeClass pack Cong fold_cong)

/-- Equality of unoriented links remembers both endpoints, including loops. -/
theorem pack_cases {u v : Link} (h : pack u = pack v) : u = v ∨ u = v.swap := by
  let test : EdgeClass → Prop := Quot.lift (fun w : Link => u = w ∨ u = w.swap) (by
    intro l r eq
    change l = r.swap at eq
    subst l
    simp [or_comm])
  have atU : test (pack u) := Or.inl rfl
  rw [h] at atU
  exact atU

private theorem flip_at (ns : List (Nat × α)) (before after : List Wire) (u v : Endpoint) :
    graphOf ⟨ns,before ++ (u,v)::after⟩ = graphOf ⟨ns,before ++ (v,u)::after⟩ := by
  calc
    graphOf ⟨ns,before ++ (u,v)::after⟩ = graphOf ⟨ns,(u,v)::(before ++ after)⟩ := Quot.sound (.order .rfl List.perm_middle)
    _ = graphOf ⟨ns,(v,u)::(before ++ after)⟩ := Quot.sound (.flip _ _ _ _ rfl)
    _ = graphOf ⟨ns,before ++ (v,u)::after⟩ := Quot.sound (.order .rfl List.perm_middle.symm)

private theorem change_one (ns : List (Nat × α)) (before : List Wire) (tail : List Link)
    (eq : pack u = pack v) :
    graphOf ⟨ns,before ++ (u::tail).filterMap leave⟩ =
      graphOf ⟨ns,before ++ (v::tail).filterMap leave⟩ := by
  rcases pack_cases eq with rfl | rfl
  · rfl
  · obtain ⟨x,y⟩ := v
    cases x <;> cases y <;> first | rfl | exact flip_at ns before _ _ _

/-- Suppression produces a multiset of unoriented links. Removing sockets
    takes congruent multisets to equal presentation classes of concrete wires. -/
theorem leave_graph (ns : List (Nat × α)) (before : List Wire) {xs ys : List Link}
    (h : Cong xs ys) :
    graphOf ⟨ns,before ++ xs.filterMap leave⟩ = graphOf ⟨ns,before ++ ys.filterMap leave⟩ := by
  induction xs generalizing ys before with
  | nil =>
    have nil : ys.map pack = [] := h.symm.eq_nil
    obtain rfl := List.map_eq_nil_iff.mp nil
    rfl
  | cons u xs ih =>
    have hit := h.mem_iff.mp (List.mem_cons_self (a := pack u) (l := xs.map pack))
    obtain ⟨v,mem,eq⟩ := List.mem_map.mp hit
    obtain ⟨front,back,rfl⟩ := List.append_of_mem mem
    have move : (front ++ v::back).Perm (v::(front ++ back)) := List.perm_middle
    have aligned := h.trans (move.map pack)
    have tail : Cong xs (front ++ back) := by
      simp only [List.map_cons,eq] at aligned
      exact aligned.cons_inv
    calc
      _ = graphOf ⟨ns,before ++ (v::xs).filterMap leave⟩ := change_one ns before xs eq.symm
      _ = graphOf ⟨ns,before ++ (v::(front ++ back)).filterMap leave⟩ := by
        cases ev : leave v with
        | none => simpa only [List.filterMap_cons,ev] using ih before tail
        | some w =>
          simpa only [List.filterMap_cons,ev,List.append_assoc,List.singleton_append] using
              ih (before ++ [w]) tail
      _ = graphOf ⟨ns,before ++ (front ++ v::back).filterMap leave⟩ := Quot.sound (.order .rfl ((move.filterMap leave).symm.append_left before))

private def next (ns : List (Nat × α)) := (Net.mk ns []).nextId

private theorem next_perm {ns ms : List (Nat × α)} (h : ns.Perm ms) : next ns = next ms := by
  have cons (p : Nat × α) (l : List (Nat × α)) : next (p::l) = max (p.1+1) (next l) := by cases p; rfl
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [cons,ih]
  | swap _ _ _ => simp only [cons,Nat.max_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private def frame (s : Signature α) (g : Net α) (i j : Nat) (a : α) :=
  g.wires.filterMap (both (oldEnd i j (s.aux a).length))

private theorem contract_congr (s : Signature α) (rhs : Net α) (i j : Nat) (a b : α) {g h : Net α}
    (nodes : g.nodes.Perm h.nodes) (frames : Cong (frame s g i j a) (frame s h i j a)) :
    graphOf (contract s g i j a b rhs) = graphOf (contract s h i j a b rhs) := by
  have base : g.nextId = h.nextId := next_perm nodes
  let admit := fun n : Nat × α => n.1 != i && n.1 != j
  have residents : (g.nodes.filter admit).Perm (h.nodes.filter admit) := nodes.filter admit
  let born := rhs.nodes.map fun (n,x) => (h.nextId+n,x)
  let patch := rhs.wires.map fun (u,v) => (newEnd h.nextId u,newEnd h.nextId v)
  let ks := List.range ((s.aux a).length + (s.aux b).length)
  let joined (src : Net α) := ks.foldl (fun ws k => suppress k ws) (frame s src i j a ++ patch)
  have wires : Cong (joined g) (joined h) := by
    apply fold_cong
    simpa only [Cong,List.map_append] using frames.append_right (patch.map pack)
  unfold contract
  rw [base]
  change graphOf ⟨g.nodes.filter admit ++ born,(joined g).filterMap leave⟩ =
    graphOf ⟨h.nodes.filter admit ++ born,(joined h).filterMap leave⟩
  exact (Quot.sound (Presentation.order (residents.append_right born) (.rfl (l := (joined g).filterMap leave)))).trans
    (leave_graph (h.nodes.filter admit ++ born) [] wires)

/-- Reordering either input table preserves the successor graph. -/
theorem contract_order (s : Signature α) (rhs : Net α) (i j : Nat) (a b : α) {g h : Net α}
    (nodes : g.nodes.Perm h.nodes) (wires : g.wires.Perm h.wires) :
    graphOf (contract s g i j a b rhs) = graphOf (contract s h i j a b rhs) :=
  contract_congr s rhs i j a b nodes ((wires.filterMap _).map pack)

/-- Reversing the orientation of one physical wire preserves the successor graph. -/
theorem contract_flip (s : Signature α) (rhs : Net α) (i j : Nat) (a b : α) (g : Net α)
    (x y : Endpoint) (rest : List Wire) (w : g.wires = (x,y)::rest) :
    graphOf (contract s g i j a b rhs) =
      graphOf (contract s ⟨g.nodes,(y,x)::rest⟩ i j a b rhs) := by
  apply contract_congr s rhs i j a b (g := g) (h := ⟨g.nodes,(y,x)::rest⟩) .rfl
  simp only [frame,w,Cong,List.filterMap_cons,both]
  cases oldEnd i j (s.aux a).length x <;> cases oldEnd i j (s.aux a).length y <;>
    simp [FanNativeWires.flip]

end S8S10.ContractPresentation
