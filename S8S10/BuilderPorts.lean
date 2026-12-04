import S8S10.Translation

namespace S8S10.Compiler

abbrev Socket := Endpoint × Polarity

def sockets (id : Nat) (a : Tag) : List Socket :=
  a.ports.zipIdx.map fun (p,k) => (.port id k,p)

private def built (s : Builder) : Net Tag := ⟨s.nodes.reverse,s.wires.reverse⟩
private def declared (s : Builder) := (built s).portList nativeSignature [.neg]
private def used (s : Builder) := (built s).wires.flatMap fun (u,v) => [u,v]
private def Below (limit : Nat) : Endpoint → Prop
  | .pin _ => True
  | .port n _ => n < limit

/-- Every declared endpoint is either used by exactly one wire or still
    available in the signed list of holes. Its order is immaterial. -/
structure Partial (s : Builder) (holes : List Socket) : Prop where
  freshId : ∀ n ∈ s.nodes.map Prod.fst, n < s.next
  freshPort : ∀ e ∈ (declared s).map Prod.fst, Below s.next e
  ids : (s.nodes.map Prod.fst).Nodup
  ports : ((declared s).map Prod.fst).Nodup
  partition : (used s ++ holes.map Prod.fst).Perm ((declared s).map Prod.fst)
  signedHoles : ∀ x ∈ holes, x ∈ declared s
  signedWires : ∀ w ∈ s.wires, ∃ p, (w.1,p) ∈ declared s ∧ (w.2,p.flip) ∈ declared s

theorem Partial.perm (h : Partial s xs) (eq : List.Perm xs ys) : Partial s ys :=
  { h with
    partition := ((eq.symm.map Prod.fst).append_left _).trans h.partition
    signedHoles := fun x hx => h.signedHoles x (eq.mem_iff.mpr hx) }

private theorem declared_cell (s : Builder) (a : Tag) :
    declared (s.cell a) = declared s ++ sockets s.next a := by
  simp [declared,built,Net.portList,Builder.cell,sockets,Tag.ports,nativeSignature]

private theorem socket_owner (h : e ∈ (sockets n a).map Prod.fst) : ∃ k, e = .port n k := by
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨p,k⟩,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨k,rfl⟩

private theorem sockets_unique (n : Nat) (a : Tag) : ((sockets n a).map Prod.fst).Nodup := by
  cases a <;> simp [sockets,Tag.ports,Tag.principal,Tag.aux,List.zipIdx]

theorem Partial.cell (h : Partial s xs) (a : Tag) : Partial (s.cell a) (sockets s.next a ++ xs) := by
  have bound {e} (mem : e ∈ (declared s).map Prod.fst) : Below (s.next+1) e := by
    have b := h.freshPort e mem
    cases e <;> simp_all [Below]
    omega
  constructor
  · intro n mem
    simp only [Builder.cell,List.map_cons,List.mem_cons] at mem
    rcases mem with rfl | old
    · exact Nat.lt_succ_self _
    · exact Nat.lt.step (h.freshId n old)
  · intro e mem
    rw [declared_cell,List.map_append] at mem
    rcases List.mem_append.mp mem with old | new
    · exact bound old
    · obtain ⟨k,rfl⟩ := socket_owner new
      exact Nat.lt_succ_self _
  · change (s.next :: s.nodes.map Prod.fst).Nodup
    exact List.nodup_cons.mpr ⟨fun mem => Nat.lt_irrefl _ (h.freshId _ mem),h.ids⟩
  · rw [declared_cell,List.map_append,List.nodup_append]
    refine ⟨h.ports,sockets_unique ..,?_⟩
    intro e he f hf eq
    obtain ⟨k,rfl⟩ := socket_owner hf
    subst e
    exact Nat.lt_irrefl _ (h.freshPort _ he)
  · rw [declared_cell,List.map_append,List.map_append]
    change (used s ++ (_ ++ _)).Perm (_ ++ _)
    apply List.Perm.trans (List.Perm.append_left (used s) List.perm_append_comm)
    simpa only [List.append_assoc] using h.partition.append_right ((sockets s.next a).map Prod.fst)
  · intro x mem
    rw [declared_cell]
    exact (List.mem_append.mp mem).elim (List.mem_append_right _) (fun old => List.mem_append_left _ (h.signedHoles x old))
  · intro w mem
    obtain ⟨p,left,right⟩ := h.signedWires w mem
    rw [declared_cell]
    exact ⟨p,List.mem_append_left _ left,List.mem_append_left _ right⟩

theorem Partial.link (h : Partial s ((u,p)::(v,p.flip)::xs)) : Partial (s.link u v) xs := by
  refine ⟨h.freshId,h.freshPort,h.ids,h.ports,?_,?_,?_⟩
  · have eq : used (s.link u v) = used s ++ [u,v] := by simp [used,built,Builder.link]
    rw [eq,List.append_assoc]
    exact h.partition
  · exact fun x mem => h.signedHoles x (by simp [mem])
  · intro w mem
    change w ∈ (u,v) :: s.wires at mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨p,h.signedHoles _ (by simp),h.signedHoles _ (by simp)⟩
    · exact h.signedWires w old

theorem root_seed : Partial ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ [(.port 0 0,.neg)] := by
  constructor
  · simp
  · change ∀ e ∈ [Endpoint.pin 0,.port 0 0,.port 0 1], Below 1 e
    simp [Below]
  · decide
  · decide
  · exact .cons _ (.swap _ _ [])
  · simp [declared,built,Net.portList,nativeSignature,Tag.principal,Tag.aux,List.zipIdx]
  · intro w hw
    obtain rfl : w = (.pin 0,.port 0 1) := List.mem_singleton.mp hw
    exact ⟨.neg,by decide,by decide⟩

private theorem lookup_signed (unique : (ports.map Prod.fst).Nodup) (mem : (u,p) ∈ ports) :
    (ports : List Socket).lookup u = some p := by
  induction ports with
  | nil => cases mem
  | cons a rest ih =>
    obtain ⟨id,q⟩ := a
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with eq | old
    · cases eq; simp
    · have inTail : u ∈ rest.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) old
      have different : id ≠ u := fun eq => fresh (eq ▸ inTail)
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr different.symm] using ih tail old

/-- Closing every socket is sufficient for the actual Boolean well-formedness
    checker on the finalized network, including the external root pin. -/
theorem Partial.finish (h : Partial s []) : (Net.mk s.nodes.reverse s.wires.reverse).WellFormed
    nativeSignature [.neg] := by
  have partition : (used s).Perm ((declared s).map Prod.fst) := by simpa using h.partition
  change (built s).wellFormedB nativeSignature [.neg] = true
  simp only [Net.wellFormedB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨?_,partition.nodup_iff.mpr h.ports⟩,?_⟩,?_⟩
  · exact ((List.reverse_perm s.nodes).map Prod.fst).nodup_iff.mpr h.ids
  · intro x hx
    exact List.contains_iff_mem.mpr (partition.mem_iff.mpr (List.mem_map_of_mem hx))
  · apply List.all_eq_true.mpr
    rintro ⟨u,v⟩ mem
    obtain ⟨p,pos,neg⟩ := h.signedWires _ (List.mem_reverse.mp mem)
    change (match (declared s).lookup u, (declared s).lookup v with
      | some a, some b => a.flip == b | _,_ => false) = true
    simp [lookup_signed h.ports pos,lookup_signed h.ports neg]

theorem Partial.holes_empty_of_wellFormed (h : Partial s holes)
    (wf : (Net.mk s.nodes.reverse s.wires.reverse).WellFormed nativeSignature [.neg]) : holes = [] := by
  change (built s).wellFormedB nativeSignature [.neg] = true at wf
  simp only [Net.wellFormedB,Bool.and_eq_true,List.all_eq_true] at wf
  have apart := (List.nodup_append.mp (h.partition.nodup_iff.mpr h.ports)).2.2
  cases holes with
  | nil => rfl
  | cons x xs =>
    have atHole : x ∈ x :: xs := by simp
    have occupied : x.1 ∈ used s := List.contains_iff_mem.mp (wf.1.2 _ (h.signedHoles _ atHole))
    exact False.elim (apart _ occupied _ (List.mem_map_of_mem atHole) rfl)

end S8S10.Compiler
