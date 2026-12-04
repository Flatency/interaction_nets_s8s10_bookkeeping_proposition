import S8S10.CompilerWellFormed
import S8S10.CompiledForks
import S8S10.FanNativeLayout
import S8S10.Persistence

namespace S8S10.FrozenGarbage

open Compiler

/-- The argument is born under an eraser, without a boundary/result wire.
    Every application in the argument is compiled in its suspended geometry. -/
def seed : Builder := ⟨1,[(0,.eraNeg)],[]⟩

def fragment (t : Term) := emit allLAPP [] (.port 0 0) seed t

def net (t : Term) : Net Tag :=
  let s := (fragment t).1
  ⟨s.nodes.reverse,s.wires.reverse⟩

private theorem seed_partial : Partial seed [(.port 0 0,.neg),(.pin 0,.neg)] := by
  constructor
  · simp [seed]
  · change ∀ e ∈ [Endpoint.pin 0,.port 0 0], _
    intro e m; rcases List.mem_cons.mp m with rfl | m
    · trivial
    · obtain rfl := List.mem_singleton.mp m; exact Nat.zero_lt_one
  · decide
  · decide
  · exact .swap _ _ []
  · decide +kernel
  · simp [seed]

private theorem pin_partial (closed : t.Closed) : Partial (fragment t).1 [(.pin 0,.neg)] := by
  have noUses := (emit_scoped t 0 allLAPP [] (.port 0 0) seed).mpr closed
  have empty : (fragment t).2 = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x h =>
    Nat.not_lt_zero _ (noUses x h))
  have ready := emit_partial t allLAPP [] (.port 0 0) seed [(.pin 0,.neg)] seed_partial
  change Partial (fragment t).1 (useSockets (fragment t).2 ++ _) at ready
  simpa [empty,useSockets] using ready

private theorem lookup_port {xs : List Socket} (unique : (xs.map Prod.fst).Nodup)
    (mem : (e,p) ∈ xs) : xs.lookup e = some p := by
  induction xs with
  | nil => cases mem
  | cons head rest ih =>
    obtain ⟨v,q⟩ := head
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with eq | h
    · cases eq; simp
    · have inRest : e ∈ rest.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) h
      have ne : e ≠ v := fun eq => fresh (eq ▸ inRest)
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih tail h

/-- The ordinary builder invariant reserves its external pin. If that pin is
    the sole unused socket, omitting it gives a well-formed empty boundary. -/
private theorem finish_empty (s : Builder) (done : Partial s [(.pin 0,.neg)]) :
    (Net.mk s.nodes.reverse s.wires.reverse).WellFormed nativeSignature [] := by
  let g : Net Tag := ⟨s.nodes.reverse,s.wires.reverse⟩
  let ports := g.portList nativeSignature []
  let used := g.wires.flatMap (fun w => [w.1,w.2])
  have inventory : (used ++ [Endpoint.pin 0]).Perm (Endpoint.pin 0 :: ports.map Prod.fst) := done.partition
  have accounted : used.Perm (ports.map Prod.fst) :=
    List.Perm.cons_inv ((List.perm_append_comm (l₁ := [Endpoint.pin 0]) (l₂ := used)).trans inventory)
  have unique : (Endpoint.pin 0 :: ports.map Prod.fst).Nodup := done.ports
  obtain ⟨noPin,distinct⟩ := List.nodup_cons.mp unique
  have signed {u v} (w : (u,v) ∈ g.wires) :
      ∃ p, (u,p) ∈ ports ∧ (v,p.flip) ∈ ports := by
    have cut {e d} (inside : e ∈ used) (sig : (e,d) ∈ (Endpoint.pin 0,Polarity.neg) :: ports) :
        (e,d) ∈ ports := by
      rcases List.mem_cons.mp sig with eq | old
      · cases eq; exact False.elim (noPin (accounted.mem_iff.mp inside))
      · exact old
    obtain ⟨p,h,k⟩ := done.signedWires _ (List.mem_reverse.mp w)
    exact ⟨p,cut (List.mem_flatMap.mpr ⟨_,w,by simp⟩) h,cut (List.mem_flatMap.mpr ⟨_,w,by simp⟩) k⟩
  change g.wellFormedB nativeSignature [] = true
  simp only [Net.wellFormedB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨((List.reverse_perm s.nodes).map Prod.fst).nodup_iff.mpr done.ids,
    accounted.nodup_iff.mpr distinct⟩,?_⟩,?_⟩
  · intro row h
    exact List.contains_iff_mem.mpr (accounted.mem_iff.mpr (List.mem_map_of_mem h))
  · apply List.all_eq_true.mpr
    rintro ⟨u,v⟩ edge
    obtain ⟨p,h,k⟩ := signed edge
    change (match ports.lookup u, ports.lookup v with | some a,some b => a.flip == b | _,_ => false) = true
    simp [lookup_port distinct h,lookup_port distinct k]

theorem wellFormed (closed : t.Closed) : (net t).WellFormed nativeSignature [] :=
  finish_empty _ (pin_partial closed)

private def safe : Endpoint → Prop
  | .pin _ => True
  | .port n k => n = 0 ∨ k ≠ 0

private def quiet (s : Builder) := ∀ w ∈ s.wires, safe w.1 ∨ safe w.2

private theorem attach (s : Builder) (q : quiet s) (tag : Tag) (src dst : Endpoint)
    (ok : safe src) : quiet ((s.cell tag).link src dst) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | h
  · exact Or.inl ok
  · exact q _ h

private theorem bindQuiet (fuel : Nat) (s : Builder) (src : Endpoint) (uses : List Endpoint)
    (fits : uses.length ≤ fuel) (q : quiet s) (ok : safe src) :
    quiet (bindTreeAux fuel s src uses fits) := by
  induction fuel, s, src, uses, fits using bindTreeAux.induct with
  | case1 => simp only [bindTreeAux]; exact attach _ q _ _ _ ok
  | case2 =>
    simp only [bindTreeAux]
    intro w mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact Or.inl ok
    · exact q _ old
  | case3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right =>
    exact right (left (attach _ q _ _ _ ok) (Or.inr (by decide))) (Or.inr (by decide))

private theorem emitQuiet (t : Term) (path : List Branch) (dst : Endpoint) (s : Builder)
    (q : quiet s) (ok : safe dst) : quiet (emit allLAPP path dst s t).1 := by
  induction t generalizing path dst s with
  | var => exact q
  | lam b ih =>
    apply bindQuiet
    · exact ih _ _ _ (attach _ q _ _ _ ok) (Or.inr (by decide))
    · exact Or.inr (by decide)
  | app f a ihf iha =>
    exact iha _ _ _ (ihf _ _ _ (attach _ q _ _ _ ok) (Or.inr (by simp [allLAPP]))) (Or.inr (by decide))

private theorem root_wire {s : Builder} (q : quiet s) (edge :
    (Net.mk s.nodes.reverse s.wires.reverse).HasWire (.port i 0) (.port j 0)) :
    i = 0 ∨ j = 0 := by
  rcases edge with e | e
  · simpa [safe] using q _ (List.mem_reverse.mp e)
  · simpa [safe,or_comm] using q _ (List.mem_reverse.mp e)

/-- Every internal principal-principal wire of the frozen compiler touches
    node zero. Free variables and repeated bound uses are both allowed. -/
theorem frozen_principal_wire (t : Term)
    (wire : (frozenRoot t).HasWire (.port i 0) (.port j 0)) : i = 0 ∨ j = 0 :=
  root_wire (emitQuiet t [] (.port 0 0) _ (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact Or.inl trivial)
    (Or.inl rfl)) wire

theorem erased_principal_wire (t : Term)
    (wire : (net t).HasWire (.port i 0) (.port j 0)) : i = 0 ∨ j = 0 :=
  root_wire (emitQuiet t [] (.port 0 0) seed (by intro w hw; cases hw) (Or.inl rfl)) wire

private theorem active_root {g : Net Tag} (reg : FanNativeWires.Regular g)
    (root : (0,tag) ∈ g.nodes) (negative : tag.principal = .neg)
    (owners : i = 0 ∨ j = 0) (active : ActiveAt nativeSignature g i j a b) :
    j = 0 ∧ b = tag := by
  rcases owners with rfl | rfl
  · have eq := reg.tag_eq active.2.1 root
    have pos := active.2.2.2.1
    change a.principal = .pos at pos
    simp [eq,negative] at pos
  · exact ⟨rfl,reg.tag_eq active.2.2.1 root⟩

theorem active_eraser (closed : t.Closed) (active : ActiveAt nativeSignature (net t) i j a b) :
    j = 0 ∧ b = .eraNeg := by
  apply active_root (FanNativeWires.Regular.of_wellFormed (wellFormed closed)) _ rfl
    (erased_principal_wire t active.2.2.2.2.2) active
  exact List.mem_reverse.mpr ((CompiledForks.emit_extends allLAPP [] (.port 0 0) seed t).nodes (by decide))

theorem active_demand (closed : t.Closed) (active : ActiveAt nativeSignature (frozenRoot t) i j a b) :
    j = 0 ∧ b = .nfrcNeg := by
  apply active_root (FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed _ _ closed)) _ rfl
    (frozen_principal_wire t active.2.2.2.2.2) active
  exact List.mem_reverse.mpr ((CompiledForks.emit_extends allLAPP [] (.port 0 0)
    ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ t).nodes (by decide))

private theorem top_cell (s : Builder) (t : Term) (closed : t.Closed) :
    ∃ a, (a = Tag.lam ∨ a = .lapp) ∧
      (s.next,a) ∈ (emit allLAPP [] (.port 0 0) s t).1.nodes ∧
      (.port 0 0,.port s.next 0) ∈ (emit allLAPP [] (.port 0 0) s t).1.wires := by
  cases t with
  | var i => exact False.elim (Nat.not_lt_zero i closed)
  | lam b =>
    let st := (s.cell .lam).link (.port 0 0) (.port s.next 0)
    let body := emit allLAPP [.body] (.port s.next 2) st b
    have inside := CompiledForks.emit_extends allLAPP [.body] (.port s.next 2) st b
    have after := CompiledForks.bind_extends body.1 (.port s.next 1) (binderSinks body.2)
    exact ⟨.lam,.inl rfl,after.nodes (inside.nodes (List.mem_cons_self ..)),
      after.wires (inside.wires (List.mem_cons_self ..))⟩
  | app f a =>
    let st := (s.cell .lapp).link (.port 0 0) (.port s.next 0)
    let fn := emit allLAPP [.fn] (.port s.next 2) st f
    have left := CompiledForks.emit_extends allLAPP [.fn] (.port s.next 2) st f
    have right := CompiledForks.emit_extends allLAPP [.arg] (.port s.next 1) fn.1 a
    exact ⟨.lapp,.inr rfl,right.nodes (left.nodes (List.mem_cons_self ..)),
      right.wires (left.wires (List.mem_cons_self ..))⟩

/-- Every closed erased suspension starts with exactly one enabled site,
    node 1 against the eraser at node 0, including non-affine suspensions. -/
theorem unique_initial (closed : t.Closed) :
    ∃ a, (a = Tag.lam ∨ a = .lapp) ∧ ActiveAt nativeSignature (net t) 1 0 a .eraNeg ∧
      ∀ i j x y, ActiveAt nativeSignature (net t) i j x y → i = 1 ∧ j = 0 ∧ x = a ∧ y = .eraNeg := by
  obtain ⟨a,top,member,wire⟩ := top_cell seed t closed
  have root : (0,Tag.eraNeg) ∈ (net t).nodes := List.mem_reverse.mpr
    ((CompiledForks.emit_extends allLAPP [] (.port 0 0) seed t).nodes (by decide))
  have head : (1,a) ∈ (net t).nodes := List.mem_reverse.mpr member
  have edge : (net t).HasWire (.port 0 0) (.port 1 0) := Or.inl (List.mem_reverse.mpr wire)
  have reg := FanNativeWires.Regular.of_wellFormed (wellFormed closed)
  refine ⟨a,top,⟨by decide,head,root,by rcases top with rfl | rfl <;> rfl,rfl,edge.symm⟩,?_⟩
  intro i j x y active
  obtain ⟨rfl,rfl⟩ := active_eraser closed active
  have same := unique_mate reg.unique active.2.2.2.2.2.symm edge
  obtain ⟨rfl,_⟩ := Endpoint.port.inj same
  exact ⟨rfl,rfl,reg.tag_eq active.2.1 head,rfl⟩

private def auxiliary : Endpoint → Prop
  | .port _ 0 => False
  | _ => True

private theorem outer_aux (uses : Uses) (h : ∀ x ∈ uses, auxiliary x.2) :
    ∀ x ∈ outerUses uses, auxiliary x.2 := by
  intro x mem
  obtain ⟨⟨k,e⟩,inside,eq⟩ := List.mem_filterMap.mp mem
  cases k with
  | zero => cases eq
  | succ k => cases eq; exact h (k+1,e) inside

private theorem use_aux (t : Term) (path : List Branch) (sink : Endpoint) (s : Builder)
    (h : auxiliary sink) : ∀ x ∈ (emit allLAPP path sink s t).2, auxiliary x.2 := by
  induction t generalizing path sink s with
  | var => intro x mem; obtain rfl := List.mem_singleton.mp mem; exact h
  | lam b ih => exact outer_aux _ (ih _ _ _ trivial)
  | app f a hf ha =>
    intro x mem
    rcases List.mem_append.mp mem with l | r
    · exact hf _ _ _ (by simp [allLAPP,auxiliary]) _ l
    · exact ha _ (.port s.next 1) _ trivial _ r

private theorem bound_aux (uses : Uses) (h : ∀ x ∈ uses, auxiliary x.2) :
    ∀ e ∈ binderSinks uses, auxiliary e := by
  intro e mem
  obtain ⟨⟨k,x⟩,inside,eq⟩ := List.mem_filterMap.mp mem
  cases k with
  | zero => cases eq; exact h _ inside
  | succ => cases eq

private def below (n : Nat) : Endpoint → Prop
  | .pin _ => True
  | .port m _ => m < n

private def orderEnd : Endpoint → Endpoint → Prop
  | .port child 0,.port parent (_+1) => parent < child
  | _,_ => True

private def Ranked (s : Builder) : Prop :=
  ∀ w ∈ s.wires, orderEnd w.1 w.2 ∧ orderEnd w.2 w.1

private theorem ranked_cell (rank : Ranked s) (low : below s.next src) (tag : Tag) :
    Ranked ((s.cell tag).link src (.port s.next 0)) := by
  intro w member
  rcases List.mem_cons.mp member with rfl | mem
  · cases src with
    | pin => exact ⟨trivial,trivial⟩
    | port n k => cases k <;> simp_all [orderEnd,below]
  · exact rank w mem

private theorem ranked_link (rank : Ranked s) (l : auxiliary x) (r : auxiliary y) :
    Ranked (s.link x y) := by
  intro w member
  rcases List.mem_cons.mp member with rfl | mem
  · have safeEnd (a b : Endpoint) (ok : auxiliary a) : orderEnd a b := by
      cases a with
      | pin => trivial
      | port n k => cases k <;> first | contradiction | trivial
    exact ⟨safeEnd _ _ l,safeEnd _ _ r⟩
  · exact rank w mem

private theorem rank_bind (fuel : Nat) (s : Builder) (src : Endpoint) (xs : List Endpoint)
    (fits : xs.length ≤ fuel) (rank : Ranked s) (low : below s.next src) (aux : auxiliary src)
    (allAux : ∀ x ∈ xs, auxiliary x) :
    s.next ≤ (bindTreeAux fuel s src xs fits).next ∧ Ranked (bindTreeAux fuel s src xs fits) := by
  induction fuel, s, src, xs, fits using bindTreeAux.induct with
  | case1 =>
    simp only [bindTreeAux]
    exact ⟨Nat.le_succ _,ranked_cell rank low _⟩
  | case2 =>
    simp only [bindTreeAux]
    exact ⟨Nat.le_refl _,ranked_link rank aux (allAux _ (by simp))⟩
  | case3 _ st _ _ _ _ _ ends mid _ start _ _ afterLeft hl hr =>
    have l := hl (ranked_cell rank low _) (Nat.lt_succ_self st.next) trivial
      (fun _ h => allAux _ (List.mem_of_mem_take h))
    have after : st.next < afterLeft.next := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) l.1
    have r := hr l.2 after trivial (fun _ h => allAux _ (List.mem_of_mem_drop h))
    exact ⟨Nat.le_trans (Nat.le_of_lt after) r.1,r.2⟩

private theorem emit_rank (t : Term) (path : List Branch) (sink : Endpoint) (s : Builder)
    (rank : Ranked s) (low : below s.next sink) :
    s.next ≤ (emit allLAPP path sink s t).1.next ∧ Ranked (emit allLAPP path sink s t).1 := by
  induction t generalizing path sink s with
  | var => exact ⟨Nat.le_refl _,rank⟩
  | lam b ih =>
    let start := (s.cell .lam).link sink (.port s.next 0)
    let body := emit allLAPP (path ++ [.body]) (.port s.next 2) start b
    obtain ⟨growth,inside⟩ := ih (path ++ [.body]) (.port s.next 2) start
      (ranked_cell rank low _) (Nat.lt_succ_self _)
    have older : s.next < body.1.next := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) growth
    have bound := rank_bind _ body.1 (.port s.next 1) (binderSinks body.2) (Nat.le_refl _)
      inside older trivial (bound_aux _ (use_aux b _ _ _ trivial))
    exact ⟨Nat.le_trans (Nat.le_of_lt older) bound.1,bound.2⟩
  | app f a hf ha =>
    let start := (s.cell .lapp).link sink (.port s.next 0)
    let fn := emit allLAPP (path ++ [.fn]) (.port s.next 2) start f
    have l := hf (path ++ [.fn]) (.port s.next 2) start (ranked_cell rank low _) (Nat.lt_succ_self _)
    have older : s.next < fn.1.next := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) l.1
    have r := ha (path ++ [.arg]) (.port s.next 1) fn.1 l.2 older
    exact ⟨Nat.le_trans (Nat.le_of_lt older) r.1,r.2⟩

/-- Every principal attached to an auxiliary has a strictly later physical
    allocation ID than that auxiliary's owner. This covers binder forks and
    erasers, as well as syntax; it also holds with unresolved free uses. -/
theorem ranked (t : Term) (wire : (net t).HasWire (.port child 0) (.port parent (k+1))) :
    parent < child := by
  have h := (emit_rank t [] (.port 0 0) seed (by intro w hw; cases hw) Nat.zero_lt_one).2
  rcases wire with m | m
  · exact (h _ (List.mem_reverse.mp m)).1
  · exact (h _ (List.mem_reverse.mp m)).2

/-- In a full all-LAPP root compilation, every principal wired to an
    auxiliary belongs to a node allocated after the auxiliary's owner. -/
theorem compiled_ranked (t : Term)
    (wire : (compileRoot allLAPP t).HasWire (.port child 0) (.port parent (k+1))) : parent < child := by
  let header : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
  have ok : Ranked header := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | no
    · exact ⟨trivial,trivial⟩
    · cases no
  have h := (emit_rank t [] (.port 0 0) header ok Nat.zero_lt_one).2
  rcases wire with edge | edge
  · exact (h _ (List.mem_reverse.mp edge)).1
  · exact (h _ (List.mem_reverse.mp edge)).2

end S8S10.FrozenGarbage
