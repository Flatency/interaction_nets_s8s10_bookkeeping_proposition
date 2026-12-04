import S8S10.CompiledInput
import S8S10.PassiveGraph

namespace S8S10.BareSyntaxOutput

open Compiler (Builder emit bindTree Partial PendingBound)
open Compiler.BinderUsePartition (Tree layout build_layout)

private def seed : Builder := ⟨0,[],[]⟩
private def fragment (t : Term) := emit (fun _ => true) [] (.pin 0) seed t

/-- Ordinary syntax rooted directly at the result pin. Repeated binder
    occurrences use the compiler's negative fan tree. -/
def net (t : Term) : Net Tag :=
  let s := (fragment t).1
  ⟨s.nodes.reverse,s.wires.reverse⟩

private theorem seed_ready : Partial seed [(.pin 0,.neg)] := by
  constructor
  · simp [seed]
  · change ∀ e ∈ [Endpoint.pin 0], _
    simp
    trivial
  · decide
  · decide
  · exact .refl _
  · intro x mem; exact mem
  · intro _ mem; contradiction

private theorem no_uses (closed : t.Closed) : (fragment t).2 = [] := by
  have clear := (Compiler.emit_scoped t 0 (fun _ => true) [] (.pin 0) seed).mpr closed
  cases h : (fragment t).2 with
  | nil => rfl
  | cons v vs => exact False.elim (Nat.not_lt_zero _ (clear v (by change v ∈ (fragment t).2; simp [h])))

theorem wellFormed (closed : t.Closed) : (net t).WellFormed nativeSignature [.neg] := by
  have compiled := Compiler.emit_partial t (fun _ => true) [] (.pin 0) seed [] seed_ready
  change Partial (fragment t).1 (Compiler.useSockets (fragment t).2 ++ []) at compiled
  rw [no_uses closed] at compiled
  exact compiled.finish

theorem reads (closed : t.Closed) : ReadsRoot (net t) t := by
  apply Compiler.SyntaxAt.read (reg := .of_wellFormed (wellFormed closed))
  apply Compiler.emit_syntax t (fun _ => true) [] (.pin 0) seed _ [] (by simp) (by simp)
  · exact ⟨fun _ h => List.mem_reverse.mpr h,fun _ h => .inl (List.mem_reverse.mpr h)⟩
  · change PendingBound _ [] (fragment t).2
    rw [no_uses closed]
    exact fun _ _ h => nomatch h

def Ordinary (t : Tag) := t = .lam ∨ t = .app ∨ t = .dupNeg ∨ t = .eraNeg
private def OrdinaryRows (xs : List (Nat × Tag)) := ∀ v ∈ xs, Ordinary v.2

private theorem tree_ordinary (tree : Tree α) : OrdinaryRows tree.nodes := by
  induction tree with
  | leaf => intro _ h; contradiction
  | erase => rintro v h; cases List.mem_singleton.mp h; exact .inr (.inr (.inr rfl))
  | fork n l r hl hr =>
    intro v h
    rcases List.mem_append.mp h with parts | last
    · exact (List.mem_append.mp parts).elim (hr _) (hl _)
    · cases List.mem_singleton.mp last; exact .inr (.inr (.inl rfl))

private theorem emit_ordinary (t : Term) (s : Builder) (start : OrdinaryRows s.nodes) (path sink) :
    OrdinaryRows (emit (fun _ => true) path sink s t).1.nodes := by
  induction t generalizing s path sink with
  | var => exact start
  | lam b ih =>
    let st := (s.cell .lam).link sink (.port s.next 0)
    let body := emit (fun _ => true) (path ++ [.body]) (.port s.next 2) st b
    have before : OrdinaryRows body.1.nodes := ih st (by
      intro v h; rcases List.mem_cons.mp h with rfl | h
      · exact .inl rfl
      · exact start _ h) _ _
    have eq := (build_layout (id : Endpoint → Endpoint) body.1 (.port s.next 1) (Compiler.binderSinks body.2)).2.1
    simp only [List.map_id] at eq
    change OrdinaryRows (bindTree body.1 (.port s.next 1) (Compiler.binderSinks body.2)).nodes
    rw [eq]
    exact fun v h => (List.mem_append.mp h).elim (tree_ordinary _ _) (before _)
  | app f x hf hx =>
    apply hx
    apply hf
    intro v h; rcases List.mem_cons.mp h with rfl | h
    · exact .inr (.inl rfl)
    · exact start _ h

theorem tags (v : Nat × Tag) (present : v ∈ (net t).nodes) : Ordinary v.2 :=
  emit_ordinary t seed (fun _ h => nomatch h) [] (.pin 0) v (List.mem_reverse.mp present)

private def Auxiliary (e : Endpoint) := ∀ n, e ≠ .port n 0
private def Passive (ws : List Wire) := ∀ w ∈ ws, PassiveGraph.passive w = true

private theorem passive_of_aux {u v : Endpoint} (h : Auxiliary u ∨ Auxiliary v) :
    PassiveGraph.passive (u,v) = true := by
  cases bit : PassiveGraph.passive (u,v) with
  | true => rfl
  | false =>
    obtain ⟨i,j,eq⟩ := (PassiveGraph.passive_eq_false_iff _).mp bit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact False.elim (h.elim (fun u => u i rfl) (fun v => v j rfl))

private theorem tree_passive (tree : Tree Endpoint) (src : Endpoint) (away : Auxiliary src) :
    Passive (tree.wires id src) := by
  induction tree generalizing src with
  | leaf | erase =>
    intro w h; cases List.mem_singleton.mp h
    exact passive_of_aux (.inl away)
  | fork n l r hl hr =>
    intro w h
    rcases List.mem_append.mp h with parts | last
    · rcases List.mem_append.mp parts with right | left
      · exact hr _ (by intro i bad; cases bad) _ right
      · exact hl _ (by intro i bad; cases bad) _ left
    · cases List.mem_singleton.mp last; exact passive_of_aux (.inl away)

private theorem bind_passive (old : Passive s.wires) (aux : Auxiliary src) (uses : List Endpoint) :
    Passive (bindTree s src uses).wires := by
  have eq := (build_layout (id : Endpoint → Endpoint) s src uses).2.2
  simp only [List.map_id] at eq
  rw [eq]
  exact fun w h => (List.mem_append.mp h).elim (tree_passive _ _ aux _) (old _)

private theorem emit_passive (t : Term) (normal : t.normal = true) (s : Builder) (old : Passive s.wires)
    (path sink) (entry : t.isLam = true → Auxiliary sink) :
    Passive (emit (fun _ => true) path sink s t).1.wires := by
  induction t generalizing s path sink with
  | var => exact old
  | lam b ih =>
    apply bind_passive _ (by intro n h; cases h)
    apply ih normal
    · intro w h
      rcases List.mem_cons.mp h with rfl | h
      · exact passive_of_aux (.inl (entry rfl))
      · exact old _ h
    · intro _ n h; cases h
  | app f x hf hx =>
    simp only [Term.normal,Bool.and_eq_true,Bool.not_eq_true'] at normal
    apply hx normal.2
    · apply hf normal.1.2
      · intro w h
        rcases List.mem_cons.mp h with rfl | h
        · exact passive_of_aux (.inr (by intro n bad; cases bad))
        · exact old _ h
      · intro lam
        simp [normal.1.1] at lam
    · intro _ n h; cases h

/-- A beta-normal source produces no principal-to-principal wire anywhere
    in the output, even in the erasure and duplication trees. -/
theorem passive (normal : t.normal = true) : (net t).wires.all PassiveGraph.passive = true :=
  List.all_eq_true.mpr (fun w h => emit_passive t normal seed (fun _ h => nomatch h)
    [] (.pin 0) (by intro _ n eq; cases eq) w (List.mem_reverse.mp h))

theorem terminal (normal : t.normal = true) (o : Oracle) (past : List Frame) :
    Schedule.Terminal (RefStep o) ⟨net t,past⟩ := by
  apply (ref_terminal_iff ..).mpr
  rintro i j a b pair
  have all := List.all_eq_true.mp (passive normal)
  rcases pair.2.2.2.2.2 with forward | backward
  · exact Bool.noConfusion (all _ forward)
  · exact Bool.noConfusion (all _ backward)

end S8S10.BareSyntaxOutput
