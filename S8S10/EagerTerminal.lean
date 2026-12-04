import S8S10.PassiveReadNormal
import S8S10.BinderUsePartition
import S8S10.Problem

namespace S8S10.EagerTerminal

open Compiler (Builder emit bindTree)
open Compiler.BinderUsePartition (Tree layout build_layout)

private def NoLAPP (nodes : List (Nat × Tag)) := ∀ i, (i,.lapp) ∉ nodes

private theorem tree_clear (tree : Tree α) : NoLAPP tree.nodes := by
  induction tree with
  | erase => simp [NoLAPP,Tree.nodes]
  | leaf => simp [NoLAPP,Tree.nodes]
  | fork n l r hl hr => intro i; simp [Tree.nodes,hl i,hr i]

private theorem bind_clear (clear : NoLAPP s.nodes) : NoLAPP (bindTree s src uses).nodes := by
  have eq := (build_layout (id : Endpoint → Endpoint) s src uses).2.1
  simp only [List.map_id] at eq
  intro i
  rw [eq]
  simp [tree_clear (layout s.next uses) i,clear i]

private theorem emit_clear (t : Term) (s : Builder) (clear : NoLAPP s.nodes) (path sink) :
    NoLAPP (emit (fun _ => true) path sink s t).1.nodes := by
  induction t generalizing path sink s with
  | var => exact clear
  | lam b ih =>
    apply bind_clear
    apply ih
    intro i
    simp [Builder.cell,Builder.link,clear i]
  | app f x hf hx =>
    apply hx
    apply hf
    intro i
    simp [Builder.cell,Builder.link,clear i]

theorem compiled (t : Term) : ∀ i, (i,.lapp) ∉ (compileRoot (fun _ => true) t).nodes := by
  have h := emit_clear t ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ (by simp [NoLAPP]) [] (.port 0 0)
  simpa only [compileRoot,rootFragment,List.mem_reverse] using h

private theorem native_clear (patch : nativeRhs bit a b = some rhs) (ha : a ≠ .lapp) (hb : b ≠ .lapp) :
    NoLAPP rhs.nodes := by
  have check : (nativeRhs bit a b).all (fun g => !(g.nodes.map Prod.snd).contains .lapp) = true := by
    cases bit <;> cases a <;> cases b <;> first | contradiction | decide +kernel
  rw [patch] at check
  intro i mem
  have absent : Tag.lapp ∉ rhs.nodes.map Prod.snd := by simpa using check
  exact absent (List.mem_map_of_mem (f := Prod.snd) mem)

private theorem fire_clear (fire : RefFire o r f u) (old : NoLAPP r.net.nodes) : NoLAPP u.net.nodes := by
  cases fire with
  | @fire p n a b rhs active patch =>
    have born := native_clear patch (fun eq => old p (eq ▸ active.2.1)) (fun eq => old n (eq ▸ active.2.2.1))
    intro i mem
    rcases List.mem_append.mp mem with keep | new
    · exact old i (List.mem_filter.mp keep).1
    · obtain ⟨⟨slot,tag⟩,member,eq⟩ := List.mem_map.mp new
      have same : tag = .lapp := congrArg Prod.snd eq
      exact born slot (same ▸ member)

private theorem steps_clear (steps : Schedule.Steps (RefStep o) k r u) (clear : NoLAPP r.net.nodes) :
    NoLAPP u.net.nodes := by
  induction steps with
  | nil => exact clear
  | cons edge _ ih =>
    obtain ⟨_,fire⟩ := edge
    exact ih (fire_clear fire clear)

/-- For eager compilation the native rules preserve the absence of LAPP.
    Thus every successful root read of every terminal reference run is
    beta-normal, independently of its fan answers. -/
theorem normal_of_run (steps : Schedule.Steps (RefStep o) k (refInit (fun _ => true) t) r)
    (halt : Schedule.Terminal (RefStep o) r) (seen : ReadsRoot r.net u) : u.normal = true :=
  PassiveReadNormal.terminal_normal halt (steps_clear steps (compiled t)) seen

end S8S10.EagerTerminal
