import S8S10.DemandPhaseColor
import S8S10.CompiledForks
import S8S10.CompilerWellFormed
import S8S10.ReadbackSockets

namespace S8S10.DemandPhase

open Compiler (Builder emit bindTree)
open Compiler.BinderUsePartition (Tree layout build_layout)

/-- The seed is the sole wave in the source graph. All nodes added by
    syntax emission and binder-tree construction are ordinary cells. -/
private def SeedWaves (nodes : List (Nat × Tag)) : Prop :=
  ∀ i t, (i,t) ∈ nodes → t = .nfrcNeg ∨ t = .nfrcPos → i = 0 ∧ t = .nfrcNeg

private theorem tree_ordinary (tree : Tree α) {i t} (live : (i,t) ∈ tree.nodes) :
    t = .eraNeg ∨ t = .dupNeg := by
  induction tree with
  | leaf => contradiction
  | erase => simp [Tree.nodes] at live; exact Or.inl live.2
  | fork id l r hl hr =>
    simp only [Tree.nodes,List.mem_append,List.mem_singleton,Prod.mk.injEq] at live
    rcases live with ((inR | inL) | last)
    · exact hr inR
    · exact hl inL
    · exact Or.inr last.2

private theorem bind_waves (hs : SeedWaves s.nodes) : SeedWaves (bindTree s src uses).nodes := by
  have ns := (build_layout (id : Endpoint → Endpoint) s src uses).2.1
  simp only [List.map_id] at ns
  intro i t live wave
  rw [ns] at live
  rcases List.mem_append.mp live with new | old
  · rcases tree_ordinary _ new with rfl | rfl <;> simp at wave
  · exact hs i t old wave

private theorem emit_waves (t : Term) (s : Builder) (hs : SeedWaves s.nodes) (A path sink) :
    SeedWaves (emit A path sink s t).1.nodes := by
  induction t generalizing s path sink with
  | var => exact hs
  | lam b ih =>
    apply bind_waves
    apply ih
    intro i tag live wave
    rcases List.mem_cons.mp live with eq | old
    · cases eq; simp at wave
    · exact hs i tag old wave
  | app f x hf hx =>
    apply hx
    apply hf
    intro i tag live wave
    rcases List.mem_cons.mp live with eq | old
    · cases eq; cases placed : A path <;> simp [placed] at wave
    · exact hs i tag old wave

private def seedColor : Endpoint → Bool
  | .pin n => n == 0
  | .port n s => n == 0 && s != 0

/-- Initially only the external side of the root NFRC− is hot. This
    uses the compiler's actual wire to the external pin and its linearity. -/
theorem compiled (A : Placement) (closed : t.Closed) : Colored (compileRoot A t) := by
  let g := compileRoot A t
  let s : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
  have reg : FanNativeWires.Regular g := .of_wellFormed (compileRoot_wellFormed A t closed)
  have ext := Compiler.CompiledForks.emit_extends A [] (.port 0 0) s t
  have demand : (0,.nfrcNeg) ∈ g.nodes := List.mem_reverse.mpr (ext.nodes (by simp [s]))
  have root : g.HasWire (.pin 0) (.port 0 1) := .inl (List.mem_reverse.mpr (ext.wires (by simp [s])))
  have waves : SeedWaves g.nodes := by
    intro i tag live
    apply emit_waves t s (by intro i tag h _; simpa [s] using h) A [] (.port 0 0) i tag
    exact List.mem_reverse.mp live
  have matching {u v} (wire : g.HasWire u v) (hot : seedColor u = true) : seedColor v = true := by
    have unique {a b c : Endpoint} (w : g.HasWire a b) (z : g.HasWire a c) : b = c :=
      Option.some.inj ((ReadbackSockets.mate_of_wire reg w).symm.trans (ReadbackSockets.mate_of_wire reg z))
    cases u with
    | pin k =>
      simp [seedColor] at hot
      subst k
      rw [unique wire root]; rfl
    | port i k =>
      simp [seedColor] at hot
      obtain ⟨rfl,nonzero⟩ := hot
      have bound := FanNativeWires.slot_of_wire reg demand wire
      change k ≤ 1 at bound
      obtain rfl : k = 1 := by omega
      rw [unique wire root.symm]; rfl
  refine ⟨⟨fun _ => false,seedColor,rfl,?_,?_,?_⟩⟩
  · intro i tag live k
    by_cases atRoot : i = 0
    · subst i
      obtain rfl := reg.tag_eq live demand
      cases k <;> rfl
    · have neg : tag ≠ .nfrcNeg := fun eq => atRoot (waves i tag live (.inl eq)).1
      have pos : tag ≠ .nfrcPos := fun eq => atRoot (waves i tag live (.inr eq)).1
      cases tag <;> simp_all [seedColor,portPhase]
  · intro i tag live h
    rfl
  · intro u v w
    have fw := matching (u := u) (v := v) (.inl w)
    have bw := matching (u := v) (v := u) (.inr w)
    exact Bool.eq_iff_iff.mpr ⟨fw,bw⟩

end S8S10.DemandPhase
