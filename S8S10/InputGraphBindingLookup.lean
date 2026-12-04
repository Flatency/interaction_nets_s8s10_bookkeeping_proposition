import S8S10.LampingRootFanBindings
import S8S10.VariableHistorySeed

namespace S8S10.PortOrigin.InputGraphBindingLookup

open Lamping Graph AG AG.Readback
open Source (Addr binderAt)
open LampingProjection (encode)
open VariableHistorySearch (State Valid)
open Development (Mark)
open VariablePortReference (owner)

variable {B : Type} [FiniteNames B] [DecidableEq B]

/-- A candidate binder must lie on the variable's access word. Test those
    prefixes against the actual graph readback, retaining no guessed owner. -/
def findOwner (g : ExecutableNet B) (root : B) (dom : ReadbackDomain g.graph.net root)
    (v : Addr) : Option Addr :=
  ((List.range (v.length + 1)).map (fun n => v.take n)).find? fun a =>
    (LampingRootFanBindings.lookup g root dom v a).isSome

theorem findOwner_eq (g : ExecutableNet B) (dom : ReadbackDomain g.graph.net root)
    (matches_ : Matches g.graph.net root (encode t)) (v : Addr) :
    findOwner g root dom v = binderAt t v := by
  let test := fun a => (LampingRootFanBindings.lookup g root dom v a).isSome
  have correct (a : Addr) : test a = true ↔ binderAt t v = some a :=
    (LampingRootFanBindings.lookup_some g dom matches_).trans (LampingProjection.accessBinds_iff _ _ matches_)
  apply Option.ext
  intro a
  constructor
  · intro ok
    exact (correct _).mp (List.find?_some ok)
  · intro bound
    obtain ⟨_,q,split,_,_⟩ := LexicalSubterm.binder_iff.mp bound
    have le : a.length ≤ v.length := by simp [split]
    have mem : a ∈ (List.range (v.length+1)).map (fun n => v.take n) := by
      refine List.mem_map.mpr ⟨a.length,List.mem_range.mpr (by omega),?_⟩
      simp [split]
    have hit := List.find?_isSome.mpr ⟨a,mem,(correct _).mpr bound⟩
    obtain ⟨actual,yes⟩ := Option.isSome_iff_exists.mp hit
    exact (Option.some.inj (((correct _).mp (List.find?_some yes)).symm.trans bound)) ▸ yes

def input (t : Term) (ct : t.Closed) : Addr → Option Addr :=
  findOwner (ExecutableNet.initial (encode t)) (.inl ())
    (LampingBindingCursor.trace_domain ((LampingProjection.index_scoped t 0).mpr ct) (.refl _))

theorem input_eq (ct : t.Closed) (v : Addr) : input t ct v = binderAt t v :=
  findOwner_eq _ _ (encode_closed_matches _ ((LampingProjection.index_scoped t 0).mpr ct) 0) _

theorem input_iff_loop (ct : t.Closed) :
    input t ct v = some a ↔ VariableHistorySeed.Loop t v a := by
  rw [input_eq ct,VariableHistorySeed.loop_iff ct]

/-- The query may be issued after arbitrary legal substitutions. A missing
    original access or an absent dynamic variable also has a specified value. -/
theorem dynamic (ct : t.Closed) (legal : Valid t ps state) (x : Mark) :
    VariableHistorySeed.answer (input t ct) state x = owner state.term x :=
  VariableHistorySeed.answer_eq ct legal (input_eq ct _)

end S8S10.PortOrigin.InputGraphBindingLookup
