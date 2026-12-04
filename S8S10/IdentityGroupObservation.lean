import S8S10.GroupedSourceBinding
import S8S10.CompiledIdentityWindows

namespace S8S10.PortOrigin.IdentityGroupObservation

open Source (Addr)
open SourceWindowBinding (inWindow readGroups)

abbrev window := CompiledIdentityWindows.identityCopy

def port (object : Addr) (side : LamSide) (use : Addr) : Lineage.Port :=
  ⟨⟨object,[]⟩,side,⟨use,[]⟩⟩

def wire (object use : Addr) : SourceWindowBinding.Wire := ⟨⟨object,[use]⟩,[.body],[]⟩

def cell (source : Term) (object : Addr) (saved pos neg : List Addr) :=
  readGroups source (saved.map (window object)) (pos.map (port object .binder)) (neg.map (port object .body))

private theorem singleton_window (object use p n : Addr) :
    inWindow (port object .binder p) (port object .body n) (window object use) =
      if p = use ∧ n = use then [wire object use] else [] :=
  SourceWindowBinding.identity_window object use p n

private theorem read_single {saved : List Addr} {p n : Addr}
    (identity : Source.subtermAt source object = some (.lam (.var 0))) :
    SourceWindowBinding.read source (some (saved.map (window object)))
        (some (port object .binder p)) (some (port object .body n)) =
      some (saved.flatMap fun u => if p = u ∧ n = u then [wire object u] else []) := by
  calc
    _ = some ((saved.map (window object)).flatMap
          (inWindow (port object .binder p) (port object .body n))) := by
        simp [SourceWindowBinding.read,port,identity,guard]
    _ = _ := by simp [List.flatMap_map,singleton_window]

/-- A wire is present exactly at a use shared by the positive branch, the
    negative branch, and the list of saved source occurrences. -/
theorem cell_mem {saved pos neg : List Addr}
    (identity : Source.subtermAt source object = some (.lam (.var 0)))
    (seen : cell source object saved pos neg = some ws) :
    w ∈ ws ↔ ∃ u ∈ saved, u ∈ pos ∧ u ∈ neg ∧ w = wire object u := by
  constructor
  · intro hw
    obtain ⟨bp,hb,bn,hn,us,r,mem⟩ := (SourceWindowBinding.readGroups_mem seen).mp hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨n,hnUse,rfl⟩ := List.mem_map.mp hn
    rw [read_single identity] at r
    cases Option.some.inj r
    obtain ⟨u,hu,inCell⟩ := List.mem_flatMap.mp mem
    split at inCell
    next both =>
      obtain ⟨rfl,rfl⟩ := both
      exact ⟨_,hu,hp,hnUse,List.mem_singleton.mp inCell⟩
    next => contradiction
  · rintro ⟨u,hu,hp,hn,rfl⟩
    apply (SourceWindowBinding.readGroups_mem seen).mpr
    refine ⟨_,List.mem_map.mpr ⟨_,hp,rfl⟩,_,List.mem_map.mpr ⟨_,hn,rfl⟩,_,read_single identity,?_⟩
    exact List.mem_flatMap.mpr ⟨u,hu,by simp⟩

/-- Nonempty groups always produce a defined cell. Empty saved histories
    therefore return a defined empty list, as do disjoint use groups. -/
theorem cell_spec {saved pos neg : List Addr}
    (identity : Source.subtermAt source object = some (.lam (.var 0))) (hp : pos ≠ []) (hn : neg ≠ []) :
    ∃ ws, cell source object saved pos neg = some ws ∧
      (ws ≠ [] ↔ ∃ u ∈ saved, u ∈ pos ∧ u ∈ neg) := by
  obtain ⟨ws,seen⟩ : ∃ ws, cell source object saved pos neg = some ws := by
    apply SourceWindowBinding.readGroups_defined (by simpa using hp) (by simpa using hn)
    intro bp hb bn hn'
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hn'
    exact ⟨_,read_single identity⟩
  refine ⟨ws,seen,?_⟩
  constructor
  · intro ne
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨u,hs,hp,hn,_⟩ := (cell_mem identity seen).mp hw
    exact ⟨u,hs,hp,hn⟩
  · rintro ⟨u,hs,hp,hn⟩ empty
    have hit := (cell_mem identity seen).mpr ⟨u,hs,hp,hn,rfl⟩
    simp [empty] at hit

theorem defined_iff {saved pos neg : List Addr}
    (identity : Source.subtermAt source object = some (.lam (.var 0))) :
    (cell source object saved pos neg).isSome ↔ pos ≠ [] ∧ neg ≠ [] := by
  constructor
  · intro found
    constructor
    · rintro rfl
      simp [cell,readGroups,guard] at found
      cases found
    · rintro rfl
      simp [cell,readGroups,guard] at found
      cases found
  · rintro ⟨hp,hn⟩
    obtain ⟨ws,seen,_⟩ := cell_spec (saved := saved) identity hp hn
    simp [seen]

end S8S10.PortOrigin.IdentityGroupObservation
