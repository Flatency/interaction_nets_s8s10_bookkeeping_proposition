import S8S10.CompilerWellFormed
import S8S10.PortOriginSource

namespace S8S10.Compiler

open PortOrigin.Source (Addr subtermAt)

private def under (b : Branch) (xs : List (Addr × Endpoint)) :=
  xs.map fun (p,e) => (b :: p,e)

/-- Relative variable paths and their concrete negative sockets, in the order
    used by the compiler. Under a nested lambda the tracked index increases. -/
def useLocations (A : Placement) (path : Addr) (sink : Endpoint) (s : Builder)
    (index : Nat) : Term → List (Addr × Endpoint)
  | .var k => if k = index then [([],sink)] else []
  | .lam b =>
    let s' := (s.cell .lam).link sink (.port s.next 0)
    under .body (useLocations A (path ++ [.body]) (.port s.next 2) s' (index+1) b)
  | .app f a =>
    let strict := A path
    let s' := (s.cell (if strict then .app else .lapp)).link sink (.port s.next (if strict then 2 else 0))
    let fn := Endpoint.port s.next (if strict then 0 else 2)
    let afterFn := (emit A (path ++ [.fn]) fn s' f).1
    under .fn (useLocations A (path ++ [.fn]) fn s' index f) ++
      under .arg (useLocations A (path ++ [.arg]) (.port s.next 1) afterFn index a)

private def sinksAt (uses : Uses) (index : Nat) :=
  uses.filterMap fun (k,e) => if k = index then some e else none

private theorem sinks_outer (uses : Uses) (i : Nat) :
    sinksAt (outerUses uses) i = sinksAt uses (i+1) := by
  induction uses with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨k,e⟩ := head
    cases k <;> simp [sinksAt,outerUses,List.filterMap_cons] at ih ⊢ <;> simp [ih]

private theorem under_sinks (b : Branch) (xs : List (Addr × Endpoint)) :
    (under b xs).map Prod.snd = xs.map Prod.snd := by
  simp [under,List.map_map,Function.comp_def]

private theorem location_sinks (t : Term) (A path sink s i) :
    (useLocations A path sink s i t).map Prod.snd = sinksAt (emit A path sink s t).2 i := by
  induction t generalizing path sink s i with
  | var k => by_cases h : k = i <;> simp [useLocations,emit,sinksAt,h]
  | lam b ih => simpa only [useLocations,emit,under_sinks,sinks_outer] using ih _ _ _ (i+1)
  | app f a hf ha =>
    simp only [useLocations,emit,List.map_append,under_sinks,hf,ha,sinksAt,List.filterMap_append]

/-- The complete ordered list passed to the actual binder tree has a source
    occurrence at every position, for any open body and either APP geometry. -/
theorem binder_locations (b : Term) (A path sink s) :
    (useLocations A path sink s 0 b).map Prod.snd = binderSinks (emit A path sink s b).2 := by
  rw [location_sinks]
  generalize (emit A path sink s b).2 = uses
  unfold sinksAt binderSinks
  congr 1
  funext x
  obtain ⟨k,e⟩ := x
  cases k <;> rfl

private theorem has_under (b : Branch) (p : Addr) (xs : List (Addr × Endpoint)) :
    (∃ e, (p,e) ∈ under b xs) ↔ ∃ q, p = b :: q ∧ ∃ e, (q,e) ∈ xs := by
  constructor
  · rintro ⟨e,mem⟩
    obtain ⟨⟨q,u⟩,inside,eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨q,rfl,_,inside⟩
  · rintro ⟨q,rfl,e,mem⟩
    exact ⟨e,List.mem_map.mpr ⟨(q,e),mem,rfl⟩⟩

/-- The source-side characterization is independent of the layout. At a path
    crossing k inner lambdas, de Bruijn index i+k refers to the tracked binder. -/
theorem location_iff (t : Term) (A path sink s i) (p : Addr) :
    (∃ e, (p,e) ∈ useLocations A path sink s i t) ↔
      subtermAt t p = some (.var (i + p.count .body)) := by
  induction t generalizing path sink s i p with
  | var k =>
    cases p with
    | nil => by_cases eq : k = i <;> simp [useLocations,subtermAt,eq]
    | cons b q => cases b <;> by_cases eq : k = i <;> simp [useLocations,subtermAt,eq]
  | lam b ih =>
    simp only [useLocations,has_under]
    cases p with
    | nil => simp [subtermAt]
    | cons edge q =>
      cases edge <;> simp [subtermAt,ih,Nat.add_comm,Nat.add_left_comm]
  | app f a hf ha =>
    simp only [useLocations,List.mem_append,exists_or,has_under]
    cases p with
    | nil => simp [subtermAt]
    | cons edge q => cases edge <;> simp [subtermAt,hf,ha]

private theorem under_paths (b : Branch) (xs : List (Addr × Endpoint)) :
    (under b xs).map Prod.fst = (xs.map Prod.fst).map (List.cons b) := by
  simp [under,List.map_map,Function.comp_def]

theorem location_paths_nodup (t : Term) (A path sink s i) :
    ((useLocations A path sink s i t).map Prod.fst).Nodup := by
  have addBranch (b : Branch) {ps : List Addr} (h : ps.Nodup) :
      (ps.map (List.cons b)).Nodup := h.map _ (fun _ _ ne eq => ne (List.cons.inj eq).2)
  induction t generalizing path sink s i with
  | var k => by_cases eq : k = i <;> simp [useLocations,eq]
  | lam b ih => simp only [useLocations,under_paths]; exact addBranch .body (ih ..)
  | app f a hf ha =>
    simp only [useLocations,List.map_append,under_paths,List.nodup_append]
    refine ⟨addBranch .fn (hf ..),addBranch .arg (ha ..),?_⟩
    intro p hp q hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
    simp

def lexicalSites (i : Nat) : Term → List Addr
  | .var j => if j = i then [[]] else []
  | .lam b => (lexicalSites (i+1) b).map (List.cons .body)
  | .app f a => (lexicalSites i f).map (List.cons .fn) ++ (lexicalSites i a).map (List.cons .arg)

theorem location_paths (b : Term) (A path sink s i) :
    (useLocations A path sink s i b).map Prod.fst = lexicalSites i b := by
  induction b generalizing path sink s i with
  | var k => by_cases eq : k = i <;> simp [useLocations,lexicalSites,eq]
  | lam b ih => simp only [useLocations,under_paths,lexicalSites,ih]
  | app f a hf ha => simp only [useLocations,List.map_append,under_paths,lexicalSites,hf,ha]

end S8S10.Compiler
