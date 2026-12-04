import S8S10.SourceForkRequests

namespace S8S10.Compiler.CompiledForks

open PortOrigin.Source (Addr subtermAt)
open PortOrigin.GroupedRequestMachine (absoluteUses)

variable {id : Nat}

private theorem ordered (t : Term) {d : Origin} (hit : lookup A id path sink s t = some d) :
    d.sites.map Prod.fst = lexicalSites 0 d.body := by
  induction t generalizing path sink s d with
  | var => contradiction
  | lam b ih =>
    simp only [lookup] at hit
    split at hit
    · obtain ⟨⟨l,r⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact location_paths ..
    · obtain ⟨child,h,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ih (d := child) h
  | app f a hf ha =>
    simp only [lookup] at hit
    cases mode : A path <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at hit <;>
      split at hit <;> obtain ⟨child,h,rfl⟩ := Option.map_eq_some_iff.mp hit <;>
      first | exact hf (d := child) h | exact ha (d := child) h

private def previous (key : Addr) : Option Addr → List Addr → Option Addr
  | _,[] => none
  | prev,x::xs => if x = key then prev else previous key (some x) xs

private theorem adjacent (distinct : (pre ++ l :: r :: tail).Nodup) :
    previous r older (pre ++ l :: r :: tail) = some l := by
  induction pre generalizing older with
  | nil =>
    have ne : l ≠ r := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ List.mem_cons_self)
    simp [previous,ne]
  | cons x pre ih =>
    obtain ⟨away,rest⟩ := List.nodup_cons.mp distinct
    have ne : x ≠ r := fun eq => away (eq ▸ List.mem_append_right _ (.tail _ List.mem_cons_self))
    simpa [previous,ne] using ih (older := some x) rest

/-- For a binary split with one original use on each arm, its divider is
    the right use. Recover the left use from the ordered lambda syntax. -/
def predecessor (t : Term) (owner divider : Addr) : Option Addr := do
  let some (.lam body) := subtermAt t owner | none
  previous divider none ((lexicalSites 0 body).map fun p => owner ++ .body :: p)

theorem predecessor_of_singletons {d : Origin} (hit : rootLookup A t id = some d)
    (ls : absoluteUses d false = [l]) (rs : absoluteUses d true = [r]) :
    predecessor t d.owner r = some l := by
  have mem := (rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,hit⟩)
  obtain ⟨_,other,v⟩ := compileRoot_fork A t id mem
  cases Option.some.inj (hit.symm.trans other)
  obtain ⟨pre,post,seq⟩ := v.split.interval
  let addr := fun (e : Addr × Endpoint) => d.owner ++ .body :: e.1
  have locations : (lexicalSites 0 d.body).map (fun p => d.owner ++ .body :: p) = d.sites.map addr := by
    rw [← ordered t hit,List.map_map]
    rfl
  have orderedUses : d.sites.map addr = pre.map addr ++ l :: r :: post.map addr := by
    have left : d.left.uses.map addr = [l] := ls
    have right : d.right.uses.map addr = [r] := rs
    simp [seq,List.map_append,left,right]
  have uniq : (lexicalSites 0 d.body).Nodup := by
    rw [← location_paths d.body A [] (.pin 0) (⟨0,[],[]⟩ : Builder) 0]
    exact location_paths_nodup ..
  have distinct : ((lexicalSites 0 d.body).map (fun p => d.owner ++ .body :: p)).Nodup :=
    uniq.map _ (by intro x y neq same; apply neq; simpa using same)
  rw [locations,orderedUses] at distinct
  simp only [predecessor,v.lambda]
  change previous r none _ = _
  rw [locations,orderedUses]
  exact adjacent distinct

end S8S10.Compiler.CompiledForks
