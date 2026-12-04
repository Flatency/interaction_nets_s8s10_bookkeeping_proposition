import S8S10.CompilerUseLocations
import S8S10.BinderUsePartition

namespace S8S10.Compiler
open BinderUsePartition

/-- Query any fork that the actual compiler allocates to wire this lambda.
    Its two outgoing wires carry disjoint sets of lexical variable paths.
    Both lists retain the concrete consumer socket for every occurrence. -/
theorem lambda_fork (A : Placement) (path : List Branch) (sink : Endpoint)
    (s : Builder) (b : Term) (id : Nat) :
    let start := (s.cell .lam).link sink (.port s.next 0)
    let body := (emit A (path ++ [.body]) (.port s.next 2) start b).1
    let sites := useLocations A (path ++ [.body]) (.port s.next 2) start 0 b
    let out := (emit A path sink s (.lam b)).1
    (id,.dupNeg) ∈ allocated body out →
      ∃ l r, (layout body.next sites).find id = some (l,r) ∧
        PhysicalSplit Prod.snd out sites id l r ∧
        (∀ p ∈ l.uses.map Prod.fst, p ∉ r.uses.map Prod.fst) ∧
        ∀ p ∈ (l.uses ++ r.uses).map Prod.fst,
          PortOrigin.Source.subtermAt b p = some (.var (p.count .body)) := by
  intro start body sites out born
  have projection : sites.map Prod.snd = binderSinks (emit A (path ++ [.body]) (.port s.next 2) start b).2 :=
    binder_locations ..
  have built : bindTree body (.port s.next 1) (sites.map Prod.snd) = out := by rw [projection]; rfl
  obtain ⟨l,r,hit,physical⟩ := fork_at Prod.snd body (.port s.next 1) sites id (built.symm ▸ born)
  rw [built] at physical
  refine ⟨l,r,hit,physical,physical.disjoint_by Prod.fst (location_paths_nodup ..),?_⟩
  obtain ⟨before,after,order⟩ := physical.interval
  intro p member
  obtain ⟨⟨q,e⟩,inner,rfl⟩ := List.mem_map.mp member
  have included : (q,e) ∈ sites := by
    rw [order]
    exact List.mem_append_left _ (List.mem_append_right before inner)
  simpa using (location_iff b A (path ++ [.body]) (.port s.next 2) start 0 q).mp ⟨e,included⟩

end S8S10.Compiler
