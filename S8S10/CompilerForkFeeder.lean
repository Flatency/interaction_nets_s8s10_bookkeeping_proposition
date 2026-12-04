import S8S10.BinderForkIncoming
import S8S10.CompiledForks

namespace S8S10.Compiler.CompilerForkFeeder

open BinderUsePartition
open CompiledForks (Origin Extends)
open BinderForkIncoming (branch)
open PortOrigin.Source (Addr)

private def under (e : Branch) (d : Origin) : Origin := { d with owner := e :: d.owner }

private theorem old (s : Builder) (tag : Tag) (x y : Endpoint) : Extends s ((s.cell tag).link x y) :=
  ⟨fun h => List.mem_cons_of_mem _ h, fun h => List.mem_cons_of_mem _ h⟩

private theorem suffix (A : Placement) (path : Addr) (sink : Endpoint) (s : Builder) (t : Term) :
    s.nodes <:+ (emit A path sink s t).1.nodes := by
  induction t generalizing path sink s with
  | var => exact List.suffix_refl _
  | lam b ih =>
    let init := (s.cell .lam).link sink (.port s.next 0)
    let result := emit A (path ++ [.body]) (.port s.next 2) init b
    have x : s.nodes <:+ init.nodes := ⟨[_],rfl⟩
    have y := ih (path ++ [.body]) (.port s.next 2) init
    have z := (build_layout (id : Endpoint → Endpoint) result.1 (.port s.next 1) (binderSinks result.2)).2.1
    simp only [List.map_id] at z
    exact (x.trans y).trans ⟨_,z.symm⟩
  | app f a hf ha =>
    exact (List.IsSuffix.trans (l₂ := ((s.cell _).link sink _).nodes) ⟨[_],rfl⟩ (hf _ _ _)).trans (ha _ _ _)

inductive Feeds (look : Nat → Option Origin) (before after : Builder) (cid : Nat) (c : Origin) : Prop where
  | lam (lid : Nat) (decl : (lid,.lam) ∈ after.nodes) (wire : (.port lid 1,.port cid 0) ∈ after.wires)
      (all : c.sites = c.left.uses ++ c.right.uses)
  | fork (pid : Nat) (p : Origin) (side : Bool) (hit : look pid = some p)
      (fresh : (pid,.dupNeg) ∉ before.nodes) (decl : (pid,.dupNeg) ∈ after.nodes)
      (wire : (.port pid (if side then 2 else 1),.port cid 0) ∈ after.wires)
      (owner : p.owner = c.owner) (subtree : branch p.left p.right side = .fork cid c.left c.right)

private theorem lift {L L' : Nat → Option Origin} {s a b out : Builder} {cid : Nat} {c : Origin}
    (h : Feeds L a b cid c) (e : Branch) (prior : Extends s a) (later : Extends b out)
    (project : ∀ n p, (n,.dupNeg) ∉ a.nodes → (n,.dupNeg) ∈ b.nodes → L n = some p →
      L' n = some (under e p)) : Feeds L' s out cid (under e c) := by
  cases h with
  | lam n tag w all => exact .lam n (later.nodes tag) (later.wires w) all
  | fork n p j hit fresh live w owner shape =>
    exact .fork n _ j (project _ _ fresh live hit) (fun x => fresh (prior.nodes x))
      (later.nodes live) (later.wires w) (congrArg (List.cons e) owner) shape

/-- Locate the actual socket feeding a compiled negative fan. In the fork case both
    descriptors originate in the same invocation of the binder-tree builder. -/
theorem feeding (A : Placement) (t : Term) (path : Addr) (sink : Endpoint) (s : Builder) {cid : Nat}
    (nd : (emit A path sink s t).1.nodes.Nodup) (hit : CompiledForks.lookup A cid path sink s t = some c) :
    Feeds (fun n => CompiledForks.lookup A n path sink s t) s (emit A path sink s t).1 cid c := by
  induction t generalizing path sink s c with
  | var => cases hit
  | lam b ih =>
    let init := (s.cell .lam).link sink (.port s.next 0)
    let input := emit A (path ++ [.body]) (.port s.next 2) init b
    let sites := useLocations A (path ++ [.body]) (.port s.next 2) init 0 b
    let tree := layout input.1.next sites
    let out := (emit A path sink s (.lam b)).1
    let localOrigin (z : Tree (Addr × Endpoint) × Tree (Addr × Endpoint)) : Origin :=
      ⟨[],b,sites,z.1,z.2⟩
    have built : bindTree input.1 (.port s.next 1) (sites.map Prod.snd) = out := by
      rw [show sites.map Prod.snd = binderSinks input.2 from binder_locations ..]; rfl
    have alloc : allocated input.1 out = tree.nodes := built ▸ allocated_eq Prod.snd input.1 (.port s.next 1) sites
    obtain ⟨_,ns,ws⟩ := build_layout Prod.snd input.1 (.port s.next 1) sites
    rw [built] at ns ws
    change out.nodes.Nodup at nd
    obtain ⟨tnd,bnd,apart⟩ := List.nodup_append.mp (ns ▸ nd)
    have older := CompiledForks.emit_extends A (path ++ [.body]) (.port s.next 2) init b
    have newer : Extends input.1 out := CompiledForks.bind_extends .. 
    have test (n : Nat) : CompiledForks.lookup A n path sink s (.lam b) =
        if (n,.dupNeg) ∈ tree.nodes then (tree.find n).map localOrigin
        else (CompiledForks.lookup A n (path ++ [.body]) (.port s.next 2) init b).map (under .body) := by
      rw [← alloc]; rfl
    rw [test] at hit
    split at hit
    · obtain ⟨⟨l,r⟩,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      rcases BinderForkIncoming.incoming (BinderForkIncoming.found found) Prod.snd (.port s.next 1) with
        ⟨root,w⟩ | ⟨pid,pl,pr,side,sub,shape,w⟩
      · refine .lam s.next (newer.nodes (older.nodes (List.mem_cons_self ..))) (ws ▸ List.mem_append_left _ w) ?_
        have order : tree.uses = sites := (layout_spec ..).1
        rw [root] at order; exact order.symm
      · have live := BinderForkIncoming.node sub
        refine .fork pid (localOrigin (pl,pr)) side ?_ ?_ (ns ▸ List.mem_append_left _ live)
          (ws ▸ List.mem_append_left _ w) rfl shape
        · rw [test,if_pos live,BinderForkIncoming.lookup tnd sub]; rfl
        · exact fun mem => apart _ live _ (older.nodes ((old ..).nodes mem)) rfl
    · obtain ⟨c,sub,rfl⟩ := Option.map_eq_some_iff.mp hit
      apply lift (ih _ _ _ bnd sub) .body (old ..) newer
      intro n p _ live ok
      rw [test,if_neg (fun mem => apart _ mem _ live rfl),ok]; rfl
  | app f a hf ha =>
    let active := A path
    let init := (s.cell (if active then .app else .lapp)).link sink (.port s.next (if active then 2 else 0))
    let fn := Endpoint.port s.next (if active then 0 else 2)
    let body := (emit A (path ++ [.fn]) fn init f).1
    let out := (emit A path sink s (.app f a)).1
    have test (n : Nat) : CompiledForks.lookup A n path sink s (.app f a) =
        if (n,.dupNeg) ∈ body.nodes then (CompiledForks.lookup A n (path ++ [.fn]) fn init f).map (under .fn)
        else (CompiledForks.lookup A n (path ++ [.arg]) (.port s.next 1) body a).map (under .arg) := rfl
    rw [test] at hit
    split at hit
    · obtain ⟨c,sub,rfl⟩ := Option.map_eq_some_iff.mp hit
      have bnd := (suffix A (path ++ [.arg]) (.port s.next 1) body a).sublist.nodup nd
      apply lift (hf _ _ _ bnd sub) .fn (old ..) (CompiledForks.emit_extends ..)
      intro n p _ live ok
      rw [test,if_pos live,ok]; rfl
    · obtain ⟨c,sub,rfl⟩ := Option.map_eq_some_iff.mp hit
      have ext := CompiledForks.emit_extends A (path ++ [.fn]) fn init f
      apply lift (ha _ _ _ nd sub) .arg ⟨fun h => ext.nodes ((old ..).nodes h),fun h => ext.wires ((old ..).wires h)⟩ ⟨id,id⟩
      intro n p fresh _ ok
      rw [test,if_neg fresh,ok]; rfl

end S8S10.Compiler.CompilerForkFeeder
