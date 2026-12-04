import S8S10.CompilerForkOrigins

namespace S8S10.Compiler.CompiledForks

open BinderUsePartition
open PortOrigin.Source (Addr subtermAt)

/-- Paths in the two branches are relative to the binder's body. The
    producer is located by its absolute lambda address in the full term. -/
structure Origin where
  owner : Addr
  body : Term
  sites : List (Addr × Endpoint)
  left : Tree (Addr × Endpoint)
  right : Tree (Addr × Endpoint)

private def Origin.under (edge : Branch) (d : Origin) := { d with owner := edge :: d.owner }

/-- Recover the owner without an input source address. At an application
    the intermediate function builder separates the two compilation stages. -/
def lookup (A : Placement) (id : Nat) (path : Addr) (sink : Endpoint) (s : Builder) : Term → Option Origin
  | .var _ => none
  | .lam b =>
    let start := (s.cell .lam).link sink (.port s.next 0)
    let body := (emit A (path ++ [.body]) (.port s.next 2) start b).1
    let out := (emit A path sink s (.lam b)).1
    if (id,.dupNeg) ∈ allocated body out then
      let sites := useLocations A (path ++ [.body]) (.port s.next 2) start 0 b
      ((layout body.next sites).find id).map fun (l,r) => ⟨[],b,sites,l,r⟩
    else (lookup A id (path ++ [.body]) (.port s.next 2) start b).map (Origin.under .body)
  | .app f a =>
    let active := A path
    let start := (s.cell (if active then .app else .lapp)).link sink (.port s.next (if active then 2 else 0))
    let fn := Endpoint.port s.next (if active then 0 else 2)
    let body := (emit A (path ++ [.fn]) fn start f).1
    if (id,.dupNeg) ∈ body.nodes then (lookup A id (path ++ [.fn]) fn start f).map (Origin.under .fn)
    else (lookup A id (path ++ [.arg]) (.port s.next 1) body a).map (Origin.under .arg)

structure Valid (source : Term) (out : Builder) (id : Nat) (d : Origin) : Prop where
  lambda : subtermAt source d.owner = some (.lam d.body)
  uses : ∀ p, (∃ e, (p,e) ∈ d.sites) ↔ subtermAt d.body p = some (.var (p.count .body))
  split : PhysicalSplit Prod.snd out d.sites id d.left d.right
  separate : ∀ p ∈ d.left.uses.map Prod.fst, p ∉ d.right.uses.map Prod.fst
  bound : ∀ p ∈ (d.left.uses ++ d.right.uses).map Prod.fst,
    subtermAt d.body p = some (.var (p.count .body))

/-- Use the ordinary source resolver on the complete source, including
    all the outer binders surrounding the recovered lambda. -/
theorem Valid.absolute_binder {id : Nat} (h : Valid t s id d)
    (use : p ∈ (d.left.uses ++ d.right.uses).map Prod.fst) :
    PortOrigin.Source.binderAt t (d.owner ++ .body :: p) = some d.owner :=
  PortOrigin.Source.binderAt_of_body_index h.lambda (h.bound p use)

structure Extends (s t : Builder) : Prop where
  nodes : ∀ {n}, n ∈ s.nodes → n ∈ t.nodes
  wires : ∀ {w}, w ∈ s.wires → w ∈ t.wires

private theorem Extends.refl (s : Builder) : Extends s s := ⟨id,id⟩
private theorem Extends.trans (a : Extends s t) (b : Extends t u) : Extends s u :=
  ⟨fun h => b.nodes (a.nodes h),fun h => b.wires (a.wires h)⟩

private theorem start_extends (s : Builder) (a : Tag) (p q : Endpoint) : Extends s ((s.cell a).link p q) :=
  ⟨fun h => List.mem_cons_of_mem _ h,fun h => List.mem_cons_of_mem _ h⟩

theorem bind_extends (s : Builder) (src : Endpoint) (uses : List Endpoint) : Extends s (bindTree s src uses) := by
  obtain ⟨_,ns,ws⟩ := build_layout (id : Endpoint → Endpoint) s src uses
  simp only [List.map_id] at ns ws
  exact ⟨fun h => ns ▸ List.mem_append_right _ h,fun h => ws ▸ List.mem_append_right _ h⟩

theorem emit_extends (A : Placement) (path : Addr) (sink : Endpoint) (s : Builder) (t : Term) :
    Extends s (emit A path sink s t).1 := by
  induction t generalizing path sink s with
  | var => exact .refl _
  | lam b ih => exact ((start_extends ..).trans (ih ..)).trans (bind_extends ..)
  | app f a hf ha => exact ((start_extends ..).trans (hf ..)).trans (ha ..)

private theorem Child.persist (h : BinderUsePartition.Child socket s xs e) (ext : Extends s t) :
    BinderUsePartition.Child socket t xs e := by
  cases h with
  | sink => exact .sink _
  | fork _ many live => exact .fork _ many (ext.nodes live)

private theorem Valid.persist {id : Nat} (h : Valid term s id d) (ext : Extends s t) : Valid term t id d :=
  { h with split := { h.split with present := ext.nodes h.split.present,
                                   leftWire := ext.wires h.split.leftWire,
                                   rightWire := ext.wires h.split.rightWire,
                                   leftChild := Child.persist h.split.leftChild ext,
                                   rightChild := Child.persist h.split.rightChild ext } }

private theorem Valid.under {id : Nat} (h : Valid t s id d)
    (step : subtermAt u (edge :: d.owner) = subtermAt t d.owner) :
    Valid u s id (d.under edge) := { h with lambda := step.trans h.lambda }

private theorem bind_nodes (s : Builder) (src : Endpoint) (uses : List Endpoint) :
    let t := bindTree s src uses
    t.nodes = allocated s t ++ s.nodes := by
  have h := (build_layout (id : Endpoint → Endpoint) s src uses).2.1
  have e := allocated_eq (id : Endpoint → Endpoint) s src uses
  simp only [List.map_id] at h e
  dsimp only
  rw [e]
  exact h

/-- A successful membership query for a new native DUP− recovers the
    lambda and its two source-use intervals in the very same compilation. -/
theorem lookup_of_mem (A : Placement) (id : Nat) (t : Term) (path : Addr) (sink : Endpoint)
    (s : Builder) (fresh : (id,.dupNeg) ∉ s.nodes) (live : (id,.dupNeg) ∈ (emit A path sink s t).1.nodes) :
    ∃ d, lookup A id path sink s t = some d ∧ Valid t (emit A path sink s t).1 id d := by
  induction t generalizing path sink s with
  | var => exact False.elim (fresh live)
  | lam b ih =>
    let start := (s.cell .lam).link sink (.port s.next 0)
    let input := emit A (path ++ [.body]) (.port s.next 2) start b
    let out := bindTree input.1 (.port s.next 1) (binderSinks input.2)
    let sites := useLocations A (path ++ [.body]) (.port s.next 2) start 0 b
    by_cases born : (id,.dupNeg) ∈ allocated input.1 out
    · obtain ⟨l,r,hit,physical,apart,vars⟩ := lambda_fork A path sink s b id born
      refine ⟨⟨[],b,sites,l,r⟩,?_,rfl,?_,physical,apart,vars⟩
      · unfold lookup
        dsimp only
        split
        · rw [hit]; rfl
        · contradiction
      · intro p; simpa using location_iff b A (path ++ [.body]) (.port s.next 2) start 0 p
    · change (id,.dupNeg) ∈ out.nodes at live
      have partition : out.nodes = allocated input.1 out ++ input.1.nodes := bind_nodes ..
      rw [partition] at live
      have older := (List.mem_append.mp live).resolve_left born
      have prior : (id,.dupNeg) ∉ start.nodes := by simpa [start,Builder.cell,Builder.link] using fresh
      obtain ⟨d,hit,valid⟩ := ih (path ++ [.body]) (.port s.next 2) start prior older
      refine ⟨d.under .body,?_,(valid.persist (bind_extends ..)).under rfl⟩
      unfold lookup
      dsimp only
      split
      · contradiction
      · rw [hit]; rfl
  | app f a hf ha =>
    let active := A path
    let tag : Tag := if active then .app else .lapp
    let start := (s.cell tag).link sink (.port s.next (if active then 2 else 0))
    let fn := Endpoint.port s.next (if active then 0 else 2)
    let body := (emit A (path ++ [.fn]) fn start f).1
    by_cases left : (id,.dupNeg) ∈ body.nodes
    · have prior : (id,.dupNeg) ∉ start.nodes := by
        cases eq : active <;> simpa [start,tag,eq,Builder.cell,Builder.link] using fresh
      obtain ⟨d,hit,valid⟩ := hf (path ++ [.fn]) fn start prior left
      refine ⟨d.under .fn,?_,(valid.persist (emit_extends ..)).under rfl⟩
      unfold lookup
      dsimp only
      rw [if_pos left,hit]
      rfl
    · obtain ⟨d,hit,valid⟩ := ha (path ++ [.arg]) (.port s.next 1) body left live
      refine ⟨d.under .arg,?_,valid.under rfl⟩
      unfold lookup
      dsimp only
      rw [if_neg left,hit]
      rfl

def rootLookup (A : Placement) (t : Term) (id : Nat) :=
  lookup A id [] (.port 0 0) ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ t

/-- Builder order has been reversed here. Both physical wires and the child
    nodes in the certificate belong to the public net returned by compileRoot.
    The term can be open, and the APP/LAPP placement is arbitrary. -/
theorem compileRoot_fork (A : Placement) (t : Term) (id : Nat)
    (live : (id,.dupNeg) ∈ (compileRoot A t).nodes) :
    let g := compileRoot A t
    ∃ d, rootLookup A t id = some d ∧ Valid t ⟨g.nextId,g.nodes,g.wires⟩ id d := by
  obtain ⟨d,hit,valid⟩ := lookup_of_mem A id t [] (.port 0 0) ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
    (by simp) (List.mem_reverse.mp live)
  exact ⟨d,hit,valid.persist ⟨fun h => List.mem_reverse.mpr h,fun h => List.mem_reverse.mpr h⟩⟩

private theorem lookup_live (A : Placement) (id : Nat) (t : Term) (path : Addr)
    (sink : Endpoint) (s : Builder) (hit : lookup A id path sink s t = some d) :
    (id,.dupNeg) ∈ (emit A path sink s t).1.nodes := by
  induction t generalizing path sink s d with
  | var => cases hit
  | lam b ih =>
    let start := (s.cell .lam).link sink (.port s.next 0)
    let body := emit A (path ++ [.body]) (.port s.next 2) start b
    let out := bindTree body.1 (.port s.next 1) (binderSinks body.2)
    have partition : out.nodes = allocated body.1 out ++ body.1.nodes := bind_nodes ..
    change (id,.dupNeg) ∈ out.nodes
    rw [partition]
    dsimp only [lookup] at hit
    split at hit
    next born => exact List.mem_append_left _ born
    next =>
      obtain ⟨_,sub,_⟩ := Option.map_eq_some_iff.mp hit
      exact List.mem_append_right _ (ih _ _ _ sub)
  | app f a hf ha =>
    let strict := A path
    let start := (s.cell (if strict then .app else .lapp)).link sink (.port s.next (if strict then 2 else 0))
    let fn := Endpoint.port s.next (if strict then 0 else 2)
    let body := (emit A (path ++ [.fn]) fn start f).1
    change (if (id,.dupNeg) ∈ body.nodes then (lookup A id (path ++ [.fn]) fn start f).map (Origin.under .fn)
      else (lookup A id (path ++ [.arg]) (.port s.next 1) body a).map (Origin.under .arg)) = some d at hit
    by_cases live : (id,.dupNeg) ∈ body.nodes
    · exact (emit_extends A (path ++ [.arg]) (.port s.next 1) body a).nodes live
    · rw [if_neg live] at hit
      obtain ⟨_,sub,_⟩ := Option.map_eq_some_iff.mp hit
      exact ha _ _ _ sub

/-- Exactly the physical DUP− identifiers in the final compilation return
    provenance. The value is uniquely determined by the executable lookup. -/
theorem rootLookup_domain (A : Placement) (t : Term) (id : Nat) :
    (rootLookup A t id).isSome ↔ (id,.dupNeg) ∈ (compileRoot A t).nodes := by
  constructor
  · intro h
    obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp h
    exact List.mem_reverse.mpr (lookup_live A id t [] _ _ hit)
  · intro live
    obtain ⟨d,hit,_⟩ := compileRoot_fork A t id live
    exact Option.isSome_iff_exists.mpr ⟨d,hit⟩

end S8S10.Compiler.CompiledForks
