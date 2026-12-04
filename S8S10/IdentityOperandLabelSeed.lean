import S8S10.FrontCopyAddressMap

namespace S8S10.PortOrigin.IdentityOperandLabelSeed

open Compiler (Builder emit useLocations)
open Compiler.BinderUsePartition (Tree layout allocated)
open Compiler.CompiledForks (Origin lookup rootLookup)
open Source (Addr)

private def project (f : Nat → Nat) (leaf : α → β) : Tree α → Tree β
  | .erase n => .erase (f n)
  | .leaf x => .leaf (leaf x)
  | .fork n l r => .fork (f n) (project f leaf l) (project f leaf r)

private theorem proj_uses (t : Tree α) (f : Nat → Nat) (u : α → β) :
    (project f u t).uses = t.uses.map u := by
  induction t <;> simp_all [project,Tree.uses]

private theorem proj_nodes (t : Tree α) (f : Nat → Nat) (u : α → β) :
    (project f u t).nodes = t.nodes.map (fun (n,a) => (f n,a)) := by
  induction t <;> simp_all [project,Tree.nodes]

private theorem proj_balanced (t : Tree α) (f : Nat → Nat) (u : α → β) :
    (project f u t).Balanced ↔ t.Balanced := by
  induction t <;> simp_all [Tree.Balanced,project,proj_uses]

private theorem node_length {t : Tree α} (h : t.Balanced) :
    t.nodes.length = if t.uses.length = 0 then 1 else t.uses.length-1 := by
  induction t with
  | erase => rfl
  | leaf => rfl
  | fork n l r hl hr =>
    obtain ⟨ls,rs,_,lb,rb⟩ := h
    simp only [Tree.nodes,Tree.uses,List.length_append,List.length_cons,List.length_nil,hl lb,hr rb]
    split <;> split <;> split <;> omega

private def preorder (t : Tree α) := (t.nodes.map Prod.fst).reverse

private theorem fork_order (n) (l r : Tree α) :
    preorder (.fork n l r) = n :: (preorder l ++ preorder r) := by simp [preorder,Tree.nodes,List.reverse_append]

/-- Balanced use groups and preorder allocation IDs determine even nested
    forks. The proof recovers each split by taking its actual midpoint. -/
private theorem determined (s : Tree α) {t : Tree α} (hs : s.Balanced) (ht : t.Balanced)
    (uses : s.uses = t.uses) (order : preorder s = preorder t) : s = t := by
  induction s generalizing t with
  | erase n =>
    cases t with
    | erase m => exact congrArg Tree.erase (List.singleton_inj.mp order)
    | leaf => cases uses
    | fork m p q =>
      have c := congrArg List.length uses
      have h := ht.1; simp [Tree.uses] at c; omega
  | leaf x =>
    cases t with
    | erase => cases uses
    | leaf y => exact congrArg Tree.leaf (List.singleton_inj.mp uses)
    | fork m p q =>
      have c := congrArg List.length uses
      have h := ht.1; have o := ht.2.1; simp [Tree.uses] at c; omega
  | fork n l r lh rh =>
    cases t with
    | erase m =>
      have c := congrArg List.length uses
      have h := hs.1; simp only [Tree.uses,List.length_append,List.length_nil] at c; omega
    | leaf y =>
      have c := congrArg List.length uses
      have h := hs.1; have o := hs.2.1; simp [Tree.uses] at c; omega
    | fork m p q =>
      have sizes := congrArg List.length uses
      simp only [Tree.uses,List.length_append] at sizes
      have counts : l.uses.length = p.uses.length := hs.2.2.1.trans (sizes ▸ ht.2.2.1.symm)
      obtain ⟨vl,vr⟩ := List.append_inj uses counts
      rw [fork_order,fork_order] at order
      obtain ⟨rfl,joined⟩ := List.cons.inj order
      have length : (preorder l).length = (preorder p).length := by
        simp only [preorder,List.length_reverse,List.length_map,node_length hs.2.2.2.1,node_length ht.2.2.2.1,counts]
      obtain ⟨ol,orr⟩ := List.append_inj joined length
      rw [lh hs.2.2.2.1 ht.2.2.2.1 vl ol,rh hs.2.2.2.2 ht.2.2.2.2 vr orr]

private theorem map_range (start length : Nat) :
    (List.range' start length).map (fun n => n+2) = List.range' (start+2) length := by
  induction length generalizing start with
  | zero => rfl
  | succ n ih => simp only [List.range'_succ,List.map_cons,ih]

private theorem layout_relocate (start : Nat) (x y : List (Addr × Endpoint)) (sites : x.map Prod.fst = y.map Prod.fst) :
    project (fun n => n+2) Prod.fst (layout start x) = project id Prod.fst (layout (start+2) y) := by
  let l := layout start x
  let r := layout (start+2) y
  have h := Compiler.BinderUsePartition.layout_spec start x
  have k := Compiler.BinderUsePartition.layout_spec (start+2) y
  have count : l.uses.length = r.uses.length := by
    simpa only [l,r,h.1,k.1,List.length_map] using congrArg List.length sites
  apply determined
  · exact (proj_balanced ..).mpr h.2.1
  · exact (proj_balanced ..).mpr k.2.1
  · simpa only [proj_uses,h.1,k.1] using sites
  · have same : l.nodes.length = r.nodes.length := by rw [node_length h.2.1,node_length k.2.1,count]
    have seq : (l.nodes.map Prod.fst).reverse.map (fun n => n+2) = (r.nodes.map Prod.fst).reverse := by
      rw [h.2.2,k.2.2,map_range,same]
    simpa [preorder,proj_nodes,List.map_map,List.map_reverse,Function.comp_def,l,r] using seq

private theorem project_find (f : Nat → Nat) (inj : Function.Injective f) (u : α → β) (t : Tree α) (i : Nat) :
    (project f u t).find (f i) = (t.find i).map (fun (l,r) => (project f u l,project f u r)) := by
  induction t with
  | erase | leaf => rfl
  | fork n l r hl hr =>
    simp only [project,Tree.find,show (f n = f i) = (n = i) from propext ⟨fun e => inj e,congrArg f⟩]
    by_cases h : n = i
    · simp [h]
    · simp only [h,if_false,hl,hr]
      cases l.find i <;> rfl

structure ForkPartition where
  owner : Addr
  left : List Addr
  right : List Addr

def partition (o : Origin) : ForkPartition :=
  ⟨o.owner,o.left.uses.map Prod.fst,o.right.uses.map Prod.fst⟩

private def arms (l r : Tree (Addr × Endpoint)) : ForkPartition :=
  ⟨[],l.uses.map Prod.fst,r.uses.map Prod.fst⟩

private theorem layout_facts {sites slots : List (Addr × Endpoint)} (start : Nat)
    (names : sites.map Prod.fst = slots.map Prod.fst) :
    let l := layout start sites
    let r := layout (start+2) slots
    r.nodes.length = l.nodes.length ∧
    (∀ i, (i+2,Tag.dupNeg) ∈ r.nodes ↔ (i,.dupNeg) ∈ l.nodes) ∧
    ∀ i, (r.find (i+2)).map (fun (x,y) => arms x y) = (l.find i).map (fun (x,y) => arms x y) := by
  intro l r
  have rel := layout_relocate start sites slots names
  have nodes := congrArg Tree.nodes rel
  simp only [proj_nodes] at nodes
  change l.nodes.map (fun (n,a) => (n+2,a)) = r.nodes.map id at nodes
  rw [List.map_id] at nodes
  refine ⟨by rw [← nodes,List.length_map],?_,?_⟩
  · intro i
    rw [← nodes]
    constructor
    · intro m
      obtain ⟨⟨n,a⟩,yes,eq⟩ := List.mem_map.mp m
      obtain ⟨ei,rfl⟩ := Prod.mk.inj eq
      exact Nat.add_right_cancel ei ▸ yes
    · intro m; exact List.mem_map.mpr ⟨_,m,rfl⟩
  · intro i
    let see := fun (p : Tree Addr × Tree Addr) => (⟨[],p.1.uses,p.2.uses⟩ : ForkPartition)
    have pair := congrArg (fun z : Tree Addr => (z.find (i+2)).map see) rel
    have add : Function.Injective (fun n : Nat => n+2) := fun _ _ h => Nat.add_right_cancel h
    change ((project _ _ l).find (i+2)).map see = ((project _ _ r).find (id (i+2))).map see at pair
    rw [project_find _ add,project_find id (fun _ _ h => h) Prod.fst r (i+2)] at pair
    simpa [see,arms,Option.map_map,Function.comp_def,proj_uses] using pair.symm

private structure Builders (x y : Builder) : Prop where
  next : y.next = x.next+2
  dup : ∀ i, (i+2,Tag.dupNeg) ∈ y.nodes ↔ (i,Tag.dupNeg) ∈ x.nodes

private theorem Builders.enter (rel : Builders x y) (ta tb : Tag) (left : ta ≠ .dupNeg) (right : tb ≠ .dupNeg)
    (u v p q) : Builders ((x.cell ta).link u v) ((y.cell tb).link p q) := by
  refine ⟨by change y.next+1 = x.next+1+2; rw [rel.next],?_⟩
  intro i
  simp [Builder.cell,Builder.link,left.symm,right.symm,rel.dup]

private structure Same (t : Term) (A B : Placement) (p q : Addr) (s v : Endpoint) (x y : Builder) : Prop where
  out : Builders (emit A p s x t).1 (emit B q v y t).1
  origins : ∀ i, (lookup B (i+2) q v y t).map partition = (lookup A i p s x t).map partition

def ForkPartition.under (edge : Branch) (z : ForkPartition) : ForkPartition := { z with owner := edge :: z.owner }

private theorem under_eq (k : Branch) {u v : Option Origin} (h : u.map partition = v.map partition) :
    (u.map (fun z => { z with owner := k :: z.owner })).map partition =
      (v.map (fun z => { z with owner := k :: z.owner })).map partition := by
  simpa only [Option.map_map] using congrArg (Option.map (ForkPartition.under k)) h

private theorem relative (t : Term) (A B : Placement) (p q : Addr) (s v : Endpoint) (x y : Builder) (rel : Builders x y) :
    Same t A B p q s v x y := by
  induction t generalizing p q s v x y with
  | var => exact ⟨rel,fun _ => rfl⟩
  | app fn arg hf ha =>
    let ta := if A p then Tag.app else .lapp
    let tb := if B q then Tag.app else .lapp
    have start := rel.enter ta tb (by simp [ta]; split <;> decide) (by simp [tb]; split <;> decide)
      s (.port x.next (if A p then 2 else 0)) v (.port y.next (if B q then 2 else 0))
    have fx := hf (p++[.fn]) (q++[.fn]) (.port x.next (if A p then 0 else 2))
      (.port y.next (if B q then 0 else 2)) _ _ start
    have ax := ha (p++[.arg]) (q++[.arg]) (.port x.next 1) (.port y.next 1) _ _ fx.out
    refine ⟨ax.out,?_⟩
    intro i
    simp only [lookup]
    by_cases old : (i,Tag.dupNeg) ∈ (emit A (p++[.fn]) (.port x.next (if A p then 0 else 2))
        ((x.cell ta).link s (.port x.next (if A p then 2 else 0))) fn).1.nodes
    · rw [if_pos ((fx.out.dup i).mpr old),if_pos old]
      exact under_eq .fn (fx.origins i)
    · rw [if_neg (fun h => old ((fx.out.dup i).mp h)),if_neg old]
      exact under_eq .arg (ax.origins i)
  | lam b ih =>
    let x0 := (x.cell .lam).link s (.port x.next 0)
    let y0 := (y.cell .lam).link v (.port y.next 0)
    let xp := p ++ [.body]
    let yp := q ++ [.body]
    let xs := Endpoint.port x.next 2
    let ys := Endpoint.port y.next 2
    let lx := emit A xp xs x0 b
    let ly := emit B yp ys y0 b
    let sx := useLocations A xp xs x0 0 b
    let sy := useLocations B yp ys y0 0 b
    have body := ih xp yp xs ys x0 y0 (rel.enter .lam .lam (by decide) (by decide) ..)
    have labels : sx.map Prod.fst = sy.map Prod.fst := (Compiler.location_paths ..).trans (Compiler.location_paths ..).symm
    have ⟨sizes,dups,found⟩ := layout_facts lx.1.next labels
    have sh : ly.1.next = lx.1.next+2 := body.out.next
    rw [← sh] at sizes dups found
    have xl := Compiler.binder_locations b A xp xs x0
    have yl := Compiler.binder_locations b B yp ys y0
    change sx.map Prod.snd = Compiler.binderSinks lx.2 at xl
    change sy.map Prod.snd = Compiler.binderSinks ly.2 at yl
    let bx := Compiler.bindTree lx.1 (.port x.next 1) (Compiler.binderSinks lx.2)
    let by' := Compiler.bindTree ly.1 (.port y.next 1) (Compiler.binderSinks ly.2)
    have xx := Compiler.BinderUsePartition.build_layout Prod.snd lx.1 (.port x.next 1) sx
    have yy := Compiler.BinderUsePartition.build_layout Prod.snd ly.1 (.port y.next 1) sy
    dsimp only at xx yy
    rw [xl] at xx
    rw [yl] at yy
    refine ⟨⟨?_,?_⟩,?_⟩
    · change by'.next = bx.next+2
      rw [yy.1,xx.1,sizes,sh]; omega
    · intro i
      change (i+2,Tag.dupNeg) ∈ by'.nodes ↔ (i,.dupNeg) ∈ bx.nodes
      rw [yy.2.1,xx.2.1,List.mem_append,List.mem_append,dups i,body.out.dup i]
    · intro i
      have xa := Compiler.BinderUsePartition.allocated_eq Prod.snd lx.1 (.port x.next 1) sx
      have ya := Compiler.BinderUsePartition.allocated_eq Prod.snd ly.1 (.port y.next 1) sy
      rw [xl] at xa
      rw [yl] at ya
      simp only [lookup]
      change Option.map partition (if (i+2,Tag.dupNeg) ∈ allocated ly.1 by' then _ else _) =
        Option.map partition (if (i,Tag.dupNeg) ∈ allocated lx.1 bx then _ else _)
      have cond : (i+2,Tag.dupNeg) ∈ allocated ly.1 by' ↔ (i,.dupNeg) ∈ allocated lx.1 bx := by
        rw [ya,xa]; exact dups i
      split <;> split
      · simpa only [Option.map_map,Function.comp_def,partition,arms] using found i
      · rename_i l r; exact (r (cond.mp l)).elim
      · rename_i l r; exact (l (cond.mpr r)).elim
      · exact under_eq .body (body.origins i)

private def seed : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
private def header (q : Bool) : Builder :=
  ⟨3,[(2,.lam),(1,if q then .app else .lapp),(0,.nfrcNeg)],
    [(.port 2 1,.port 2 2),(.port 1 (if q then 0 else 2),.port 2 0),
     (.port 0 0,.port 1 (if q then 2 else 0)),(.pin 0,.port 0 1)]⟩

/-- All operand fork IDs shift by two. Their lambda owner lies under the
    outer argument, and both ordered lists of uses relative to its body
    are unchanged, for arbitrary placements in the two compilations. -/
theorem root_partition (A B : Placement) (t : Term) (i : Nat) :
    (rootLookup A (.app (.lam (.var 0)) t) (i+2)).map partition =
    ((rootLookup B t i).map partition).map (ForkPartition.under .arg) := by
  have base : Builders seed (header (A [])) := by
    refine ⟨rfl,?_⟩
    intro n; cases A [] <;> simp [seed,header]
  have h := (relative t B A [] [.arg] (.port 0 0) (.port 1 1) seed (header (A [])) base).origins i
  have none : (i+2,Tag.dupNeg) ∉ (header (A [])).nodes := by cases A [] <;> simp [header]
  unfold rootLookup
  change (if (i+2,Tag.dupNeg) ∈ (header (A [])).nodes then _ else _ : Option Origin).map partition = _
  rw [if_neg none]
  simpa only [Option.map_map] using congrArg (Option.map (ForkPartition.under .arg)) h

private def fromPartition (v : ForkPartition) : Option GroupedRequestOrigins.Request := do
  let first ← v.right.head?
  let atUse := fun use => v.owner ++ .body :: use
  return ⟨.source v.owner,atUse first,⟨v.left.map atUse,v.right.map atUse⟩⟩

private theorem factor (A : Placement) (t : Term) (n : Nat) :
    GroupedRequestMachine.rootRequest A t n = ((rootLookup A t n).map partition).bind fromPartition := by
  unfold GroupedRequestMachine.rootRequest
  cases h : rootLookup A t n with
  | none => rfl
  | some o =>
    cases head : o.right.uses with
    | nil => simp [partition,fromPartition,head]
    | cons u tail =>
      simp [partition,fromPartition,head,GroupedRequestMachine.absoluteUses,List.map_map,Function.comp_def]

private theorem from_under (v : ForkPartition) :
    fromPartition (ForkPartition.under .arg v) =
      (fromPartition v).map (FrontCopyAddressMap.request (Branch.arg :: ·)) := by
  cases h : v.right.head? with
  | none => simp [fromPartition,ForkPartition.under,h]
  | some u => simp [fromPartition,ForkPartition.under,h,FrontCopyAddressMap.request,FrontCopyAddressMap.history,
      List.map_map,Function.comp_def]

/-- The real compiler's initial fork label, including its division point
    and the two address groups, commutes with adding the identity wrapper. -/
theorem root_request (A B : Placement) (t : Term) (i : Nat) :
    GroupedRequestMachine.rootRequest A (.app (.lam (.var 0)) t) (i+2) =
      (GroupedRequestMachine.rootRequest B t i).map (FrontCopyAddressMap.request (Branch.arg :: ·)) := by
  rw [factor,factor,root_partition]
  cases (rootLookup B t i).map partition with
  | none => rfl
  | some z => exact from_under z

end S8S10.PortOrigin.IdentityOperandLabelSeed
