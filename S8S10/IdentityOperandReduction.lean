import S8S10.LazyIdentitySpine
import S8S10.FanExchangeGraph
import S8S10.CompiledForks
import S8S10.IdentityOperandEmission

namespace S8S10.PortOrigin.IdentityOperandReduction

open Compiler (Builder emit)
open ContractWire ContractWire.Connectivity ContractWirePath
open RepresentativeFire (Names)
open Schedule (Trace)
open ReferenceExamples (idTerm)

abbrev program (t : Term) := Term.app idTerm t
def operandPlacement (A : Placement) : Placement := fun p => A (.arg :: p)
def rootBuilder : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
def header (eager : Bool) : Builder :=
  ⟨3,[(2,.lam),(1,if eager then .app else .lapp),(0,.nfrcNeg)],
    [(.port 2 1,.port 2 2),(.port 1 (if eager then 0 else 2),.port 2 0),
     (.port 0 0,.port 1 (if eager then 2 else 0)),(.pin 0,.port 0 1)]⟩

private theorem program_closed (ct : t.Closed) : (program t).Closed := ⟨Nat.zero_lt_succ _,ct⟩

structure Head (g : Net Tag) (q : Bool) : Prop where
  demand : (0,.nfrcNeg) ∈ g.nodes
  application : (1,if q then .app else .lapp) ∈ g.nodes
  fn : (2,.lam) ∈ g.nodes
  root : g.HasWire (.pin 0) (.port 0 1)
  outer : g.HasWire (.port 0 0) (.port 1 (if q then 2 else 0))
  inner : g.HasWire (.port 1 (if q then 0 else 2)) (.port 2 0)
  loop : g.HasWire (.port 2 1) (.port 2 2)

theorem compiled_head (A : Placement) (t : Term) : Head (compileRoot A (program t)) (A []) := by
  let pre := header (A [])
  let body := emit A [.arg] (.port 1 1) pre t
  have ext := Compiler.CompiledForks.emit_extends A [.arg] (.port 1 1) pre t
  change Head ⟨body.1.nodes.reverse,body.1.wires.reverse⟩ (A [])
  have ns {p} (m : p ∈ pre.nodes) := List.mem_reverse.mpr (ext.nodes m)
  have ws {p} (m : p ∈ pre.wires) := List.mem_reverse.mpr (ext.wires m)
  exact ⟨ns (by simp [pre,header]),ns (by simp [pre,header]),ns (by simp [pre,header]),
    Or.inl (ws (by simp [pre,header])),Or.inl (ws (by simp [pre,header])),
    Or.inl (ws (by simp [pre,header])),Or.inl (ws (by simp [pre,header]))⟩

private theorem retain (edge : g.HasWire x y) (left : x.away i j) (right : y.away i j) :
    (contract sig g i j a b patch).HasWire x y :=
  edge.elim (fun e => Or.inl (contract_retains_wire e left right)) (fun e => Or.inr (contract_retains_wire e right left))

/-- Splice an old exterior wire directly into a fresh port via one RHS interface pin. -/
private theorem plug {g rhs : Net Tag} (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g i j a b) (typed : ValidRHS nativeSignature a b rhs)
    (wire : g.HasWire e v) (he : oldEnd i j (nativeSignature.aux a).length e = some (.outer e))
    (hv : oldEnd i j (nativeSignature.aux a).length v = some (.socket k))
    (p : (Endpoint.pin k,.port n s) ∈ rhs.wires) (ne : e ≠ .port (g.nextId+n) s) :
    (contract nativeSignature g i j a b rhs).HasWire e (.port (g.nextId+n) s) := by
  apply (hasWire_iff wf live typed ..).mpr
  refine ⟨ne,?_⟩
  have frame {u w : Endpoint} {x y : Joint} (edge : (u,w) ∈ g.wires)
      (hx : oldEnd i j (nativeSignature.aux a).length u = some x)
      (hy : oldEnd i j (nativeSignature.aux a).length w = some y) :
      Walk (staged nativeSignature g i j a rhs) x y :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(u,w),edge,by simp [both,hx,hy]⟩))
  have old := wire.elim (fun m => frame m he hv) (fun m => (frame m hv he).symm)
  exact old.trans (.edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (u,v) =>
    (newEnd g.nextId u,newEnd g.nextId v)) p)))

private structure Reduction (g u : Net Tag) (d : Nat) : Prop where
  nodes : ∀ n tag, (n,tag) ∈ u.nodes ↔ (n = d ∧ tag = .nfrcNeg) ∨ (3 ≤ n ∧ (n,tag) ∈ g.nodes)
  root : u.HasWire (.pin 0) (.port d 1)
  internal : ∀ {x y s l}, 3 ≤ x → x < g.nextId → 3 ≤ y → y < g.nextId →
    g.HasWire (.port x s) (.port y l) → u.HasWire (.port x s) (.port y l)
  operand : ∀ {x s}, 3 ≤ x → x < g.nextId → g.HasWire (.port 1 1) (.port x s) →
    u.HasWire (.port d 0) (.port x s)
  demand : d = 0 ∨ d = g.nextId + 1

private theorem eager (o : Oracle) {r : RefState} (wf : r.net.WellFormed nativeSignature boundary)
    (h : Head r.net true) : ∃ f u, RefFire o r f u ∧ f.positiveId = 2 ∧ f.negativeId = 1 ∧
      f.action = actionOf .lam .app false ∧ Reduction r.net u.net 0 := by
  have live : ActiveAt nativeSignature r.net 2 1 .lam .app :=
    ⟨by decide,h.fn,h.application,rfl,rfl,h.inner.symm⟩
  refine ⟨_,_,RefFire.fire live (IdentityBetaContext.native_patch (o r 2 1)),rfl,rfl,rfl,?_,?_,?_,?_,Or.inl rfl⟩
  · intro n tag
    rw [FanExchangeGraph.contract_member]
    change ((_ ∧ n ≠ 2 ∧ n ≠ 1) ∨ ∃ j, (j,tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil,false_and,exists_false,or_false]
    constructor
    · rintro ⟨nd,h2,h1⟩
      by_cases z : n = 0
      · subst n; exact Or.inl ⟨rfl,(FanNativeWires.Regular.of_wellFormed wf).tag_eq nd h.demand⟩
      · exact Or.inr ⟨by omega,nd⟩
    · rintro (⟨rfl,rfl⟩ | ⟨lo,nd⟩)
      · exact ⟨h.demand,by decide,by decide⟩
      · exact ⟨nd,by omega,by omega⟩
  · exact retain h.root trivial ⟨by decide,by decide⟩
  · intro x y s l lx _ ly _ wire
    exact retain wire ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  · intro x s lx _ wire
    exact (IdentityBetaContext.splice wf live h.loop wire h.outer.symm ⟨by omega,by omega⟩ ⟨by decide,by decide⟩).symm

private theorem frozen (o : Oracle) {r : RefState} (wf : r.net.WellFormed nativeSignature boundary)
    (h : Head r.net false) : ∃ f v e u, RefFire o r f v ∧ RefFire o v e u ∧
    f.positiveId = 1 ∧ f.negativeId = 0 ∧ e.positiveId = 2 ∧ e.negativeId = r.net.nextId ∧
    f.action = actionOf .lapp .nfrcNeg false ∧ e.action = actionOf .lam .app false ∧
    Reduction r.net u.net (r.net.nextId+1) := by
  let g := r.net
  let b := g.nextId
  have same : r.net.nextId = b := rfl
  have big : 2 < b := g.lt_nextId_of_mem h.fn
  have live : ActiveAt nativeSignature g 1 0 .lapp .nfrcNeg :=
    ⟨by decide,h.application,h.demand,rfl,rfl,h.outer.symm⟩
  have rule (bit : Bool) : nativeRhs bit .lapp .nfrcNeg = some LazyIdentitySpine.patch := by cases bit <;> rfl
  let rot := LazyIdentitySpine.rotate g 1 0
  have typed := nativeRhs_valid _ _ false _ (rule false)
  have wf' := contract_wellFormed wf live typed
  have fn : rot.HasWire (.port 2 0) (.port b 0) := plug wf live typed h.inner.symm rfl rfl
    (k := 1) (n := 0) (s := 0) (by decide) (by intro eq; have := (Endpoint.port.inj eq).1; change 2 = b at this; omega)
  have pin : rot.HasWire (.pin 0) (.port (b+1) 1) :=
    plug wf live typed h.root rfl rfl (k := 2) (n := 1) (s := 1) (by decide) (by simp)
  have out : rot.HasWire (.port (b+1) 0) (.port b 2) := (hasWire_iff wf live typed ..).mpr
    ⟨by simp,.edge (List.mem_append_right _ (by simp [ContractInventory.patch,LazyIdentitySpine.patch,newEnd,same]))⟩
  have beta : ActiveAt nativeSignature rot 2 b .lam .app := ⟨by omega,
    contract_retains_node h.fn (by decide) (by decide),List.mem_append_right _ (List.mem_map_of_mem
      (f := fun (k,a) => (g.nextId+k,a)) (show (0,Tag.app) ∈ LazyIdentitySpine.patch.nodes by decide)),rfl,rfl,fn⟩
  have loop : rot.HasWire (.port 2 1) (.port 2 2) := retain h.loop ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
  let v : RefState := ⟨rot,frameOf o r 1 0 .lapp .nfrcNeg :: r.past⟩
  refine ⟨_,v,_,_,RefFire.fire live (rule _),RefFire.fire beta (IdentityBetaContext.native_patch (o v 2 b)),
    rfl,rfl,rfl,rfl,rfl,rfl,?_,
    retain pin trivial ⟨by omega,by omega⟩,?_,?_,Or.inr rfl⟩
  · intro n tag
    rw [FanExchangeGraph.contract_member]
    change ((_ ∧ n ≠ 2 ∧ n ≠ b) ∨ ∃ j, (j,tag) ∈ ([] : List (Nat × Tag)) ∧ _) ↔ _
    simp only [List.not_mem_nil,false_and,exists_false,or_false]
    change ((n,tag) ∈ (LazyIdentitySpine.rotate g 1 0).nodes ∧ _ ∧ _) ↔ _
    rw [FanExchangeGraph.contract_member]
    change (((_ ∧ n ≠ 1 ∧ n ≠ 0) ∨ ∃ j, (j,tag) ∈ [(0,Tag.app),(1,Tag.nfrcNeg)] ∧ n = b+j) ∧ _ ∧ _) ↔ _
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    constructor
    · rintro ⟨(⟨nd,h1,h0⟩ | ⟨j,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),rfl⟩),h2,hb⟩
      · exact Or.inr ⟨by omega,nd⟩
      · contradiction
      · exact Or.inl ⟨rfl,rfl⟩
    · rintro (⟨rfl,rfl⟩ | ⟨lo,nd⟩)
      · exact ⟨Or.inr ⟨1,Or.inr ⟨rfl,rfl⟩,rfl⟩,by omega,by omega⟩
      · have hi : n < b := g.lt_nextId_of_mem nd
        exact ⟨Or.inl ⟨nd,by omega,by omega⟩,by omega,by omega⟩
  · intro x y s l lx hx ly hy wire
    change x < b at hx; change y < b at hy
    exact retain (retain wire (i := 1) (j := 0) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
      ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  · intro x s lo hi wire
    change x < b at hi
    have lead : rot.HasWire (.port x s) (.port b 1) :=
      plug wf live typed wire.symm (by simp [oldEnd,show x ≠ 1 by omega,show x ≠ 0 by omega]) rfl
        (k := 0) (n := 0) (s := 1) (by decide) (by intro eq; have := (Endpoint.port.inj eq).1; change x = b at this; omega)
    exact (IdentityBetaContext.splice wf' beta loop lead.symm out.symm ⟨by omega,by omega⟩ ⟨by omega,by omega⟩).symm

/-- Reserve IDs 1 and 2 for the removed application and lambda while
    extending the translation of every operand ID to a permutation of Nat. -/
private def shift (limit i : Nat) :=
  if i = 0 then 0
  else if i < limit then i+2
  else if i = limit then 1
  else if i = limit+1 then 2
  else i

private def unshift (limit i : Nat) :=
  if i = 0 then 0
  else if i = 1 then limit
  else if i = 2 then limit+1
  else if i < limit+2 then i-2
  else i

private def shiftNames (positive : 0 < limit) : Names where
  name := shift limit
  undo := unshift limit
  left i := by unfold shift unshift; split <;> split <;> repeat' first | split | omega
  right i := by unfold shift unshift; split <;> split <;> repeat' first | split | omega

private theorem slot_preimage {g h : Net α} {sig : Signature α} (f : Names)
    (nd : ∀ n a, (n,a) ∈ g.nodes ↔ (f.name n,a) ∈ h.nodes) (x : Endpoint)
    (key : renameEndpoint f.name x ∈ (h.portList sig bd).map Prod.fst) :
    x ∈ (g.portList sig bd).map Prod.fst := by
  rw [ContractInventory.keys] at key ⊢
  rcases List.mem_append.mp key with pin | cell
  · obtain ⟨k,m,eq⟩ := List.mem_map.mp pin
    cases x with
    | pin n => exact List.mem_append_left _ (List.mem_map.mpr ⟨k,m,eq⟩)
    | port n s => contradiction
  · obtain ⟨⟨n,a⟩,member,slot⟩ := List.mem_flatMap.mp cell
    obtain ⟨k,range,eq⟩ := List.mem_map.mp slot
    cases x with
    | pin n => contradiction
    | port i s =>
      obtain ⟨rfl,rfl⟩ := Endpoint.port.inj eq
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i,a),(nd i a).mpr member,List.mem_map.mpr ⟨k,range,rfl⟩⟩)

theorem graph_of_forward {g h : Net α} {sig : Signature α} (f : Names) (wg : g.WellFormed sig bd)
    (wh : h.WellFormed sig bd)
    (nodes : ∀ n a, (n,a) ∈ g.nodes ↔ (f.name n,a) ∈ h.nodes)
    (wires : ∀ e d, g.HasWire e d → h.HasWire (renameEndpoint f.name e) (renameEndpoint f.name d)) :
    graphOf g = graphOf h := by
  classical
  have inject : Function.Injective (renameEndpoint f.name) := by
    intro x y eq
    have inverse (v) : renameEndpoint f.undo (renameEndpoint f.name v) = v := by cases v <;> simp [renameEndpoint,f.left]
    simpa only [inverse] using congrArg (renameEndpoint f.undo) eq
  have unique {z : Net α} (wf : z.WellFormed sig bd) : z.nodes.Nodup :=
    List.Pairwise.of_map Prod.fst (fun a b h eq => h (congrArg Prod.fst eq)) (ReachableNodeIds.of_wellFormed wf)
  have mapped : (g.renameNodes f.name).nodes.Nodup := (unique wg).map _ (by
    rintro ⟨i,a⟩ ⟨j,b⟩ diff eq; exact diff (Prod.ext (f.injective (Prod.mk.inj eq).1) (Prod.mk.inj eq).2))
  apply graphOf_eq_of_names f wg wh
  · apply List.perm_iff_count.mpr
    rintro ⟨n,a⟩
    have logical : (n,a) ∈ (g.renameNodes f.name).nodes ↔ (n,a) ∈ h.nodes := by
      constructor
      · rintro m; obtain ⟨⟨i,b⟩,old,eq⟩ := List.mem_map.mp m; cases eq; exact (nodes ..).mp old
      · intro m
        have nf := f.right n
        exact List.mem_map.mpr ⟨(f.undo n,a),(nodes (f.undo n) a).mpr (by simpa only [f.right] using m),Prod.ext nf rfl⟩
    simp only [mapped.count,(unique wh).count,logical]
  · intro x y
    refine ⟨wires x y,?_⟩
    intro actual
    have named := slot_preimage f nodes x ((ContractInventory.declared_ends wh).mem_iff.mp (FanNativeWires.end_of_wire actual))
    have someWire := (ContractInventory.declared_ends wg).mem_iff.mpr named
    obtain ⟨⟨l,r⟩,old,atX⟩ := List.mem_flatMap.mp someWire
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atX
    have mate {a b} (p : g.HasWire a b) (got : h.HasWire (renameEndpoint f.name a) (renameEndpoint f.name y)) : b = y :=
      inject (unique_mate (ends_unique wh) (wires a b p) got)
    rcases atX with rfl | rfl
    · exact (mate (Or.inl old) actual) ▸ Or.inl old
    · exact (mate (Or.inr old) actual) ▸ Or.inr old

open Compiler.IdentityOperandEmission (Relocation emit_relocate mapNode mapWire InFragment)

def entry : Endpoint → Endpoint
  | .port 0 _ => .port 1 1
  | .port n s => .port (n+2) s
  | .pin k => .pin k

theorem entry_port (n s) (h : 0 < n) : entry (.port n s) = .port (n+2) s := by
  cases n <;> first | contradiction | rfl

/-- The ordered node and wire fragments of the operand, in both compiler headers. -/
theorem fragment (A : Placement) (t : Term) :
    Compiler.IdentityOperandEmission.Fragments rootBuilder (header (A [])) (fun n => n+2) entry (.port 0 0)
      (emit (operandPlacement A) [] (.port 0 0) rootBuilder t).1
      (emit A [.arg] (.port 1 1) (header (A [])) t).1 := by
  have ren : Relocation rootBuilder (header (A [])) (fun n => n+2) entry := by
    constructor
    · intro k; change 1+k+2 = 3+k; omega
    · intro k s
      change entry (.port (1+k) s) = .port (3+k) s
      rw [entry_port _ _ (by omega)]; congr 1; omega
  exact (emit_relocate (A := operandPlacement A) (B := A) (p := []) (q := [.arg]) ren
    (fun _ => rfl) t (.port 0 0)).1

/-- The actual renaming sends the old operand root to the surviving demand.
    Every positive resident ID names the same operand cell shifted by two. -/
structure Transport (bare u : Net Tag) (d : Nat) (f : Names) : Prop where
  root : f.name 0 = d
  shifted : ∀ {n a}, 0 < n → (n,a) ∈ bare.nodes → f.name n = n+2
  nodes : ∀ n a, (n,a) ∈ bare.nodes ↔ (f.name n,a) ∈ u.nodes
  wires : ∀ x y, bare.HasWire x y → u.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y)

theorem operand_mem (A : Placement) (t : Term) (lo : 0 < n) (mem : (n,a) ∈ (compileRoot (operandPlacement A) t).nodes) :
    (n+2,a) ∈ (compileRoot A (program t)).nodes := by
  obtain ⟨_,ns,_,_,_,sn,bn,_⟩ := fragment A t
  change (n,a) ∈ (emit (operandPlacement A) [] (.port 0 0) rootBuilder t).1.nodes.reverse at mem
  change (n+2,a) ∈ (emit A [.arg] (.port 1 1) (header (A [])) t).1.nodes.reverse
  rw [sn,List.mem_reverse,List.mem_append] at mem
  rw [bn,List.mem_reverse,List.mem_append]
  obtain h | h := mem
  · exact Or.inl (List.mem_map.mpr ⟨(n,a),h,rfl⟩)
  · simp [rootBuilder,show n ≠ 0 by omega] at h

private theorem compiled_names (A : Placement) (ct : t.Closed)
    (red : Reduction (compileRoot A (program t)) u d) :
    ∃ f, Transport (compileRoot (operandPlacement A) t) u d f := by
  let bare := compileRoot (operandPlacement A) t
  let g := compileRoot A (program t)

  have rel := fragment A t
  obtain ⟨_,ns,ws,_,_,sn,bn,sw,bw,ids,ports⟩ := rel
  have smallN : bare.nodes = (ns ++ rootBuilder.nodes).reverse := congrArg List.reverse sn
  have largeN : g.nodes = (ns.map (mapNode (fun n => n+2)) ++ (header (A [])).nodes).reverse := congrArg List.reverse bn
  have smallW : bare.wires = (ws ++ rootBuilder.wires).reverse := congrArg List.reverse sw
  have largeW : g.wires = (ws.map (mapWire entry) ++ (header (A [])).wires).reverse := congrArg List.reverse bw
  have node0 : (0,Tag.nfrcNeg) ∈ bare.nodes := by rw [smallN]; simp [rootBuilder]
  have part {n a} (lo : 0 < n) : (n,a) ∈ bare.nodes ↔ (n,a) ∈ ns := by
    rw [smallN,List.mem_reverse,List.mem_append]; simp [rootBuilder,show n ≠ 0 by omega]
  have shifted {n a} (m : (n,a) ∈ ns) : (n+2,a) ∈ g.nodes := by
    rw [largeN,List.mem_reverse,List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨(n,a),m,rfl⟩)
  have largePart {n a} (nd : (n,a) ∈ g.nodes) (hi : 3 ≤ n) :
      ∃ j, (j,a) ∈ ns ∧ n = j+2 := by
    rw [largeN,List.mem_reverse,List.mem_append] at nd
    rcases nd with m | h
    · obtain ⟨⟨j,b⟩,mem,eq⟩ := List.mem_map.mp m
      cases eq; exact ⟨j,mem,rfl⟩
    · simp [header,show n ≠ 0 by omega,show n ≠ 1 by omega,show n ≠ 2 by omega] at h
  let e := shiftNames (bare.lt_nextId_of_mem node0)
  let f := e.adjust (e.name 0) d
  have zero : f.name 0 = d := Names.adjust_at ..
  have valid {n a} (m : (n,a) ∈ ns) :
      f.name n = n+2 ∧ 0 < n ∧ n+2 < g.nextId := by
    have lo : 0 < n := (ids _ m).1
    have l := bare.lt_nextId_of_mem ((part lo).mpr m)
    have upper := g.lt_nextId_of_mem (shifted m)
    have name : e.name n = n+2 := by simp [e,shiftNames,shift,show n ≠ 0 by omega,l]
    have e0 : e.name 0 = 0 := rfl
    have unused : n+2 ≠ d := by
      rcases red.demand with h | h
      · rw [h]; omega
      · change d = g.nextId+1 at h; omega
    exact ⟨(e.adjust_away (e.name 0) d n (by rw [name,e0]; omega) (name ▸ unused)).trans name,lo,upper⟩
  have wf := compileRoot_wellFormed (operandPlacement A) t ct
  have formed0 : bare.WellFormed nativeSignature [.neg] := wf
  have reg := FanNativeWires.Regular.of_wellFormed formed0
  refine ⟨f,zero,fun lo resident => (valid ((part lo).mp resident)).1,?_,?_⟩
  · intro n a
    rw [red.nodes]
    constructor
    · intro old
      by_cases z : n = 0
      · subst n; exact Or.inl ⟨zero,reg.tag_eq old node0⟩
      · have m := (part (by omega)).mp old
        rw [(valid m).1]
        exact Or.inr ⟨by have := (valid m).2.1; omega,shifted m⟩
    · rintro (⟨atRoot,rfl⟩ | ⟨hi,nd⟩)
      · cases f.injective (atRoot.trans zero.symm); exact node0
      · obtain ⟨j,m,eq⟩ := largePart nd hi
        cases f.injective (eq.trans (valid m).1.symm)
        exact (part (valid m).2.1).mpr m
  · have present {x y} (m : (x,y) ∈ ws) : g.HasWire (entry x) (entry y) := by
      apply Or.inl; rw [largeW,List.mem_reverse,List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨(x,y),m,rfl⟩)
    have info {n s v} (h : bare.HasWire (.port n s) v) (lo : 0 < n) :
        f.name n = n+2 ∧ 3 ≤ n+2 ∧ n+2 < g.nextId := by
      obtain ⟨a,m,_⟩ := reg.declared (FanNativeWires.end_of_wire h)
      obtain ⟨eq,_,hi⟩ := valid ((part lo).mp m)
      exact ⟨eq,by omega,hi⟩
    have one {x y} (m : (x,y) ∈ bare.wires) : u.HasWire (renameEndpoint f.name x) (renameEndpoint f.name y) := by
      have original : bare.HasWire x y := Or.inl m
      rw [smallW,List.mem_reverse,List.mem_append] at m
      rcases m with inside | only
      · obtain ⟨l,r⟩ := ports (x,y) inside
        change InFragment (.port 0 0) 1 _ x at l
        change InFragment (.port 0 0) 1 _ y at r
        have wire := present inside
        rcases l with rfl | ⟨i,k,rfl,ilo,_⟩ <;> rcases r with rfl | ⟨j,s,rfl,jlo,_⟩
        · exact (no_loop (ends_unique formed0) original).elim
        · obtain ⟨jn,jl,jh⟩ := info original.symm jlo
          rw [entry_port j s jlo] at wire
          simpa only [renameEndpoint,zero,jn] using red.operand jl jh wire
        · obtain ⟨ni,il,ih⟩ := info original ilo
          rw [entry_port i k ilo] at wire
          simpa only [renameEndpoint,zero,ni] using (red.operand il ih wire.symm).symm
        · obtain ⟨ni,il,ih⟩ := info original ilo
          obtain ⟨nj,jl,jh⟩ := info original.symm jlo
          rw [entry_port i k ilo,entry_port j s jlo] at wire
          simpa only [renameEndpoint,ni,nj] using red.internal il ih jl jh wire
      · change (x,y) ∈ [(Endpoint.pin 0,Endpoint.port 0 1)] at only
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp only)
        simpa only [renameEndpoint,zero] using red.root
    intro x y edge
    exact edge.elim one (fun edge => (one edge).symm)

theorem eager_names (o : Oracle) (A : Placement) (ct : t.Closed) (mode : A [] = true) :
    ∃ f u names, RefFire o (refInit A (program t)) f u ∧ f.positiveId = 2 ∧ f.negativeId = 1 ∧
      f.action = actionOf .lam .app false ∧ Transport (compileRoot (operandPlacement A) t) u.net 0 names := by
  obtain ⟨f,u,fire,p,n,act,red⟩ := eager (r := refInit A (program t)) o
    (compileRoot_wellFormed A _ (program_closed ct)) (mode ▸ compiled_head A t)
  obtain ⟨names,geom⟩ := compiled_names A ct red
  exact ⟨f,u,names,fire,p,n,act,geom⟩

theorem frozen_names (o : Oracle) (A : Placement) (ct : t.Closed) (mode : A [] = false) :
    let base := (compileRoot A (program t)).nextId
    ∃ f v e u names, RefFire o (refInit A (program t)) f v ∧ RefFire o v e u ∧
      f.positiveId = 1 ∧ f.negativeId = 0 ∧ e.positiveId = 2 ∧ e.negativeId = base ∧
      f.action = actionOf .lapp .nfrcNeg false ∧ e.action = actionOf .lam .app false ∧
      Transport (compileRoot (operandPlacement A) t) u.net (base+1) names := by
  obtain ⟨f,v,e,u,h,k,p,n,i,j,act,act',red⟩ := frozen (r := refInit A (program t)) o
    (compileRoot_wellFormed A _ (program_closed ct)) (mode ▸ compiled_head A t)
  obtain ⟨names,geom⟩ := compiled_names A ct red
  exact ⟨f,v,e,u,names,h,k,p,n,i,j,act,act',geom⟩

theorem expose (o : Oracle) (A : Placement) (ct : t.Closed) : ∃ fs u,
    Trace (RefFire o) fs (refInit A (program t)) u ∧ fs.map Frame.action =
      (if A [] then [actionOf .lam .app false] else [actionOf .lapp .nfrcNeg false,actionOf .lam .app false]) ∧
    graphOf u.net = graphOf (compileRoot (operandPlacement A) t) := by
  have wf := compileRoot_wellFormed (operandPlacement A) t ct
  cases q : A [] with
  | true =>
    obtain ⟨f,u,names,step,_,_,lab,red⟩ := eager_names o A ct q
    have path : Trace (RefFire o) [f] (refInit A (program t)) u := .cons step .nil
    exact ⟨_,_,path,by simp [lab],(graph_of_forward names wf (reference_compiled_wellFormed (program_closed ct) path.steps) red.nodes red.wires).symm⟩
  | false =>
    obtain ⟨f,v,k,u,names,step,next,_,_,_,_,lab,lab',red⟩ := frozen_names o A ct q
    have path : Trace (RefFire o) [f,k] (refInit A (program t)) u := .cons step (.cons next .nil)
    exact ⟨_,_,path,by simp [lab,lab'],(graph_of_forward names wf (reference_compiled_wellFormed (program_closed ct) path.steps) red.nodes red.wires).symm⟩

end S8S10.PortOrigin.IdentityOperandReduction

namespace S8S10.IdentityOperandReduction

/-- Firing the head of I t recovers the entire operand net, modulo node
    names, wire orientations and table order. The equality retains each
    individual port of every sharing node in the closed operand. -/

theorem expose (o : Oracle) (A : Placement) (ct : t.Closed) : ∃ fs u,
    Schedule.Trace (RefFire o) fs (refInit A (IdentityBetaRead.source t)) u ∧ fs.map Frame.action =
      (if A [] then [actionOf .lam .app false] else [actionOf .lapp .nfrcNeg false,actionOf .lam .app false]) ∧
    graphOf u.net = graphOf (compileRoot (fun p => A (.arg :: p)) t) :=
  PortOrigin.IdentityOperandReduction.expose o A ct

end S8S10.IdentityOperandReduction
