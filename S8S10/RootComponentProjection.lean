import S8S10.LampingReadbackConstruction
import S8S10.PassiveReadNormal
import S8S10.ContractInventory
import S8S10.ReadbackSockets

namespace S8S10.PortOrigin.RootComponentProjection

open LampingReadbackConstruction

/-- Native names in the very order used to build the public reader's rows. -/
def names (g : Net Tag) :=
  discover (Readback.mate g) g.nodes.length (((Readback.mate g (.pin 0)).bind nodeOf).toList)

def mark (g : Net Tag) (key : Nat → Tag → K) : Net (Tag × K) :=
  ⟨g.nodes.map (fun (n,t) => (n,(t,key n t))),g.wires⟩

def part (g : Net Tag) (key : Nat → Tag → K) := rooted (graphOf (mark g key))

private def Adjacent (wire : Wiring) (n m : Nat) : Prop :=
  ∃ s ∈ ([0,1,2] : List Nat), ∃ k, wire (.port n s) = some (.port m k)

private theorem next_some {wire : Wiring} (pick : nextNode wire seen = some m) :
    m ∉ seen ∧ ∃ n ∈ seen, Adjacent wire n m := by
  obtain ⟨n,hn,localPick⟩ := List.exists_of_findSome?_eq_some pick
  obtain ⟨s,hs,one⟩ := List.exists_of_findSome?_eq_some localPick
  obtain ⟨v,hv,choice⟩ := Option.bind_eq_some_iff.mp one
  change (if v ∈ seen then none else some v) = some m at choice
  split at choice
  · contradiction
  · cases choice
    obtain ⟨e,wireEq,fin⟩ := Option.bind_eq_some_iff.mp hv
    cases e with
    | pin => contradiction
    | port i k => cases fin; exact ⟨by assumption,n,hn,s,hs,k,wireEq⟩

private theorem next_closed {wire : Wiring} (stop : nextNode wire seen = none)
    (hn : n ∈ seen) (edge : Adjacent wire n m) : m ∈ seen := by
  obtain ⟨s,hs,k,w⟩ := edge
  have z := List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp stop n hn) s hs
  by_cases h : m ∈ seen
  · exact h
  · simp [w,nodeOf,h] at z

private theorem length_bound {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have hit := sub List.mem_cons_self
    have small := ih tail (ys := ys.erase x) (fun {y} hy =>
      (List.mem_erase_of_ne (show y ≠ x from fun eq => fresh (eq ▸ hy))).mpr
        (sub (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hit] at small
    have pos := List.length_pos_of_mem hit
    simp only [List.length_cons]
    omega

private theorem discover_closed (wire : Wiring) (univ : List Nat)
    (lands : ∀ {n m}, Adjacent wire n m → m ∈ univ) (fuel : Nat) (seen : List Nat)
    (nd : seen.Nodup) (sub : seen ⊆ univ) (enough : univ.length ≤ seen.length + fuel) :
    let final := discover wire fuel seen
    seen ⊆ final ∧ final ⊆ univ ∧ final.Nodup ∧ nextNode wire final = none := by
  induction fuel generalizing seen with
  | zero =>
    refine ⟨fun _ h => h,sub,nd,?_⟩
    change nextNode wire seen = none
    cases pick : nextNode wire seen with
    | none => rfl
    | some m =>
      obtain ⟨fresh,_,_,edge⟩ := next_some pick
      have more := length_bound (List.nodup_cons.mpr ⟨fresh,nd⟩)
        (List.cons_subset.mpr ⟨lands edge,sub⟩)
      simp only [List.length_cons] at more
      omega
  | succ k ih =>
    simp only [discover]
    cases pick : nextNode wire seen with
    | none => exact ⟨fun _ h => h,sub,nd,pick⟩
    | some m =>
      obtain ⟨fresh,_,_,edge⟩ := next_some pick
      have appendND : (seen ++ [m]).Nodup := by
        simp [List.nodup_append,nd]
        rintro x hx rfl
        exact fresh hx
      obtain ⟨inc,out,uniq,closed⟩ := ih (seen ++ [m]) appendND
        (List.append_subset.mpr ⟨sub,by simpa using lands edge⟩) (by simp; omega)
      exact ⟨fun _ h => inc (List.mem_append_left _ h),out,uniq,closed⟩

private theorem native_lands (reg : FanNativeWires.Regular g)
    (w : Readback.mate g e = some (.port n s)) : n ∈ g.nodes.map Prod.fst := by
  obtain ⟨_,node,_⟩ := reg.declared (FanNativeWires.end_of_wire (PassiveReadNormal.mate_wire w).symm)
  exact List.mem_map_of_mem (f := Prod.fst) node

theorem discovered (reg : FanNativeWires.Regular g) :
    ((Readback.mate g (.pin 0)).bind nodeOf).toList ⊆ names g ∧
    names g ⊆ g.nodes.map Prod.fst ∧ (names g).Nodup ∧ nextNode (Readback.mate g) (names g) = none := by
  apply discover_closed
  · rintro _ _ ⟨_,_,_,edge⟩
    exact native_lands reg edge
  · cases (Readback.mate g (.pin 0)).bind nodeOf <;> simp
  · intro n h
    obtain ⟨e,w,z⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp h)
    cases e with
    | pin => contradiction
    | port i k => cases z; exact native_lands reg w
  · simp

/-- Port visibility is closed under native wires. All slots in a native
    instruction fit in the three positions inspected by the discovery pass. -/
def Visible (g : Net Tag) : Endpoint → Prop
  | .pin i => i = 0
  | .port n s => n ∈ names g ∧ s ≤ 2

theorem target_visible (wf : g.WellFormed nativeSignature [pol]) (vis : Visible g e)
    (w : Readback.mate g e = some target) : Visible g target := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have mem := FanNativeWires.end_of_wire (PassiveReadNormal.mate_wire w).symm
  cases target with
  | pin i =>
    have decl := (ContractInventory.declared_ends wf).mem_iff.mp mem
    rw [ContractInventory.keys] at decl
    rcases List.mem_append.mp decl with pin | port
    · simpa [ContractInventory.pins,Visible] using pin
    · obtain ⟨⟨n,t⟩,_,hk⟩ := List.mem_flatMap.mp port
      obtain ⟨_,_,impossible⟩ := List.mem_map.mp hk
      contradiction
  | port n k =>
    obtain ⟨t,_,bound⟩ := reg.declared mem
    have maxSlot : t.aux.length ≤ 2 := by cases t <;> decide
    refine ⟨?_,by omega⟩
    cases e with
    | pin i =>
      change i = 0 at vis
      subst i
      exact (discovered reg).1 (by simp [w,nodeOf])
    | port i s =>
      have boundS := vis.2
      exact next_closed (discovered reg).2.2.2 vis.1 ⟨s,by simp; omega,k,w⟩

/-- Ordinary undirected connectivity from the output, independently of
    discovery order, node numbering, and the orientation of stored wires. -/
inductive FromRoot (g : Net Tag) : Nat → Prop
  | root (wire : g.HasWire (.pin 0) (.port n k)) : FromRoot g n
  | across (atNode : FromRoot g n) (wire : g.HasWire (.port n s) (.port m k)) : FromRoot g m

private theorem discover_connected (g : Net Tag) (fuel : Nat) (seen : List Nat)
    (prior : ∀ n ∈ seen, FromRoot g n) : ∀ n ∈ discover (Readback.mate g) fuel seen, FromRoot g n := by
  induction fuel generalizing seen with
  | zero => exact prior
  | succ k ih =>
    simp only [discover]
    cases pick : nextNode (Readback.mate g) seen with
    | none => exact prior
    | some m =>
      obtain ⟨_,i,found,s,_,p,w⟩ := next_some pick
      apply ih
      intro n mem
      rcases List.mem_append.mp mem with here | newNode
      · exact prior n here
      · obtain rfl := List.mem_singleton.mp newNode
        exact .across (prior i found) (PassiveReadNormal.mate_wire w)

theorem seen_iff_connected (wf : g.WellFormed nativeSignature [pol]) : n ∈ names g ↔ FromRoot g n := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  constructor
  · apply discover_connected
    intro i seed
    obtain ⟨endpt,w,h⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp seed)
    cases endpt with
    | pin => contradiction
    | port j k => cases h; exact .root (PassiveReadNormal.mate_wire w)
  · intro path
    induction path with
    | root wire =>
      exact (target_visible wf (e := .pin 0) rfl (ReadbackSockets.mate_of_wire reg wire)).1
    | across _ wire ih =>
      obtain ⟨t,_,width⟩ := reg.declared (FanNativeWires.end_of_wire wire)
      have le : t.aux.length ≤ 2 := by cases t <;> decide
      exact (target_visible wf (e := .port _ _) ⟨ih,Nat.le_trans width le⟩ (ReadbackSockets.mate_of_wire reg wire)).1

/-- Discovery indices form an injection on native names. The unused names
    are mapped outside the row table so lexical stacks can be renamed freely. -/
def index (ns : List Nat) (n : Nat) := (ns.idxOf? n).getD (ns.length + n)

private theorem lookup {ns : List Nat} (p : ns.idxOf? n = some i) :
    i < ns.length ∧ ns[i]? = some n := by
  rw [List.idxOf?_eq_map_finIdxOf?_val] at p
  obtain ⟨j,h,rfl⟩ := Option.map_eq_some_iff.mp p
  exact ⟨j.isLt,(List.getElem?_eq_getElem j.isLt).trans (congrArg some (List.finIdxOf?_eq_some_iff.mp h).1)⟩

theorem index_injective (ns : List Nat) : Function.Injective (index ns) := by
  intro a b eq
  unfold index at eq
  cases l : ns.idxOf? a <;> cases r : ns.idxOf? b <;> simp [l,r] at eq
  case none.some => have := (lookup r).1; omega
  case some.none => have := (lookup l).1; omega
  case some.some =>
    have same := (lookup l).2
    rw [eq,(lookup r).2] at same
    exact (Option.some.inj same).symm
  all_goals assumption

theorem row_name (h : n ∈ ns) : ns[index ns n]? = some n := by
  cases hit : ns.idxOf? n with
  | none => exact (List.idxOf?_eq_none_iff.mp hit h).elim
  | some i => simpa [index,hit] using (lookup hit).2

theorem number_visible (h : Visible g e) :
    number (names g) e = some (renameEndpoint (index (names g)) e) := by
  cases e with
  | pin i => change i = 0 at h; subst i; rfl
  | port n s =>
    cases hit : (names g).idxOf? n with
    | none => exact (List.idxOf?_eq_none_iff.mp hit h.1).elim
    | some i => simp [number,renameEndpoint,index,hit]

theorem label_mark (g : Net Tag) (key : Nat → Tag → K) (n : Nat) :
    nodeLabel (mark g key) n = (Readback.label g n).map (fun t => (t,key n t)) := by
  unfold nodeLabel Readback.label
  have tab : (mark g key).nodes.filterMap (fun (i,x) => if i = n then some x else none) =
      (g.nodes.filterMap (fun (i,t) => if i = n then some t else none)).map (fun t => (t,key n t)) := by
    simp only [mark,List.filterMap_map,List.map_filterMap]
    apply congrArg (fun f => g.nodes.filterMap f)
    funext ⟨i,t⟩
    by_cases eq : i = n <;> simp [eq]
  rw [tab]
  generalize g.nodes.filterMap _ = xs
  cases xs with
  | nil => rfl
  | cons t ts => cases ts <;> rfl

def row (g : Net Tag) (key : Nat → Tag → K) (n : Nat) : Row K :=
  ⟨nodeLabel (mark g key) n,[0,1,2].map fun s => (Readback.mate g (.port n s)).bind (number (names g))⟩

theorem rows_eq (g : Net Tag) (key : Nat → Tag → K) : (part g key).rows = (names g).map (row g key) := by
  change (component (nodeLabel (mark g key)) (Readback.mate g) (g.nodes.map _).length).rows = _
  rw [List.length_map]
  rfl

theorem row_at (key : Nat → Tag → K) (seen : n ∈ names g) :
    (part g key).rows[index (names g) n]? = some (row g key n) := by
  rw [rows_eq,List.getElem?_map,row_name seen]
  rfl

theorem neighbor (wf : g.WellFormed nativeSignature [pol]) (key : Nat → Tag → K) (vis : Visible g e) :
    (part g key).neighbor (renameEndpoint (index (names g)) e) =
      (Readback.mate g e).map (renameEndpoint (index (names g))) := by
  have bound : (Readback.mate g e).bind (number (names g)) =
      (Readback.mate g e).map (renameEndpoint (index (names g))) := by
    cases w : Readback.mate g e with
    | none => rfl
    | some target => exact number_visible (target_visible wf vis w)
  rw [← bound]
  cases e with
  | pin i =>
    change i = 0 at vis
    subst i
    change (Readback.mate g (.pin 0)).bind (number (discover (Readback.mate g) (g.nodes.map _).length _)) = _
    rw [List.length_map]
    rfl
  | port n s =>
    simp only [renameEndpoint,Component.neighbor,row_at key vis.1,row]
    have le := vis.2
    have small : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases small with rfl | rfl | rfl <;> rfl

/-- All rows in the component come from declared native nodes, including
    when other components of the net are unreachable from the root. -/
theorem rows_live (reg : FanNativeWires.Regular g) (key : Nat → Tag → K)
    (mem : r ∈ (part g key).rows) :
    ∃ n t, (n,t) ∈ g.nodes ∧ n ∈ names g ∧ r = row g key n ∧ r.label = some (t,key n t) := by
  rw [rows_eq] at mem
  obtain ⟨n,seen,rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨j,t⟩,live,rfl⟩ := List.mem_map.mp ((discovered reg).2.1 seen)
  exact ⟨j,t,live,seen,rfl,by
    change nodeLabel (mark g key) j = _
    rw [label_mark,ReadbackSockets.label_of_mem reg live]; rfl⟩

end S8S10.PortOrigin.RootComponentProjection
