import S8S10.FanNativeWires
import S8S10.GroupedRequestMachine

namespace S8S10.PortOrigin.IdentityNativeMeeting

open GroupedRequestMachine (Record Node erase decorate machine)
open GroupedRequestOrigins (Label Request History localNewborn)

def nativePatch : Net Tag := (nativeRhs false .lam .dupNeg).getD default

theorem native_patch (bit : Bool) : nativeRhs bit .lam .dupNeg = some nativePatch := by
  cases bit <;> rfl

/-- Routing the old edge between the lambda auxiliaries puts the two new
    front principals on one wire, in either presentation of the old wire. -/
theorem native_active {g : Net Tag} (reg : FanNativeWires.Regular g)
    (pair : ActiveAt nativeSignature g p n .lam .dupNeg)
    (wire : g.HasWire (.port p 1) (.port p 2)) :
    ActiveAt nativeSignature (contract nativeSignature g p n .lam .dupNeg nativePatch)
      (g.nextId+2) (g.nextId+3) .dupPos .dupNeg := by
  have born (k : Nat) (t : Tag) (mem : (k,t) ∈ nativePatch.nodes) :
      (g.nextId+k,t) ∈ (contract nativeSignature g p n .lam .dupNeg nativePatch).nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(k,t),mem,rfl⟩)
  refine ⟨by omega,born 2 _ (by decide),born 3 _ (by decide),rfl,rfl,?_⟩
  apply (FanNativeWires.wire_iff reg pair (.inr rfl) (native_patch false) _ _).mpr
  exact .inl ⟨_,_,wire,by simp [FanNativeWires.route],by simp [FanNativeWires.route]⟩

def frontLabel (q : Request) (obj : Record) (s : LamSide) : Label := .front q <|
  match obj with
  | some (.syntax h) => some (h,s)
  | _ => none

/-- Both native fronts retain the complete requesting cut, and the lambda
    label determines the optional binder/body anchor. -/
theorem front_labels (read : fan.bind Label.request = some q) (obj : Record) :
    localNewborn .lam .dupNeg obj fan nativePatch 2 = some (frontLabel q obj .binder) ∧
    localNewborn .lam .dupNeg obj fan nativePatch 3 = some (frontLabel q obj .body) := by
  change ((fan.bind Label.request).bind fun r => GroupedRequestOrigins.spread nativePatch false .lam r obj 2) = _ ∧
    ((fan.bind Label.request).bind fun r => GroupedRequestOrigins.spread nativePatch false .lam r obj 3) = _
  rw [read]
  cases obj with
  | none => exact ⟨rfl,rfl⟩
  | some l => cases l <;> exact ⟨rfl,rfl⟩

private def copyPatch (obj fan : Record) : S8S10.Patch Record Empty :=
  ⟨decorate nativePatch (fun slot _ => localNewborn .lam .dupNeg obj fan nativePatch slot),
    some (actionOf .lam .dupNeg false)⟩

def afterCopy (g : Net Node) (p n : Nat) (obj fan : Record) : Net Node :=
  contract (cellSignature Record Empty) g p n (.core .lam obj) (.core .dupNeg fan) (copyPatch obj fan).rhs

private theorem next_erase (g : Net Node) : (erase g).nextId = g.nextId := by
  obtain ⟨ns,ws⟩ := g
  induction ns with
  | nil => rfl
  | cons hd tl ih =>
    change max (hd.1+1) ((erase ⟨tl,ws⟩).nextId) = max (hd.1+1) (Net.nextId ⟨tl,ws⟩)
    rw [ih]

private theorem physical_lookups (g : Net Node) (p n : Nat) (obj fan : Record)
    (read : fan.bind Label.request = some q) (s : LamSide) :
    (afterCopy g p n obj fan).nodes.lookup (g.nextId + (if s = .binder then 2 else 3)) =
      some (.core (if s = .binder then .dupPos else .dupNeg) (some (frontLabel q obj s))) := by
  let residents := g.nodes.filter (fun e => e.1 != p && e.1 != n)
  let labelAt := fun slot => localNewborn .lam .dupNeg obj fan nativePatch slot
  let born : List (Nat × Node) := [(g.nextId+0,.core .lam (labelAt 0)),(g.nextId+1,.core .lam (labelAt 1)),
    (g.nextId+2,.core .dupPos (labelAt 2)),(g.nextId+3,.core .dupNeg (labelAt 3))]
  change (residents ++ born).lookup _ = _
  have fresh (k : Nat) : residents.lookup (g.nextId+k) = none := by
    apply List.lookup_eq_none_iff.mpr
    intro e mem
    exact bne_iff_ne.mpr (g.fresh_disjoint (List.mem_filter.mp mem).1 k).symm
  rw [List.lookup_append,fresh,Option.none_or]
  obtain ⟨pos,neg⟩ := front_labels read obj
  have ne (k : Nat) : (g.nextId + (k+1) == g.nextId) = false := beq_eq_false_iff_ne.mpr (by omega)
  cases s <;> simp [born,labelAt,List.lookup_cons,pos,neg,ne 0,ne 1,ne 2]

structure Realized (g : Net Node) (p n : Nat) (obj fan : Record) (q : Request) : Prop where
  fired : Fire machine (graphOf g) ⟨some (actionOf .lam .dupNeg false),0⟩ (graphOf (afterCopy g p n obj fan))
  active : ActiveAt (cellSignature Record Empty) (afterCopy g p n obj fan) (g.nextId+2) (g.nextId+3)
    (.core .dupPos (some (frontLabel q obj .binder))) (.core .dupNeg (some (frontLabel q obj .body)))
  positive : (afterCopy g p n obj fan).nodes.lookup (g.nextId+2) = some (.core .dupPos (some (frontLabel q obj .binder)))
  negative : (afterCopy g p n obj fan).nodes.lookup (g.nextId+3) = some (.core .dupNeg (some (frontLabel q obj .body)))

theorem physical_step (reg : FanNativeWires.Regular (erase g))
    (pair : ActiveAt (cellSignature Record Empty) g p n (.core .lam obj) (.core .dupNeg fan))
    (wire : g.HasWire (.port p 1) (.port p 2)) (read : fan.bind Label.request = some q) :
    Realized g p n obj fan q := by
  have raw : ActiveAt nativeSignature (erase g) p n .lam .dupNeg :=
    ⟨pair.1,List.mem_map.mpr ⟨_,pair.2.1,rfl⟩,List.mem_map.mpr ⟨_,pair.2.2.1,rfl⟩,pair.2.2.2⟩
  have connected := (native_active reg raw wire).2.2.2.2.2
  have same : (afterCopy g p n obj fan).wires =
      (contract nativeSignature (erase g) p n .lam .dupNeg nativePatch).wires := by
    unfold afterCopy contract
    rw [next_erase]
    rfl
  have pos := physical_lookups g p n obj fan read .binder
  have neg := physical_lookups g p n obj fan read .body
  have member {ns : List (Nat × Node)} {id x} (h : ns.lookup id = some x) : (id,x) ∈ ns := by
    obtain ⟨l,r,rfl,_⟩ := List.lookup_eq_some_iff.mp h
    simp
  refine ⟨?_,⟨by omega,member pos,member neg,rfl,rfl,?_⟩,pos,neg⟩
  · exact Fire.fire (patch := copyPatch obj fan) pair rfl
  · unfold Net.HasWire at connected ⊢
    rwa [same,← next_erase]

end S8S10.PortOrigin.IdentityNativeMeeting
