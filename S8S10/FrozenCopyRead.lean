import S8S10.FanNativeWires
import S8S10.NativeRootReadProjection

namespace S8S10.PortOrigin.FrozenCopyRead

open FanNativeWires (Regular Grid route)
open NativeOrdinaryComponentRead (classify native_view)
open DemandTransparentRead (readAt view)
open RootComponentProjection (RawSocket)

def patch : Net Tag := (nativeRhs false .lapp .dupNeg).getD ⟨[],[]⟩
private def lamPatch : Net Tag := (nativeRhs false .lam .dupNeg).getD ⟨[],[]⟩

theorem native_patch (choice : Bool) : nativeRhs choice .lapp .dupNeg = some patch := by
  cases choice <;> rfl

abbrev output (g : Net Tag) (p n : Nat) := contract nativeSignature g p n .lapp .dupNeg patch
abbrev routed (g : Net Tag) (p n : Nat) := route .lapp p n g.nextId

/-- The old full-context wire calculation for lambda copying only needs the
    arities and the wire lists. Those are identical for frozen applications.
    The actual RHS labels are used separately when traversing the new cells. -/
theorem wires (reg : Regular g) (active : ActiveAt nativeSignature g p n .lapp .dupNeg) (u v : Endpoint) :
    (output g p n).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ routed g p n e = some u ∧ routed g p n d = some v) ∨ Grid g.nextId u v := by
  let mark : Tag → Tag := fun t => if t = .lapp then .lam else t
  have next : (g.mapLabels mark).nextId = g.nextId := by
    clear reg active
    obtain ⟨ns,ws⟩ := g
    induction ns with
    | nil => rfl
    | cons a ns ih => exact congrArg (max (a.1+1)) ih
  have node {i t} (h : (i,t) ∈ g.nodes) : (i,mark t) ∈ (g.mapLabels mark).nodes :=
    List.mem_map_of_mem (f := fun (j,k) => (j,mark k)) h
  have marked : Regular (g.mapLabels mark) := by
    refine ⟨by simpa only [Net.mapLabels,List.map_map,Function.comp_def] using reg.nodes,reg.unique,?_⟩
    intro i k hit
    obtain ⟨t,m,le⟩ := reg.declared hit
    exact ⟨mark t,node m,by cases t <;> exact le⟩
  have cut : ActiveAt nativeSignature (g.mapLabels mark) p n .lam .dupNeg :=
    ⟨active.1,node active.2.1,node active.2.2.1,rfl,rfl,active.2.2.2.2.2⟩
  have old := FanNativeWires.wire_iff marked cut (.inr rfl) (rhs := lamPatch) rfl u v
  have eq : (contract nativeSignature (g.mapLabels mark) p n .lam .dupNeg lamPatch).wires =
      (output g p n).wires := by simp only [output,contract,next]; rfl
  change (_ ∈ _ ∨ _ ∈ _) ↔ _ at old
  rw [eq,next] at old
  have paths : route .lam p n g.nextId = routed g p n := by funext e; cases e <;> rfl
  rw [paths] at old
  exact old

private theorem move (reg : Regular g) (active : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (w : g.HasWire e d) (first : routed g p n e = some u) (second : routed g p n d = some v) :
    (output g p n).HasWire u v := (wires reg active _ _).mpr (.inl ⟨e,d,w,first,second⟩)

private theorem born {g : Net Tag} (m : (i,t) ∈ patch.nodes) : (g.nextId+i,t) ∈ (output g p n).nodes :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun (j,t) => (g.nextId+j,t)) m)

private theorem copy_node (g : Net Tag) (p n : Nat) (b : Bool) :
    (g.nextId+b.toNat,Tag.lapp) ∈ (output g p n).nodes := by
  apply born
  cases b <;> decide

private theorem front_node (g : Net Tag) (p n : Nat) (j : Bool) :
    (g.nextId+(2+j.toNat),Tag.dupNeg) ∈ (output g p n).nodes := by
  apply born
  cases j <;> decide

private theorem grid_wire (reg : Regular g) (active : ActiveAt nativeSignature g p n .lapp .dupNeg) (b j : Bool) :
    (output g p n).HasWire (.port (g.nextId+b.toNat) (j.toNat+1))
      (.port (g.nextId+(2+j.toNat)) (b.toNat+1)) :=
  (wires reg active _ _).mpr (.inr ⟨b.toNat,j.toNat,by cases b <;> decide,
    by cases j <;> decide,.inl ⟨rfl,rfl⟩⟩)

private theorem layer (reg : Regular g) (w : g.HasWire s (.port i k)) (m : (i,t) ∈ g.nodes) :
    view g s = classify (some t) i k := by
  simp only [native_view,ReadbackSockets.mate_of_wire reg w,ReadbackSockets.label_of_mem reg m]

private theorem unchanged (hp : i ≠ p) (hn : i ≠ n) (s : Nat) :
    routed g p n (.port i s) = some (.port i s) := by simp [routed,route,hp,hn]

private theorem child_route (b : Bool) :
    routed g p n (.port p (b.toNat+1)) = some (.port (g.nextId+(2+b.toNat)) 0) := by
  cases b <;> simp [routed,route]

private theorem arm_route (ne : p ≠ n) (b : Bool) :
    routed g p n (.port n (b.toNat+1)) = some (.port (g.nextId+b.toNat) 0) := by
  cases b <;> simp [routed,route,Ne.symm ne]

private def Children (P : Endpoint → Prop) : Readback.View → Prop
  | .abstraction n => P (.port n 2)
  | .application f a => P f ∧ P a
  | .follow e => P e
  | _ => True

private theorem valid_children (node : (i,t) ∈ g.nodes) (hp : i ≠ p) (hn : i ≠ n) (s : Nat) :
    Children (fun e => RawSocket g e ∧ routed g p n e = some e) (classify (some t) i s) := by
  have good (k : Nat) (le : k ≤ t.aux.length) :
      RawSocket g (.port i k) ∧ routed g p n (.port i k) = some (.port i k) :=
    ⟨⟨t,node,le⟩,unchanged hp hn k⟩
  cases t <;> rcases s with _|_|_|s <;>
    first | exact True.intro | exact ⟨good _ (by decide),good _ (by decide)⟩ | exact good _ (by decide)

private theorem other_unique (reg : Regular g) (w : g.HasWire x y) (v : g.HasWire x z) : y = z :=
  Option.some.inj ((ReadbackSockets.mate_of_wire reg w).symm.trans (ReadbackSockets.mate_of_wire reg v))

private theorem aux_of (reg : Regular g) (node : (i,t) ∈ g.nodes) (w : g.HasWire s (.port i k))
    (nz : k ≠ 0) : ∃ b : Bool, k = b.toNat + 1 := by
  have le := FanNativeWires.slot_of_wire reg node w.symm
  have width : t.aux.length ≤ 2 := by cases t <;> decide
  by_cases one : k = 1
  · exact ⟨false,one⟩
  · exact ⟨true,by change k = 2; omega⟩

private theorem arm_views (reg : Regular g) (cut : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (after : Regular (output g p n)) (b : Bool) (w : g.HasWire s (.port n (b.toNat+1)))
    (transport : routed g p n s = some z) :
    view g s = .follow (.port n 0) ∧
    view g (.port n 0) = .application (.port p 2) (.port p 1) ∧
    view (output g p n) z = .application (.port (g.nextId+b.toNat) 2) (.port (g.nextId+b.toNat) 1) ∧
    ∀ j : Bool, view (output g p n) (.port (g.nextId+b.toNat) (j.toNat+1)) =
      .follow (.port (g.nextId+(2+j.toNat)) 0) := by
  have here := move reg cut w transport (arm_route cut.1 b)
  refine ⟨?_,layer reg cut.2.2.2.2.2.symm cut.2.1,layer after here (copy_node g p n b),?_⟩
  · cases b <;> exact layer reg w cut.2.2.1
  · intro j
    have v := layer after (grid_wire reg cut b j) (front_node g p n j)
    cases b <;> exact v

/-- For every routed socket, environment and traversal depth, the actual
    frozen copy gives the same read. Crossing a fan and then a frozen
    application becomes crossing its copy and one of its two child fans.
    This also covers shared subgraphs, internal auxiliary wires and cycles. -/
theorem at_fuel (wf : g.WellFormed nativeSignature [pol]) (cut : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (fuel : Nat) (env : List Nat) (valid : RawSocket g e) (transport : routed g p n e = some z) :
    readAt (output g p n) fuel env z = readAt g fuel env e := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (native_patch false)))
  induction fuel using Nat.strongRecOn generalizing env e z with
  | ind fuel ih =>
    cases fuel with
    | zero => rfl
    | succ k =>
      obtain ⟨target,w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin i =>
        have s := ReadbackSockets.mate_of_wire reg w
        have t := ReadbackSockets.mate_of_wire after (move reg cut w transport (show routed g p n (.pin i) = _ from rfl))
        simp only [readAt,native_view,s,t]
      | port i slot =>
        by_cases obj : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := other_unique reg w.symm cut.2.2.2.2.2
            simp [eq,routed,route,Ne.symm cut.1] at transport
          obtain ⟨b,rfl⟩ := aux_of reg cut.2.1 w nz
          have old := layer reg w cut.2.1
          have newPort := move reg cut w transport (child_route b)
          have newView := layer after newPort (front_node g p n b)
          cases b <;> simp only [readAt,old,newView] <;> rfl
        · by_cases fan : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq,routed,route] at transport
            obtain ⟨b,rfl⟩ := aux_of reg cut.2.2.1 w nz
            obtain ⟨oldArm,oldApp,newApp,newArms⟩ := arm_views reg cut after b w transport
            have fnArm := newArms true
            have argArm := newArms false
            change view _ (.port _ 2) = .follow (.port (g.nextId+3) 0) at fnArm
            change view _ (.port _ 1) = .follow (.port (g.nextId+2) 0) at argArm
            cases k with
            | zero => simp only [readAt,oldArm,newApp,Option.bind_none]
            | succ k =>
              have fn := ih k (by omega) env (show RawSocket g (.port p 2) from ⟨.lapp,cut.2.1,by decide⟩)
                (child_route (n := n) true)
              have arg := ih k (by omega) env (show RawSocket g (.port p 1) from ⟨.lapp,cut.2.1,by decide⟩)
                (child_route (n := n) false)
              change readAt _ k env (.port (g.nextId+3) 0) = readAt g k env (.port p 2) at fn
              change readAt _ k env (.port (g.nextId+2) 0) = readAt g k env (.port p 1) at arg
              simp only [readAt,oldArm,oldApp,newApp,fnArm,argArm,fn,arg]
          · obtain ⟨tag,live,_⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have old := layer reg w live
            have newPort := move reg cut w transport (unchanged obj fan slot)
            have newView := layer after newPort (contract_retains_node live obj fan)
            have sub := valid_children live obj fan slot
            simp only [readAt,old,newView]
            cases v : classify (some tag) i slot with
            | stuck | binder => rfl
            | abstraction j =>
              rw [v] at sub
              exact congrArg (Option.map Term.lam) (ih k (Nat.lt_succ_self k) (j :: env) sub.1 sub.2)
            | application f a =>
              rw [v] at sub
              simp only [ih k (Nat.lt_succ_self k) env sub.1.1 sub.1.2,
                ih k (Nat.lt_succ_self k) env sub.2.1 sub.2.2]
            | follow s =>
              rw [v] at sub
              exact ih k (Nat.lt_succ_self k) env sub.1 sub.2

theorem root_at_fuel (wf : g.WellFormed nativeSignature [pol]) (cut : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (fuel : Nat) : readAt (output g p n) fuel [] (.pin 0) = readAt g fuel [] (.pin 0) :=
  at_fuel wf cut fuel [] (show RawSocket g (.pin 0) from rfl) rfl

end S8S10.PortOrigin.FrozenCopyRead
