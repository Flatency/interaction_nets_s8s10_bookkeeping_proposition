import S8S10.CompiledForks
import S8S10.FanNativeWires
import S8S10.Problem
import S8S10.PortOriginRelation
import S8S10.ReadbackSockets

namespace S8S10.FrozenHeadBeta

open Compiler
open FanNativeWires
open ContractWire

def source (body arg : Term) := Term.app (.lam body) arg
def initial (body arg : Term) := refInit allLAPP (source body arg)

private structure Layout (g : Net Tag) : Prop where
  root : (0,.nfrcNeg) ∈ g.nodes
  app : (1,.lapp) ∈ g.nodes
  lam : (2,.lam) ∈ g.nodes
  redex : (.port 0 0,.port 1 0) ∈ g.wires
  function : (.port 1 2,.port 2 0) ∈ g.wires

private theorem layout (b x : Term) : Layout (initial b x).net := by
  let prefixB : Builder := ⟨3,[(2,.lam),(1,.lapp),(0,.nfrcNeg)],
    [(.port 1 2,.port 2 0),(.port 0 0,.port 1 0),(.pin 0,.port 0 1)]⟩
  let emitted := emit allLAPP [.fn,.body] (.port 2 2) prefixB b
  let bound := bindTree emitted.1 (.port 2 1) (binderSinks emitted.2)
  let complete := emit allLAPP [.arg] (.port 1 1) bound x
  have body := CompiledForks.emit_extends allLAPP [.fn,.body] (.port 2 2) prefixB b
  have bind := CompiledForks.bind_extends emitted.1 (.port 2 1) (binderSinks emitted.2)
  have arg := CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) bound x
  have ns {z} (h : z ∈ prefixB.nodes) : z ∈ complete.1.nodes := arg.nodes (bind.nodes (body.nodes h))
  have ws {z} (h : z ∈ prefixB.wires) : z ∈ complete.1.wires := arg.wires (bind.wires (body.wires h))
  change Layout ⟨complete.1.nodes.reverse,complete.1.wires.reverse⟩
  exact ⟨List.mem_reverse.mpr (ns (by decide)), List.mem_reverse.mpr (ns (by decide)),
    List.mem_reverse.mpr (ns (by decide)), List.mem_reverse.mpr (ws (by decide)),List.mem_reverse.mpr (ws (by decide))⟩

private def rotation := (nativeRhs false .lapp .nfrcNeg).getD default
private def betaPatch := (nativeRhs false .lam .app).getD default

private def plugs (base : Nat) : List Plug :=
  [(0,.port base 1),(1,.port base 0),(2,.port (base+1) 1)]

private def original (g : Net Tag) := g.wires.filterMap (both (oldEnd 1 0 2))
private def inside (base : Nat) : Link := (.outer (.port (base+1) 0),.outer (.port base 2))

private theorem degree (g : Net Tag) (reg : Regular g) (lay : Layout g) (k : Nat) :
    deg (.socket k) (original g) ≤ 1 := by
  let src := if k < 2 then Endpoint.port 1 (k+1) else .port 0 (k-2+1)
  apply Nat.le_trans (deg_both _ _ src _ ?_) ((List.nodup_iff_count.mp reg.unique) src)
  intro e mem eq
  cases e with
  | pin n => simp [oldEnd] at eq
  | port i s =>
    by_cases ip : i = 1
    · subst i
      obtain ⟨t,node,bound⟩ := reg.declared mem
      rw [← reg.tag_eq lay.app node] at bound
      change s ≤ 2 at bound
      have ss : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases ss with rfl|rfl|rfl <;> simp [oldEnd] at eq <;> subst k <;> rfl
    · by_cases inn : i = 0
      · subst i
        cases s with
        | zero => simp [oldEnd] at eq
        | succ s =>
          simp [oldEnd] at eq
          subst k
          simp [src,show ¬2+s < 2 by omega]
      · simp [oldEnd,ip,inn] at eq

private theorem function_after (g : Net Tag) (reg : Regular g) (lay : Layout g) :
    (contract nativeSignature g 1 0 .lapp .nfrcNeg rotation).HasWire (.port 2 0) (.port g.nextId 0) := by
  let b := g.nextId
  let frame := inside b :: original g
  let patch := rotation.wires.map (fun (u,v) => (newEnd b u,newEnd b v))
  let holes := (plugs b).map Prod.fst
  have reorder : (original g ++ patch).Perm (frame ++ (plugs b).map linkPlug) := by
    let x := linkPlug (0,.port b 1)
    let y := linkPlug (1,.port b 0)
    let z := linkPlug (2,.port (b+1) 1)
    change (original g ++ [x,y,inside b,z]).Perm (inside b :: (original g ++ [x,y,z]))
    have move : [x,y,inside b,z].Perm (inside b :: [x,y,z]) := List.perm_middle (l₁ := [x,y])
    exact (move.append_left _).trans List.perm_middle
  have eq := (fold_cong (reorder.map pack) holes).trans
    (simple_fold (plugs b) (by change ([0,1,2] : List Nat).Nodup; decide) frame (fun k => by simpa [frame,inside,deg] using degree g reg lay k))
  have old : (.socket 1,Joint.outer (.port 2 0)) ∈ original g :=
    List.mem_filterMap.mpr ⟨_,lay.function,rfl⟩
  have out : ((Endpoint.port b 0),.port 2 0) ∈ ((frame.map (relink (plugAll (plugs b)))).filterMap leave) := by
    apply List.mem_filterMap.mpr
    refine ⟨_,List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ old,rfl⟩,?_⟩
    rfl
  have other := (remote_mem (.port 2 0) (.port b 0) _).mpr (Or.inr out)
  exact (remote_mem (.port 2 0) (.port b 0) _).mp ((remote_cong eq _).mem_iff.mpr other)

def base (b x : Term) := (initial b x).net.nextId

def rotationEvent (b x : Term) : Frame := ⟨(initial b x).net,1,0,actionOf .lapp .nfrcNeg false⟩

def rotated (b x : Term) : RefState :=
  ⟨contract nativeSignature (initial b x).net 1 0 .lapp .nfrcNeg rotation,[rotationEvent b x]⟩

def betaEvent (b x : Term) : Frame := ⟨(rotated b x).net,2,base b x,actionOf .lam .app false⟩

def afterBeta (b x : Term) : RefState :=
  ⟨contract nativeSignature (rotated b x).net 2 (base b x) .lam .app betaPatch,
   [betaEvent b x,rotationEvent b x]⟩

private theorem compiled_regular (closed : (source b x).Closed) : Regular (initial b x).net :=
  Regular.of_wellFormed (compileRoot_wellFormed allLAPP _ closed)

private theorem lookup_node {ns : List (Nat × Tag)} (hu : (ns.map Prod.fst).Nodup)
    (inside : (k,t) ∈ ns) : ns.lookup k = some t := by
  induction ns with
  | nil => contradiction
  | cons hd ns ih =>
    obtain ⟨id,tag⟩ := hd
    rcases List.mem_cons.mp inside with eq | mem
    · cases eq; simp
    · obtain ⟨absent,tail⟩ := List.nodup_cons.mp hu
      have ne : k ≠ id := fun eq => absent (eq ▸ List.mem_map_of_mem (a := (k,t)) (f := Prod.fst) mem)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,ih tail mem]

/-- Resolve the principal of the original suspended application and the lambda
    on its function wire to the application and function paths of the source. -/
theorem source_locations (closed : (source b x).Closed) :
    let loc := PortOrigin.syntaxLocations (initial b x).net [] (.port 0 0) (source b x)
    loc.lookup (.application 1) = some [] ∧ loc.lookup (.lambda 2) = some [.fn] := by
  let g := (initial b x).net
  have l := layout b x
  have reg := compiled_regular closed
  have w : Readback.mate g (.port 0 0) = some (.port 1 0) := ReadbackSockets.mate_of_wire reg (.inl l.redex)
  have f : Readback.mate g (.port 1 2) = some (.port 2 0) := ReadbackSockets.mate_of_wire reg (.inl l.function)
  have lab : g.nodes.lookup 1 = some .lapp := lookup_node reg.nodes l.app
  have fn : g.nodes.lookup 2 = some .lam := lookup_node reg.nodes l.lam
  change (PortOrigin.syntaxLocations g [] (.port 0 0) (source b x)).lookup _ = _ ∧
    (PortOrigin.syntaxLocations g [] (.port 0 0) (source b x)).lookup _ = _
  simp [source,PortOrigin.syntaxLocations,w,f,lab,fn,List.lookup_cons] <;> rfl

theorem rotation_active (b x : Term) : ActiveAt nativeSignature (initial b x).net 1 0 .lapp .nfrcNeg :=
  let l := layout b x
  ⟨by decide,l.app,l.root,rfl,rfl,.inr l.redex⟩

theorem beta_active (closed : (source b x).Closed) :
    ActiveAt nativeSignature (rotated b x).net 2 (base b x) .lam .app := by
  have l := layout b x
  have greater := (initial b x).net.lt_nextId_of_mem l.lam
  refine ⟨Nat.ne_of_lt greater,contract_retains_node l.lam (by decide) (by decide),?_,rfl,rfl,?_⟩
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨(0,.app),by decide,rfl⟩)
  · exact function_after _ (compiled_regular closed) l

/-- Two actual reference firings with their exact source principals, patches,
    allocations, and logged post-states. Neither action consults a fan answer. -/
theorem two_firings (o : Oracle) (closed : (source b x).Closed) :
    RefFire o (initial b x) (rotationEvent b x) (rotated b x) ∧
    RefFire o (rotated b x) (betaEvent b x) (afterBeta b x) := by
  have rot : nativeRhs (o (initial b x) 1 0) .lapp .nfrcNeg = some rotation := by
    cases o (initial b x) 1 0 <;> rfl
  have beta : nativeRhs (o (rotated b x) 2 (base b x)) .lam .app = some betaPatch := by
    cases o (rotated b x) 2 (base b x) <;> rfl
  exact ⟨RefFire.fire (rotation_active b x) rot,RefFire.fire (beta_active closed) beta⟩

/-- The suspended syntax of the root consumes precisely one native beta. -/
theorem trace (o : Oracle) (closed : (source b x).Closed) :
    Schedule.Trace (RefFire o) [rotationEvent b x,betaEvent b x] (initial b x) (afterBeta b x) ∧
    (source b x).Beta (b.instantiate x) := by
  obtain ⟨r,f⟩ := two_firings o closed
  exact ⟨.cons r (.cons f .nil),.contract b x⟩

/-- At this intermediate state the root demand is still in place.
    Looking inside it reads the substituted syntax, including a shared
    variable and a use underneath another binder, in these concrete cases. -/
theorem substitution_examples :
    let i := Term.lam (.var 0)
    ∀ body ∈ [Term.var 0, .app (.var 0) (.var 0), .lam (.app (.var 1) (.var 0)), .lam (.var 0)],
      Readback.readInput (afterBeta body i).net 6 = some (body.instantiate i) := by
  intro i body mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> dsimp only [i] <;> decide +kernel

end S8S10.FrozenHeadBeta
