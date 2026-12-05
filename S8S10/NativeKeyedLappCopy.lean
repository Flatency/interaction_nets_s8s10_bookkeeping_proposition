import S8S10.FrozenCopyWires
import S8S10.NativeKeyedFanControl
import S8S10.NativeAnnLayerAdapter

/-! Actual frozen-application copying with finite keyed reads. Each old
branch push is moved from before the application to both child entries. -/
namespace S8S10.PortOrigin.NativeKeyedLappCopy
open FrozenCopyRead (patch native_patch output routed wires)
open FanNativeWires (Regular route)
open ContractPolarity (AtSign)
open NativeAnnEntryGeometry (wire_exists wire_flip)
open NativeAnnRetainedLayer (RetainedKeys Survivor action_children)
open NativeBalancedFanRead (rawMove rawRead action)
open NativeReadCorridorTransfer (Children)
open FanContext (push)

/-- Real patch rows and ordered boundary wires; slots 2/3 are the
argument/function negative fronts, respectively. -/
theorem patch_shape : patch =
    ⟨[(0,Tag.lapp),(1,Tag.lapp),(2,Tag.dupNeg),(3,Tag.dupNeg)],
     [(.pin 2,.port 0 0),(.pin 3,.port 1 0),(.pin 0,.port 2 0),(.pin 1,.port 3 0),
      (.port 0 1,.port 2 1),(.port 0 2,.port 3 1),
      (.port 1 1,.port 2 2),(.port 1 2,.port 3 2)]⟩ := rfl

private theorem move (reg : Regular g) (cut : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (w : g.HasWire e d) (first : routed g p n e = some u) (second : routed g p n d = some v) :
    (output g p n).HasWire u v := (wires reg cut _ _).mpr (.inl ⟨e,d,w,first,second⟩)

private theorem copy_node (g : Net Tag) (p n : Nat) (b : Bool) :
    (g.nextId+b.toNat,Tag.lapp) ∈ (output g p n).nodes := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(b.toNat,Tag.lapp),by cases b <;> decide,rfl⟩

private theorem front_node (g : Net Tag) (p n : Nat) (j : Bool) :
    (g.nextId+(2+j.toNat),Tag.dupNeg) ∈ (output g p n).nodes := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(2+j.toNat,Tag.dupNeg),by cases j <;> decide,rfl⟩

private theorem grid_wire (reg : Regular g) (cut : ActiveAt nativeSignature g p n .lapp .dupNeg) (b j : Bool) :
    (output g p n).HasWire (.port (g.nextId+b.toNat) (j.toNat+1))
      (.port (g.nextId+(2+j.toNat)) (b.toNat+1)) :=
  (wires reg cut _ _).mpr (.inr ⟨b.toNat,j.toNat,by cases b <;> decide,
    by cases j <;> decide,.inl ⟨rfl,rfl⟩⟩)

private theorem unchanged (away : e.away p n) : routed g p n e = some e := by
  cases e with
  | pin => rfl
  | port i k => simp [routed,route,away.1,away.2]

private theorem child_route (b : Bool) :
    routed g p n (.port p (b.toNat+1)) = some (.port (g.nextId+(2+b.toNat)) 0) := by
  cases b <;> simp [routed,route]

private theorem arm_route (ne : p ≠ n) (b : Bool) :
    routed g p n (.port n (b.toNat+1)) = some (.port (g.nextId+b.toNat) 0) := by
  cases b <;> simp [routed,route,Ne.symm ne]

private theorem layer [DecidableEq K] (key : Nat → Tag → K)
    (reg : Regular g) (w : g.HasWire e (.port i k)) (node : (i,t) ∈ g.nodes) :
    rawMove g key e ctx = action (some (t,key i t)) i k ctx := by
  simp only [rawMove,ReadbackSockets.mate_of_wire reg w,ReadbackSockets.label_of_mem reg node,Option.map_some]

/-- The single old branch push and both actual new child pushes agree.
No freshness or disjointness of the incoming key stacks is required. -/
theorem arm_layers [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (cut : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (front : ∀ j : Bool, key (g.nextId+(2+j.toNat)) .dupNeg = oldKey n .dupNeg)
    (b : Bool) (w : g.HasWire e (.port n (b.toNat+1)))
    (transport : routed g p n e = some z) (ctx : FanContext.Context K) :
    rawMove g oldKey e ctx = (.follow (.port n 0),push (oldKey n .dupNeg) b ctx) ∧
    rawMove g oldKey (.port n 0) (push (oldKey n .dupNeg) b ctx) =
      (.application (.port p 2) (.port p 1),push (oldKey n .dupNeg) b ctx) ∧
    rawMove (output g p n) key z ctx =
      (.application (.port (g.nextId+b.toNat) 2) (.port (g.nextId+b.toNat) 1),ctx) ∧
    ∀ j : Bool, rawMove (output g p n) key (.port (g.nextId+b.toNat) (j.toNat+1)) ctx =
      (.follow (.port (g.nextId+(2+j.toNat)) 0),push (oldKey n .dupNeg) b ctx) := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (native_patch false)))
  refine ⟨?_,?_,?_,?_⟩
  · rw [layer oldKey reg w cut.2.2.1]
    cases b <;> rfl
  · rw [layer oldKey reg cut.2.2.2.2.2.symm cut.2.1]
    rfl
  · rw [layer key after (move reg cut w transport (arm_route cut.1 b)) (copy_node g p n b)]
    rfl
  · intro j
    rw [layer key after (grid_wire reg cut b j) (front_node g p n j),front j]
    cases b <;> rfl

/-- Exact same-fuel transport at every routed negative entrance, with
arbitrary lexical environment and arbitrary key stacks. Reentry is handled
by strong induction on reader fuel, not excluded by a graph condition. -/
theorem at_fuel [DecidableEq K] {oldKey key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (cut : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (keys : RetainedKeys g p n oldKey key)
    (front : ∀ j : Bool, key (g.nextId+(2+j.toNat)) .dupNeg = oldKey n .dupNeg)
    (fuel : Nat) (env : List Nat) (ctx : FanContext.Context K)
    (valid : AtSign nativeSignature bd g e .neg) (transport : routed g p n e = some z) :
    rawRead (output g p n) key fuel env ctx z = rawRead g oldKey fuel env ctx e := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (native_patch false)))
  induction fuel using Nat.strongRecOn generalizing env ctx e z with
  | ind fuel ih =>
    cases fuel with
    | zero => rfl
    | succ k =>
      obtain ⟨target,w⟩ := wire_exists wf valid
      have positive := wire_flip wf valid w
      cases target with
      | pin i =>
        have oldMate := ReadbackSockets.mate_of_wire reg w
        have newMate := ReadbackSockets.mate_of_wire after (move reg cut w transport rfl)
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,rawMove,oldMate,newMate]
      | port i slot =>
        obtain ⟨tag,node,decl⟩ := positive
        by_cases obj : i = p
        · subst i
          obtain rfl := reg.tag_eq node cut.2.1
          have zero : slot = 0 := by
            cases slot with
            | zero => rfl
            | succ slot => cases slot with
              | zero => contradiction
              | succ slot => cases slot <;> simp [nativeSignature,Tag.aux,Polarity.flip] at decl
          subst slot
          have eq := Option.some.inj ((ReadbackSockets.mate_of_wire reg w.symm).symm.trans
            (ReadbackSockets.mate_of_wire reg cut.2.2.2.2.2))
          subst e
          simp [routed,route,Ne.symm cut.1] at transport
        · by_cases fan : i = n
          · subst i
            obtain rfl := reg.tag_eq node cut.2.2.1
            have arm : ∃ b : Bool, slot = b.toNat+1 := by
              cases slot with
              | zero => contradiction
              | succ slot => cases slot with
                | zero => exact ⟨false,rfl⟩
                | succ slot => cases slot with
                  | zero => exact ⟨true,rfl⟩
                  | succ slot => simp [nativeSignature,Tag.aux,Polarity.flip] at decl
            obtain ⟨b,rfl⟩ := arm
            obtain ⟨oldArm,oldApp,newApp,newArms⟩ := arm_layers wf cut front b w transport ctx
            have fnArm := newArms true
            have argArm := newArms false
            change rawMove _ key (.port (g.nextId+b.toNat) 2) ctx =
              (.follow (.port (g.nextId+3) 0),push (oldKey n .dupNeg) b ctx) at fnArm
            change rawMove _ key (.port (g.nextId+b.toNat) 1) ctx =
              (.follow (.port (g.nextId+2) 0),push (oldKey n .dupNeg) b ctx) at argArm
            cases k with
            | zero => simp only [rawRead,NativeBalancedFanRead.decode.eq_2,oldArm,newApp,NativeBalancedFanRead.decode.eq_1,Option.bind_none]
            | succ k =>
              have fn := ih k (by omega) env (push (oldKey n .dupNeg) b ctx)
                (show AtSign nativeSignature bd g (.port p 2) .neg from ⟨_,cut.2.1,rfl⟩)
                (child_route (n := n) true)
              have arg := ih k (by omega) env (push (oldKey n .dupNeg) b ctx)
                (show AtSign nativeSignature bd g (.port p 1) .neg from ⟨_,cut.2.1,rfl⟩)
                (child_route (n := n) false)
              simp only [rawRead,NativeBalancedFanRead.decode.eq_2,oldArm,oldApp,newApp,fnArm,argArm]
              change NativeBalancedFanRead.decode _ k env _ (.port (g.nextId+3) 0) = _ at fn
              change NativeBalancedFanRead.decode _ k env _ (.port (g.nextId+2) 0) = _ at arg
              rw [fn,arg]
          · have old := layer oldKey reg w node (ctx := ctx)
            have newPort := move reg cut w transport (unchanged ⟨obj,fan⟩)
            have newView := layer key after newPort (contract_retains_node node obj fan) (ctx := ctx)
            rw [← keys i tag node obj fan] at newView
            have sub := action_children (bd := bd) node ⟨obj,fan⟩ decl (oldKey i tag) ctx
            rcases v : action (some (tag,oldKey i tag)) i slot ctx with ⟨view,next⟩
            rw [v] at old newView sub
            cases view with
            | stuck => simp only [rawRead,NativeBalancedFanRead.decode.eq_2,old,newView]
            | binder j => simp only [rawRead,NativeBalancedFanRead.decode.eq_2,old,newView]
            | abstraction j =>
              simp only [rawRead,NativeBalancedFanRead.decode.eq_2,old,newView]
              exact congrArg (Option.map Term.lam) (ih k (by omega) (j::env) next sub.2 (unchanged sub.1))
            | application f a =>
              simp only [rawRead,NativeBalancedFanRead.decode.eq_2,old,newView]
              have hf := ih k (by omega) env next sub.1.2 (unchanged sub.1.1)
              have ha := ih k (by omega) env next sub.2.2 (unchanged sub.2.1)
              simp only [rawRead] at hf ha
              rw [hf,ha]
            | follow s =>
              simp only [rawRead,NativeBalancedFanRead.decode.eq_2,old,newView]
              exact ih k (by omega) env next sub.2 (unchanged sub.1)


/-- All four actual outputs, including the two new LAPPs, record the
same two consumed producers and their distinct native output slots. -/
theorem birth_records (step : RefFire o r f s)
    (rule : f.action.positive = .lapp ∧ f.action.negative = .dupNeg)
    (records : NativeKeyedFanControl.Recorded r) :
    ∃ left right,
      NativeRetainedFanNames.record r f.positiveId .lapp = some left ∧
      NativeRetainedFanNames.record r f.negativeId .dupNeg = some right ∧
      (∀ b : Bool, NativeRetainedFanNames.record s (f.before.nextId+b.toNat) .lapp =
        some (.output f.action b.toNat left right)) ∧
      (∀ j : Bool, NativeRetainedFanNames.record s (f.before.nextId+(2+j.toNat)) .dupNeg =
        some (.output f.action (2+j.toNat) left right)) := by
  cases step with
  | @fire p n a b rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [native_patch] at selected
    cases selected
    obtain ⟨left,hl⟩ := records live.2.1
    obtain ⟨right,hr⟩ := records live.2.2.1
    refine ⟨left,right,hl,hr,?_,?_⟩
    · intro b
      exact NativeKeyedFanControl.record_output (o := o) (RefFire.fire live (native_patch _)) hl hr
        (net := patch) rfl (by cases b <;> rfl)
    · intro j
      exact NativeKeyedFanControl.record_output (o := o) (RefFire.fire live (native_patch _)) hl hr
        (net := patch) rfl (by cases j <;> rfl)

/-- Both negative fronts carry the old request key, as computed by the
actual complete producer history. No key equality is supplied by a client. -/
theorem front_keys (step : RefFire o r f s)
    (rule : f.action.positive = .lapp ∧ f.action.negative = .dupNeg)
    (records : NativeKeyedFanControl.Recorded r) (j : Bool) :
    NativeRetainedFanNames.labelKey s (f.before.nextId+(2+j.toNat)) .dupNeg =
      NativeRetainedFanNames.labelKey r f.negativeId .dupNeg := by
  cases step with
  | @fire p n a b rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [native_patch] at selected
    cases selected
    obtain ⟨left,hl⟩ := records live.2.1
    obtain ⟨right,hr⟩ := records live.2.2.1
    have out := NativeKeyedFanControl.record_output (o := o) (RefFire.fire live (native_patch _)) hl hr
      (net := patch) (slot := 2+j.toNat) (tag := .dupNeg) rfl (by cases j <;> rfl)
    simp only [NativeRetainedFanNames.labelKey,NativeRetainedFanNames.key,
      LampingReadbackConstruction.nativeFan] at *
    simp only [beq_self_eq_true,Bool.or_true,ite_true,out,Option.bind_some]
    simp only [frameOf,hr,Option.bind_some]
    change ((LampingReadbackConstruction.fork right).map (fun v => (v.1,true))).map Prod.fst =
      (LampingReadbackConstruction.fork right).map Prod.fst
    cases LampingReadbackConstruction.fork right <;> rfl

/-- Actual physical copying preserves the whole finite root read at exactly
the same fuel, for any lexical environment and incoming keyed context. -/
theorem fire_root_at_fuel (wf : r.net.WellFormed nativeSignature [.neg])
    (step : RefFire o r f s)
    (rule : f.action.positive = .lapp ∧ f.action.negative = .dupNeg)
    (records : NativeKeyedFanControl.Recorded r)
    (fuel : Nat) (env : List Nat) (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    rawRead s.net (NativeRetainedFanNames.labelKey s) fuel env ctx (.pin 0) =
      rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx (.pin 0) := by
  have front := front_keys step rule records
  have keys := NativeRetainedFanNames.retained_labelKeys step
  cases step with
  | @fire p n a b rhs live selected =>
    obtain ⟨rfl,rfl⟩ := rule
    rw [native_patch] at selected
    cases selected
    exact at_fuel wf live keys front fuel env ctx rfl rfl

/-- No history invariant beyond actual compiled reachability is needed.
In particular this covers intervals where ordinary reading is impossible. -/
theorem compiled_root_at_fuel (closed : source.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A source) r)
    (step : RefFire o r f s)
    (rule : f.action.positive = .lapp ∧ f.action.negative = .dupNeg)
    (fuel : Nat) (env : List Nat) (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    rawRead s.net (NativeRetainedFanNames.labelKey s) fuel env ctx (.pin 0) =
      rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx (.pin 0) :=
  fire_root_at_fuel (reference_compiled_wellFormed closed pre) step rule
    (NativeKeyedFanControl.compiled_recorded closed pre) fuel env ctx

end S8S10.PortOrigin.NativeKeyedLappCopy
