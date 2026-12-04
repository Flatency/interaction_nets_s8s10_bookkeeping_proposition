import S8S10.IdentityOperandReduction
import S8S10.FrontCopyAddressReplay
import S8S10.IdentityForkPhysicalPorts
import S8S10.FrontCopyFanRefinement

namespace S8S10.PortOrigin.IdentityOperandDecorated

open IdentityOperandReduction (program operandPlacement Transport)
open GroupedRequestMachine (Node Record seed decorate init)
open FrontCopyReplay (Labels records decode)
open FrontCopyAddressMap (record)
open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)
open GroupedReferenceProjection (charge)

abbrev up (p : Source.Addr) : Source.Addr := .arg :: p

structure SeedRelation (A : Placement) (t : Term) : Prop where
  root : seed A (program t) 0 .nfrcNeg = record up (seed (operandPlacement A) t 0 .nfrcNeg)
  operand : ∀ {n a}, 0 < n → (n,a) ∈ (compileRoot (operandPlacement A) t).nodes →
    seed A (program t) (n+2) a = record up (seed (operandPlacement A) t n a)

private theorem resident (g : Net Tag) (lab : Labels) :
    (n,Cell.core a v) ∈ (decorate g lab).nodes ↔ (n,a) ∈ g.nodes ∧ lab n a = v := by
  constructor
  · intro hit
    obtain ⟨⟨i,b⟩,mem,eq⟩ := List.mem_map.mp hit
    cases eq
    exact ⟨mem,rfl⟩
  · rintro ⟨mem,rfl⟩
    exact List.mem_map_of_mem (f := fun (i,b) => (i,Cell.core b (lab i b))) mem

private theorem mapped (g : Net Tag) (lab : Labels) :
    (decorate g lab).mapLabels (FrontCopyAddressMap.node up) = decorate g (fun n a => record up (lab n a)) := by
  cases g
  simp [Net.mapLabels,decorate,List.map_map,Function.comp_def,FrontCopyAddressMap.node]

theorem decorated_eq (geometry : Transport low high d names)
    (wl : low.WellFormed nativeSignature [.neg]) (wh : high.WellFormed nativeSignature [.neg])
    (l h : Labels) (labels : ∀ n a, (n,a) ∈ low.nodes → h (names.name n) a = record up (l n a)) :
    graphOf (decorate high h) = FrontCopyAddressReplay.image up (graphOf (decorate low l)) := by
  change _ = graphOf ((decorate low l).mapLabels (FrontCopyAddressMap.node up))
  rw [mapped]
  symm
  apply IdentityOperandReduction.graph_of_forward (sig := cellSignature Record Empty) (bd := [.neg]) names
      ((GroupedRequestMachine.decorate_wellFormed ..).trans wl)
      ((GroupedRequestMachine.decorate_wellFormed ..).trans wh) _ geometry.wires
  intro n z
  cases z with
  | manager _ m => exact nomatch m
  | core a v =>
    rw [resident,resident]
    constructor
    · rintro ⟨mem,rfl⟩
      exact ⟨(geometry.nodes ..).mp mem,labels _ _ mem⟩
    · rintro ⟨mem,rfl⟩
      have live := (geometry.nodes ..).mpr mem
      exact ⟨live,(labels _ _ live).symm⟩

private theorem initial_records (A : Placement) (ct : t.Closed) : records (refInit A t) = seed A t := by
  simp only [records,FrontCopySeed.seed_eq (r := refInit A t) rfl ct]
  rfl

private theorem physical (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (edge : RefFire compareRequests r f u) :
    Fire FrontCopyMachine.machine (graphOf (FrontCopyReplay.decode r)) (charge f) (graphOf (FrontCopyReplay.decode u)) := by
  obtain ⟨_,run,_⟩ := pre.labels
  obtain ⟨_,g,_,_,rel⟩ := FrontCopyFanRefinement.refinement.replayTrace run
    (FrontCopyFanRefinement.refinement.initial A _ ct)
  exact FrontCopyReplay.native_step ((FrontCopyFanRefinement.fire_iff ct pre).mp edge)
    (FrontCopyAvailability.enabled_total g _ rel.1.2)

private theorem rotate_root (edge : RefFire o r f v) (act : f.action = actionOf .lapp .nfrcNeg false) :
    (r.net.nextId+1,Tag.nfrcNeg) ∈ v.net.nodes ∧
    records v (r.net.nextId+1) .nfrcNeg = records r f.negativeId .nfrcNeg := by
  have upd := IdentityForkPhysicalPorts.records_next edge
  cases edge with
  | @fire i j a b rhs live rule =>
    have ha : a = .lapp := congrArg Action.positive act
    have hb : b = .nfrcNeg := congrArg Action.negative act
    subst a; subst b
    have rule' (bit : Bool) : nativeRhs bit .lapp .nfrcNeg = some LazyIdentitySpine.patch := by cases bit <;> rfl
    obtain rfl := Option.some.inj (rule.symm.trans (rule' _))
    constructor
    · exact List.mem_append_right _ (List.mem_map_of_mem (f := fun (k,a) => (r.net.nextId+k,a))
        (show (1,Tag.nfrcNeg) ∈ LazyIdentitySpine.patch.nodes by decide))
    · rw [upd]
      simp only [FrontCopyReplay.advance,frameOf,if_neg (show ¬ r.net.nextId+1 < r.net.nextId by omega),
        show r.net.nextId+1-r.net.nextId = 1 by omega]
      rfl

def fees (A : Placement) : List Charge :=
  if A [] then [⟨some (actionOf .lam .app false),0⟩]
  else [⟨some (actionOf .lapp .nfrcNeg false),0⟩,⟨some (actionOf .lam .app false),0⟩]

private theorem finish (ct : t.Closed) (seeded : SeedRelation A t)
    (path : Trace (RefFire compareRequests) fs (refInit A (program t)) u)
    (geom : Transport (compileRoot (operandPlacement A) t) u.net d names)
    (demand : records u d .nfrcNeg = records (refInit A (program t)) 0 .nfrcNeg)
    (untouched : ∀ {n a}, 0 < n → (n,a) ∈ (compileRoot (operandPlacement A) t).nodes →
      ∀ f ∈ fs, n+2 ≠ f.positiveId ∧ n+2 ≠ f.negativeId) :
    graphOf (FrontCopyReplay.decode u) = FrontCopyAddressReplay.image up (graphOf (init (operandPlacement A) t)) := by
  have cw : (program t).Closed := ⟨Nat.zero_lt_succ _,ct⟩
  have wl := compileRoot_wellFormed (operandPlacement A) t ct
  apply decorated_eq geom wl (reference_compiled_wellFormed cw path.steps)
  intro n a mem
  cases n with
  | zero =>
    have root : (0,Tag.nfrcNeg) ∈ (compileRoot (operandPlacement A) t).nodes :=
      List.mem_reverse.mpr ((Compiler.CompiledForks.emit_extends (operandPlacement A) [] (.port 0 0)
        IdentityOperandReduction.rootBuilder t).nodes (by decide))
    have eq := (FanNativeWires.Regular.of_wellFormed wl).tag_eq mem root
    subst a
    rw [geom.root,demand,initial_records A cw,seeded.root]
  | succ k =>
    have lo := Nat.zero_lt_succ k
    have old := IdentityOperandReduction.operand_mem A t lo mem
    have kept := (IdentityForkPhysicalPorts.retained path old (untouched lo mem)).2
    rw [geom.shifted lo mem,kept,initial_records A cw,seeded.operand lo mem]

/-- Executing the wrapper steps produces the entire decorated operand graph
    with its source addresses placed below the outer argument. -/
theorem expose (A : Placement) (ct : t.Closed) (seeded : SeedRelation A t) :
    Trace (Fire FrontCopyMachine.machine) (fees A) (graphOf (init A (program t)))
      (FrontCopyAddressReplay.image up (graphOf (init (operandPlacement A) t))) := by
  have cw : (program t).Closed := ⟨Nat.zero_lt_succ _,ct⟩
  rw [← FrontCopyReplay.decode_initial A cw]
  have header := IdentityOperandReduction.compiled_head A t
  cases mode : A [] with
  | true =>
    obtain ⟨f,u,names,edge,p,q,action,geom⟩ := IdentityOperandReduction.eager_names compareRequests A ct mode
    have path : Trace (RefFire compareRequests) [f] (refInit A (program t)) u := .cons edge .nil
    have root := (IdentityForkPhysicalPorts.retained path header.demand (by
      intro x hx; cases List.mem_singleton.mp hx; omega)).2
    have final := finish ct seeded path geom root (by
      intro n a lo mem x hx; cases List.mem_singleton.mp hx; omega)
    rw [← final]
    have run : Trace (Fire FrontCopyMachine.machine) [charge f] _ _ := .cons (physical cw .nil edge) .nil
    simpa [fees,mode,charge,action] using run
  | false =>
    obtain ⟨f,v,e,u,names,edge,step,p,q,i,j,action,second,geom⟩ := IdentityOperandReduction.frozen_names compareRequests A ct mode
    have path : Trace (RefFire compareRequests) [f,e] (refInit A (program t)) u := .cons edge (.cons step .nil)
    have bigger := (compileRoot A (program t)).lt_nextId_of_mem header.fn
    obtain ⟨live,inherit⟩ := rotate_root edge action
    have remain := (IdentityForkPhysicalPorts.retained (Trace.cons step .nil) live (by
      intro x hx; cases List.mem_singleton.mp hx
      change (compileRoot A (program t)).nextId+1 ≠ _ ∧ (compileRoot A (program t)).nextId+1 ≠ _
      omega)).2
    rw [q] at inherit
    have final := finish ct seeded path geom (remain.trans inherit) (by
      intro n a lo mem x hx
      have hi := (compileRoot A (program t)).lt_nextId_of_mem (IdentityOperandReduction.operand_mem A t lo mem)
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · cases List.mem_singleton.mp hx; omega)
    rw [← final]
    have run : Trace (Fire FrontCopyMachine.machine) [charge f,charge e] _ _ :=
      .cons (physical cw .nil edge) (.cons (physical cw (.cons ⟨f,edge⟩ .nil) step) .nil)
    simpa [fees,mode,charge,action,second] using run

end S8S10.PortOrigin.IdentityOperandDecorated
