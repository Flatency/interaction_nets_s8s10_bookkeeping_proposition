import S8S10.FrozenHeadBeta
import S8S10.ContractWirePath
import S8S10.IdentityErasure

namespace S8S10.PortOrigin.ErasingIdentityPrefix

open FrozenHeadBeta (initial base rotated afterBeta)
open ContractWire ContractWire.Connectivity ContractWirePath
open Compiler

abbrev I := Term.lam (.var 0)
abbrev source (t : Term) := FrozenHeadBeta.source I t
abbrev start (t : Term) := initial I t
abbrev beta (t : Term) := afterBeta I t
abbrev resultId (t : Term) := (beta t).net.nextId
abbrev forcePos (t : Term) := resultId t + 1
abbrev forceNeg (t : Term) := resultId t + 2

def spreadPatch := (nativeRhs false .lam .nfrcNeg).getD default
def cancelPatch := (nativeRhs false .nfrcPos .nfrcNeg).getD default
def spreadEvent (t : Term) : Frame := ⟨(beta t).net,3,base I t+1,actionOf .lam .nfrcNeg false⟩
def spread (t : Term) : RefState :=
  ⟨contract nativeSignature (beta t).net 3 (base I t+1) .lam .nfrcNeg spreadPatch,spreadEvent t :: (beta t).past⟩
def cancelEvent (t : Term) : Frame := ⟨(spread t).net,forcePos t,forceNeg t,actionOf .nfrcPos .nfrcNeg false⟩
def after (t : Term) : RefState :=
  ⟨contract nativeSignature (spread t).net (forcePos t) (forceNeg t) .nfrcPos .nfrcNeg cancelPatch,
    cancelEvent t :: (spread t).past⟩
def frames (t : Term) := [FrozenHeadBeta.rotationEvent I t,FrozenHeadBeta.betaEvent I t,spreadEvent t,cancelEvent t]

theorem closed (ct : t.Closed) : (source t).Closed := ⟨Nat.zero_lt_succ _,ct⟩

private theorem retain (w : g.HasWire e f) (he : e.away i j) (hf : f.away i j) :
    (contract sig g i j a b rhs).HasWire e f :=
  w.elim (fun m => .inl (contract_retains_wire m he hf)) (fun m => .inr (contract_retains_wire m hf he))

private abbrev stagedW (g : Net Tag) (i j : Nat) (a : Tag) (rhs : Net Tag) :=
  Walk (staged nativeSignature g i j a rhs)

private theorem oldWire (h : g.HasWire u v)
    (l : oldEnd i j (nativeSignature.aux a).length u = some x)
    (r : oldEnd i j (nativeSignature.aux a).length v = some y) : stagedW g i j a rhs x y := by
  have one {u v} {x y : Joint} (m : (u,v) ∈ g.wires)
      (l : oldEnd i j (nativeSignature.aux a).length u = some x)
      (r : oldEnd i j (nativeSignature.aux a).length v = some y) : stagedW g i j a rhs x y :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(u,v),m,by simp [both,l,r]⟩))
  exact h.elim (fun m => one m l r) (fun m => (one m r l).symm)

private theorem newWire (h : (u,v) ∈ rhs.wires) :
    stagedW g i j a rhs (newEnd g.nextId u) (newEnd g.nextId v) :=
  .edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (u,v) => (newEnd g.nextId u,newEnd g.nextId v)) h))

private theorem born (m : (slot,tag) ∈ rhs.nodes) :
    (g.nextId+slot,tag) ∈ (contract sig g i j a b rhs).nodes :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun (i,a) => (g.nextId+i,a)) m)

private structure InitialPorts (g : Net Tag) : Prop where
  lam : (3,.lam) ∈ g.nodes
  root : g.HasWire (.pin 0) (.port 0 1)
  body : g.HasWire (.port 2 2) (.port 3 0)
  loop : g.HasWire (.port 3 1) (.port 3 2)

private theorem original (t : Term) : InitialPorts (start t).net := by
  let fixed : Builder := ⟨5,[(4,.eraNeg),(3,.lam),(2,.lam),(1,.lapp),(0,.nfrcNeg)],
    [(.port 2 1,.port 4 0),(.port 3 1,.port 3 2),(.port 2 2,.port 3 0),(.port 1 2,.port 2 0),
     (.port 0 0,.port 1 0),(.pin 0,.port 0 1)]⟩
  let arg := emit allLAPP [.arg] (.port 1 1) fixed t
  have ext := CompiledForks.emit_extends allLAPP [.arg] (.port 1 1) fixed t
  change InitialPorts ⟨arg.1.nodes.reverse,arg.1.wires.reverse⟩
  exact ⟨List.mem_reverse.mpr (ext.nodes (by decide)),.inl (List.mem_reverse.mpr (ext.wires (by decide))),
    .inl (List.mem_reverse.mpr (ext.wires (by decide))),.inl (List.mem_reverse.mpr (ext.wires (by decide)))⟩

private abbrev rotRhs := (nativeRhs false .lapp .nfrcNeg).getD default
private abbrev betaRhs := (nativeRhs false .lam .app).getD default

theorem head_lt_base (t : Term) : 3 < base I t := (start t).net.lt_nextId_of_mem (original t).lam

private structure RotPorts (g : Net Tag) (b : Nat) : Prop where
  lam : (3,.lam) ∈ g.nodes
  force : (b+1,.nfrcNeg) ∈ g.nodes
  root : g.HasWire (.pin 0) (.port (b+1) 1)
  out : g.HasWire (.port (b+1) 0) (.port b 2)
  body : g.HasWire (.port 2 2) (.port 3 0)
  loop : g.HasWire (.port 3 1) (.port 3 2)

private theorem rotated_ports (ct : t.Closed) : RotPorts (rotated I t).net (base I t) := by
  let g := (start t).net
  have o := original t
  have wf := compileRoot_wellFormed allLAPP (source t) (closed ct)
  have active := FrozenHeadBeta.rotation_active I t
  have glue := hasWire_iff wf active (nativeRhs_valid _ _ false rotRhs rfl)
  refine ⟨contract_retains_node o.lam (by decide) (by decide),born (rhs := rotRhs) (by decide),?_,?_,
    retain o.body (by simp [Endpoint.away]) (by simp [Endpoint.away]),retain o.loop (by simp [Endpoint.away]) (by simp [Endpoint.away])⟩
  · apply (glue ..).mpr
    refine ⟨by simp,?_⟩
    exact (oldWire o.root rfl rfl).trans (newWire (rhs := rotRhs) (u := .pin 2) (v := .port 1 1) (by decide))
  · exact (glue ..).mpr ⟨by simp,newWire (rhs := rotRhs) (u := .port 1 0) (v := .port 0 2) (by decide)⟩

structure BetaPorts (g : Net Tag) (b : Nat) : Prop where
  lam : (3,.lam) ∈ g.nodes
  force : (b+1,.nfrcNeg) ∈ g.nodes
  root : g.HasWire (.pin 0) (.port (b+1) 1)
  principal : g.HasWire (.port 3 0) (.port (b+1) 0)
  loop : g.HasWire (.port 3 1) (.port 3 2)

theorem beta_ports (ct : t.Closed) : BetaPorts (beta t).net (base I t) := by
  let b := base I t
  have big : 3 < b := head_lt_base _
  have nei : b ≠ 2 := by omega
  have ne3 : 3 ≠ b := by omega
  have nex : b+1 ≠ 2 := by omega
  have nexb : b+1 ≠ b := by omega
  have rot := rotated_ports ct
  have wf := reference_compiled_wellFormed (closed ct)
    (Schedule.Trace.cons (FrozenHeadBeta.two_firings (fun _ _ _ => false) (closed ct)).1 .nil).steps
  have glue := hasWire_iff wf (FrozenHeadBeta.beta_active (closed ct)) (nativeRhs_valid _ _ false betaRhs rfl)
  refine ⟨contract_retains_node rot.lam (by decide) ne3,contract_retains_node rot.force nex nexb,
    retain rot.root trivial ⟨nex,nexb⟩,?_,retain rot.loop ⟨by decide,ne3⟩ ⟨by decide,ne3⟩⟩
  apply (glue ..).mpr
  refine ⟨by intro eq; have := (Endpoint.port.inj eq).1; change 3 = b+1 at this; omega,?_⟩
  have left : oldEnd 2 b 2 (.port 3 0) = some (.outer (.port 3 0)) := by simp [oldEnd,ne3]
  have right : oldEnd 2 b 2 (.port (b+1) 0) = some (.outer (.port (b+1) 0)) := by simp [oldEnd]; omega
  have aux : oldEnd 2 b 2 (.port b 2) = some (.socket 3) := by simp [oldEnd,nei]
  exact (oldWire rot.body.symm left rfl).trans ((newWire (rhs := betaRhs) (u := .pin 1)
    (v := .pin 3) (by decide)).trans (oldWire rot.out.symm aux right))

theorem spread_active (ct : t.Closed) :
    ActiveAt nativeSignature (beta t).net 3 (base I t+1) .lam .nfrcNeg := by
  have k := head_lt_base t
  have pre := beta_ports ct
  exact ⟨by omega,pre.lam,pre.force,rfl,rfl,pre.principal⟩

theorem spreadStep (o : Oracle) (ct : t.Closed) : RefFire o (beta t) (spreadEvent t) (spread t) :=
  RefFire.fire (spread_active ct) (by cases o (beta t) 3 (base I t+1) <;> rfl)

structure SpreadPorts (g : Net Tag) (d : Nat) : Prop where
  lam : (d,.lam) ∈ g.nodes
  pos : (d+1,.nfrcPos) ∈ g.nodes
  neg : (d+2,.nfrcNeg) ∈ g.nodes
  root : g.HasWire (.pin 0) (.port d 0)
  pair : g.HasWire (.port (d+1) 0) (.port (d+2) 0)
  binder : g.HasWire (.port d 1) (.port (d+1) 1)
  body : g.HasWire (.port d 2) (.port (d+2) 1)

theorem spread_ports (ct : t.Closed) : SpreadPorts (spread t).net (resultId t) := by
  have big := head_lt_base t
  have b3 : base I t ≠ 2 := by omega
  have wf := reference_compiled_wellFormed (closed ct)
    (FrozenHeadBeta.trace (fun _ _ _ => false) (closed ct)).1.steps
  have glue := hasWire_iff wf (spread_active ct) (nativeRhs_valid _ _ false spreadPatch rfl)
  have betaP := beta_ports ct
  refine ⟨born (slot := 0) (rhs := spreadPatch) (by decide), born (rhs := spreadPatch) (by decide),
    born (rhs := spreadPatch) (by decide),?_,?_,?_,?_⟩
  · apply (glue ..).mpr
    have aux : oldEnd 3 (base I t+1) 2 (.port (base I t+1) 1) = some (.socket 2) := by simp [oldEnd,b3]
    exact ⟨by simp,(oldWire betaP.root rfl aux).trans
      (newWire (rhs := spreadPatch) (u := .pin 2) (v := .port 0 0) (by decide))⟩
  · apply (glue ..).mpr
    exact ⟨by simp,((newWire (rhs := spreadPatch) (u := .pin 0) (v := .port 1 0) (by decide)).symm.trans
      (oldWire betaP.loop rfl rfl)).trans
      (newWire (rhs := spreadPatch) (u := .pin 1) (v := .port 2 0) (by decide))⟩
  · exact (glue ..).mpr ⟨by simp,newWire (rhs := spreadPatch) (u := .port 0 1) (v := .port 1 1) (by decide)⟩
  · exact (glue ..).mpr ⟨by simp,newWire (rhs := spreadPatch) (u := .port 0 2) (v := .port 2 1) (by decide)⟩

theorem cancel_active (ct : t.Closed) :
    ActiveAt nativeSignature (spread t).net (forcePos t) (forceNeg t) .nfrcPos .nfrcNeg := by
  have pre := spread_ports ct
  exact ⟨by simp [forcePos,forceNeg],pre.pos,pre.neg,rfl,rfl,pre.pair⟩

theorem cancelStep (o : Oracle) (ct : t.Closed) : RefFire o (spread t) (cancelEvent t) (after t) :=
  RefFire.fire (cancel_active ct) (by cases o (spread t) (forcePos t) (forceNeg t) <;> rfl)

/-- The four real head interactions leave the argument untouched after the
    beta connects it to the eraser. No pairing oracle is consulted. -/
theorem trace (o : Oracle) (ct : t.Closed) :
    Schedule.Trace (RefFire o) (frames t) (refInit allLAPP (source t)) (after t) :=
  let h := FrozenHeadBeta.two_firings o (closed ct)
  .cons h.1 (.cons h.2 (.cons (spreadStep o ct) (.cons (cancelStep o ct) .nil)))

theorem fan_free (f : Frame) (mem : f ∈ frames t) : f.action.pairing = none := by
  simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> rfl

theorem root_ports (ct : t.Closed) : IdentityErasure.AtRoot (after t).net (resultId t) := by
  let d := resultId t
  have posne : d ≠ forcePos t := by simp [forcePos,d]
  have negne : d ≠ forceNeg t := by simp [forceNeg,d]

  have tr := (FrozenHeadBeta.trace (fun _ _ _ => false) (closed ct)).1.append
    (.cons (spreadStep _ ct) .nil)
  have wf := reference_compiled_wellFormed (closed ct) tr.steps
  have glue := hasWire_iff wf (cancel_active ct) (nativeRhs_valid _ _ false cancelPatch rfl)
  have p := spread_ports ct
  refine ⟨contract_retains_node p.lam posne negne,retain p.root trivial ⟨posne,negne⟩,?_⟩
  apply Or.symm
  apply (glue ..).mpr
  have old (k) : oldEnd (forcePos t) (forceNeg t) 1 (.port d k) = some (.outer (.port d k)) := by
    simp [oldEnd,posne,negne]
  have ns : oldEnd (forcePos t) (forceNeg t) 1 (.port (forceNeg t) 1) = some (.socket 1) := by
    simp [oldEnd]
  have ps : oldEnd (forcePos t) (forceNeg t) 1 (.port (forcePos t) 1) = some (.socket 0) := by simp [oldEnd]
  exact ⟨by simp,(oldWire p.binder (old 1) ps).trans
    ((newWire (rhs := cancelPatch) (u := .pin 0) (v := .pin 1) (by decide)).trans
    (oldWire p.body.symm ns (old 2)))⟩

private theorem nextId_upper (g : Net Tag) (up : ∀ n a, (n,a) ∈ g.nodes → n < top) :
    g.nextId ≤ top := by
  obtain ⟨ns,ws⟩ := g
  induction ns with
  | nil => exact Nat.zero_le _
  | cons x ns ih =>
    change max (x.1+1) (Net.nextId (⟨ns,ws⟩ : Net Tag)) ≤ top
    exact Nat.max_le.mpr ⟨up _ _ List.mem_cons_self,ih fun n a m => up n a (List.mem_cons_of_mem _ m)⟩

theorem resultId_eq (ct : t.Closed) : resultId t = base I t + 2 := by
  apply Nat.le_antisymm
  · apply nextId_upper
    intro n a m
    change (n,a) ∈ ((rotated I t).net.nodes.filter _ ++ []) at m
    have fromRot := (List.mem_filter.mp (List.append_nil _ ▸ m)).1
    change (n,a) ∈ ((start t).net.nodes.filter _ ++ [(base I t,.app),(base I t+1,.nfrcNeg)]) at fromRot
    rcases List.mem_append.mp fromRot with old | fresh
    · have low : n < base I t := (start t).net.lt_nextId_of_mem (List.mem_filter.mp old).1
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at fresh
      rcases fresh with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  · exact (beta t).net.lt_nextId_of_mem (beta_ports ct).force

theorem participant_ranges (ct : t.Closed) (f : Frame) (mem : f ∈ frames t) :
    (f.positiveId < 5 ∨ base I t ≤ f.positiveId) ∧ (f.negativeId < 5 ∨ base I t ≤ f.negativeId) := by
  simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨Or.inl (by decide : 1 < 5),Or.inl (by decide : 0 < 5)⟩
  · exact ⟨Or.inl (by decide : 2 < 5),Or.inr (Nat.le_refl _)⟩
  · exact ⟨Or.inl (by decide : 3 < 5),Or.inr (Nat.le_succ _)⟩
  · change (_ ∨ _ ≤ resultId t + 1) ∧ (_ ∨ _ ≤ resultId t + 2)
    rw [resultId_eq ct]
    exact ⟨Or.inr (by omega),Or.inr (by omega)⟩

end S8S10.PortOrigin.ErasingIdentityPrefix
