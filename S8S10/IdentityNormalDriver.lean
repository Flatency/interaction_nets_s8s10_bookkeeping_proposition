import S8S10.FanFreeDescent
import S8S10.IdentityBetaRead
import S8S10.NormalInputReadback

namespace S8S10.IdentityNormalDriver

open Compiler (Builder emit bindTreeAux)
open IdentityBetaRead (source header)
open ConservativeCopyBound (Kind kind Cell color Context Painted normalActions)
open Schedule (Trace Steps Terminal MaximalRun)
open PortOrigin

/-- Emission into two builders can ignore the tags of the two cells that
    the root beta removes. Their wires and the allocator stay synchronized. -/
structure Agree (s u : Builder) : Prop where
  nextId : s.next = u.next
  wires : s.wires = u.wires
  nodes : ∀ n t, n ≠ 2 → n ≠ 1 → (n,t) ∈ s.nodes → (n,t) ∈ u.nodes

private theorem Agree.cell (h : Agree s u) (t : Tag) : Agree (s.cell t) (u.cell t) := by
  refine ⟨congrArg Nat.succ h.nextId,h.wires,?_⟩
  intro n a hi hj mem
  rcases List.mem_cons.mp mem with new | old
  · exact List.mem_cons.mpr (.inl (by simpa [h.nextId] using new))
  · exact List.mem_cons_of_mem _ (h.nodes _ _ hi hj old)

private theorem Agree.link (h : Agree s u) (a b) : Agree (s.link a b) (u.link a b) :=
  ⟨h.nextId,congrArg ((a,b) :: ·) h.wires,h.nodes⟩

private theorem agree_bind (fuel : Nat) (s : Builder) (src : Endpoint) (xs : List Endpoint)
    (fits : xs.length ≤ fuel) {u : Builder} (h : Agree s u) :
    Agree (bindTreeAux fuel s src xs fits) (bindTreeAux fuel u src xs fits) := by
  induction fuel,s,src,xs,fits using bindTreeAux.induct generalizing u with
  | case1 fuel s src _ =>
    cases fuel <;> simpa only [bindTreeAux,h.nextId] using ((h.cell .eraNeg).link src (.port u.next 0))
  | case2 fuel s src x _ => cases fuel <;> exact h.link src x
  | case3 fuel s src a b tail fits xs mid fork seed _ _ left right =>
    simp only [bindTreeAux]
    rw [← h.nextId]
    apply_assumption
    exact right ((h.cell .dupNeg).link src (.port s.next 0))

theorem agree_emit (t : Term) (A : Placement) (path : List Branch) (sink : Endpoint)
    (s u : Builder) (h : Agree s u) :
    Agree (emit A path sink s t).1 (emit A path sink u t).1 ∧
      (emit A path sink s t).2 = (emit A path sink u t).2 := by
  induction t generalizing path sink s u with
  | var => exact ⟨h,rfl⟩
  | lam b ih =>
    simp only [emit,← h.nextId]
    obtain ⟨hb,uses⟩ := ih (path ++ [.body]) (.port s.next 2) _ _
      ((h.cell .lam).link sink (.port s.next 0))
    rw [uses]
    exact ⟨agree_bind _ _ _ _ _ hb,rfl⟩
  | app f x hf hx =>
    simp only [emit,← h.nextId]
    obtain ⟨fn,fu⟩ := hf (path ++ [.fn]) _ _ _ ((h.cell _).link sink _)
    obtain ⟨arg,au⟩ := hx (path ++ [.arg]) (.port s.next 1) _ _ fn
    exact ⟨arg,by rw [fu,au]⟩

private def shadow : Builder := { header with nodes := [(0,.nfrcNeg)] }

private theorem header_agrees : Agree header shadow := by
  refine ⟨rfl,rfl,?_⟩
  simp [header,shadow]
  grind

private def initial (k : Kind) : Context (fun _ => k) shadow where
  cells := fun _ => .wave false k
  nodes := by
    intro n a mem
    cases List.mem_singleton.mp mem
    exact ⟨by decide,rfl⟩
  wires := by
    intro x y m
    simp only [shadow,header,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with eq|eq|eq|eq <;> cases eq <;>
      simp [ConservativeCopyBound.Below,shadow,header,color,Cell.slot]

/-- The four boundary sockets of the beta patch carry the argument's
    constructor kind. Gluing the two patch wires therefore gives the same
    coloring invariant used for a compiled normal term. -/
private theorem post_painted (eager : A [] = true) (normal : t.normal = true) :
    ∃ d, Painted (IdentityBetaContext.after (compileRoot A (source t)) 2 1) (fun _ => kind t) d := by
  let k := kind t
  let actual := emit A [.arg] (.port 1 1) header t
  let model := emit A [.arg] (.port 1 1) shadow t
  let g := compileRoot A (source t)
  have layout : g = ⟨actual.1.nodes.reverse,actual.1.wires.reverse⟩ := IdentityBetaRead.layout eager t
  have agree : Agree actual.1 model.1 := (agree_emit t A _ _ header shadow header_agrees).1
  obtain ⟨d,keep,_⟩ := ConservativeCopyBound.emit_normal t normal A [.arg] (.port 1 1) shadow
    (initial k) ⟨by change 1 < 3; decide,rfl⟩
  let paint : ContractWire.Joint → Kind
    | .outer e => color (fun _ => k) d.cells e
    | .socket _ => k
  have activeColor (n s : Nat) (hn : n < 3) :
      color (fun _ => k) d.cells (.port n s) = k := (keep (.port n s) k ⟨hn,rfl⟩).2
  have prior (e : Endpoint) (z : ContractWire.Joint)
      (hz : ContractWire.oldEnd 2 1 2 e = some z) : paint z = color (fun _ => k) d.cells e := by
    cases e with
    | pin => cases hz; rfl
    | port n s =>
      by_cases h2 : n = 2
      · subst n; cases s <;> simp [ContractWire.oldEnd] at hz
        subst z; exact (activeColor _ _ (by decide)).symm
      by_cases h1 : n = 1
      · subst n; cases s <;> simp [ContractWire.oldEnd] at hz
        subst z; exact (activeColor _ _ (by decide)).symm
      simp [ContractWire.oldEnd,h2,h1] at hz
      subst z; rfl
  refine ⟨d.cells,⟨?_,?_⟩⟩
  · intro n a mem
    change (n,a) ∈ ((g.nodes.filter fun x => x.1 != 2 && x.1 != 1) ++ []) at mem
    simp only [List.append_nil,List.mem_filter,Bool.and_eq_true,bne_iff_ne] at mem
    have live := mem.1
    rw [layout] at live
    exact (d.nodes _ _ (agree.nodes _ _ mem.2.1 mem.2.2 (List.mem_reverse.mp live))).2
  · apply ContractWire.color_contract paint
    · intro u v wire x y hx hy
      rw [prior _ _ hx,prior _ _ hy]
      change (u,v) ∈ g.wires at wire
      rw [layout] at wire
      have m : (u,v) ∈ model.1.wires := agree.wires ▸ List.mem_reverse.mp wire
      exact (d.wires _ _ m).2.2
    · intro u v wire
      change (u,v) ∈ [(.pin 0,.pin 2),(.pin 1,.pin 3)] at wire
      rcases List.mem_cons.mp wire with eq | tail
      · cases eq; rfl
      · cases List.mem_singleton.mp tail; rfl

theorem source_closed (closed : t.Closed) : (source t).Closed :=
  ⟨Nat.zero_lt_succ _,closed⟩

/-- For any oracle, firing the eager root beta first admits an actual terminal
    suffix. The total length has the usual linear bound on native steps.
    The terminal ordinary readback is precisely the normal argument. -/
theorem beta_first (o : Oracle) (eager : A [] = true) (closed : t.Closed) (normal : t.normal = true) :
    ∃ f r fs u, RefFire o (refInit A (source t)) f r ∧ f.action = actionOf .lam .app false ∧
      Trace (RefFire o) fs r u ∧ Terminal (RefStep o) u ∧
      (f :: fs).length ≤ 6 * (compileRoot A (source t)).nodes.length ∧
      (∀ frame ∈ fs, frame.action ∈ normalActions) ∧ ∀ v, ReadsRoot u.net v ↔ t = v := by
  obtain ⟨f,r,step,beta,net,reads⟩ := IdentityBetaRead.compiled_at o eager closed
  obtain ⟨d,paint⟩ := post_painted eager normal
  rw [← net] at paint
  have ct := source_closed closed
  have wf := step.wellFormed (compileRoot_wellFormed A _ ct)
  have allowed {gs v} (path : Trace (RefFire o) gs r v) :=
    (ConservativeCopyBound.painted_trace wf paint path).1
  have bound {gs v} (path : Trace (RefFire o) gs r v) :
      (f :: gs).length ≤ 6 * (compileRoot A (source t)).nodes.length := by
    have noCopies : AffinePotential.copies ((f :: gs).map Frame.action) = 0 := by
      apply List.countP_eq_zero.mpr
      intro a mem
      obtain ⟨frame,h,rfl⟩ := List.mem_map.mp mem
      rcases List.mem_cons.mp h with rfl | rest
      · rw [beta]; decide
      · simp [(ConservativeCopyBound.normal_action_restrictions (allowed path _ rest)).2.2.2.2.2.2.2]
    simpa only [noCopies,Nat.mul_zero,Nat.add_zero] using AffinePotential.compiled_prefix ct (.cons step path)
  obtain ⟨u,done_⟩ := ReferenceDriver.finish_of_bound (o := o) (r := r)
    (k := 6 * (compileRoot A (source t)).nodes.length) (by
      intro n v steps
      obtain ⟨gs,path,len⟩ := steps.labels
      have h := bound path
      simp only [List.length_cons,len] at h
      omega)
  obtain ⟨⟨_,_,run⟩,halt⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,path,_⟩ := run.labels
  refine ⟨f,r,fs,u,step,beta,path,halt,bound path,allowed path,?_⟩
  intro v
  have shape := fun frame mem => NormalInputReadback.preserves _ (allowed path frame mem)
  exact (DemandTransparentTerminal.terminal_iff ct (Trace.cons step path).steps halt).symm.trans
    ((DemandSkeletonTransport.read_iff (v := v) path wf shape).symm.trans (reads v))

/-- On the front-copy machine every maximal physical schedule terminates
    with the same exact length and physical state, even when an internal
    interaction fires before the root beta. The physical observer returns t. -/
theorem all_schedules (eager : A [] = true) (closed : t.Closed) (normal : t.normal = true) :
    ∃ n ≤ 6 * (compileRoot A (source t)).nodes.length, ∃ h,
      Steps (RunStep FrontCopyMachine.implementation) n
        (start FrontCopyMachine.implementation A (source t) (source_closed closed)) h ∧
      Terminal (RunStep FrontCopyMachine.implementation) h ∧
      (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
        (start FrontCopyMachine.implementation A (source t) (source_closed closed)) out → out = some (n,h)) ∧
      ∀ v, AmbientCopySpec.physical h.val v ↔ t = v := by
  obtain ⟨f,r,fs,u,step,_,path,halt,bound,_,reads⟩ :=
    beta_first FrontCopyFanHistory.compareRequests eager closed normal
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨h,run,rel⟩ := sim.replay_length (fun e => FrontCopyMachine.commit_visible e)
    (sim.initial A (source t) (source_closed closed)) (Trace.cons step path).steps
  have stop := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  exact ⟨_,bound,h,run,stop,fun _ => Schedule.maximalOutcome sim.diamond run stop,
    fun v => (sim.observe rel stop v).trans (AmbientCopySpec.of_ordinary ((reads t).mpr rfl))⟩

private theorem fixed_witness (eager : A [] = true) (closed : t.Closed) (normal : t.normal = true) :
    ∃ fs u, Trace (RefFire (FixedReference.oracle false)) fs (refInit A (source t)) u ∧
      Terminal (RefStep (FixedReference.oracle false)) u ∧ (∀ f ∈ fs, f.action.pairing = none) ∧
      fs.length ≤ 6 * (compileRoot A (source t)).nodes.length ∧ ReadsRoot u.net t := by
  obtain ⟨f,r,gs,u,step,beta,path,halt,bound,allowed,reads⟩ :=
    beta_first (FixedReference.oracle false) eager closed normal
  refine ⟨f :: gs,u,.cons step path,halt,?_,bound,(reads t).mpr rfl⟩
  intro frame mem
  rcases List.mem_cons.mp mem with rfl | later
  · rw [beta]; rfl
  · exact (ConservativeCopyBound.normal_action_restrictions (allowed _ later)).2.1

/-- Every native prefix obeys the bound, including prefixes that delay the
    root beta. No paired fan site is even exposed, under any fan oracle. -/
theorem prefix_bound (eager : A [] = true) (closed : t.Closed) (normal : t.normal = true)
    (run : Steps (RefStep o) n (refInit A (source t)) u) :
    n ≤ 6 * (compileRoot A (source t)).nodes.length ∧
      ∀ i j, ¬ ActiveAt nativeSignature u.net i j .dupPos .dupNeg := by
  obtain ⟨fs,_,known,halt,off,bound,_⟩ := fixed_witness eager closed normal
  obtain ⟨gs,path,len⟩ := run.labels
  obtain ⟨_,short,noSite⟩ := FanFreeDescent.no_exposed (compileRoot_wellFormed A _ (source_closed closed))
    known halt off path
  exact ⟨len ▸ Nat.le_trans short bound,noSite⟩

/-- Ordinary readback of every native terminal, for arbitrary scheduling
    and arbitrary history-dependent fan answers. -/
theorem terminal_iff (eager : A [] = true) (closed : t.Closed) (normal : t.normal = true)
    (run : Steps (RefStep o) n (refInit A (source t)) u) (stop : Terminal (RefStep o) u) :
    ReadsRoot u.net v ↔ t = v := by
  obtain ⟨fs,s,known,halt,off,_,reads⟩ := fixed_witness eager closed normal
  obtain ⟨u',_,out,_,same,_⟩ := FanFreeDescent.maximal (compileRoot_wellFormed A _ (source_closed closed))
    known halt off (MaximalRun.finite run stop)
  obtain rfl : u = u' := (Prod.mk.inj (Option.some.inj out)).2
  have ordinary : GraphReadsRoot (graphOf u.net) t := same.symm ▸ (show GraphReadsRoot (graphOf s.net) t from reads)
  exact ⟨ReadsRoot.unique ordinary,fun eq => eq ▸ ordinary⟩

/-- The executable driver succeeds at the explicit budget, for any oracle. -/
theorem driver_finishes (o : Oracle) (eager : A [] = true) (closed : t.Closed) (normal : t.normal = true) :
    ∃ u, ReferenceDriver.finish? o (6 * (compileRoot A (source t)).nodes.length)
      (refInit A (source t)) = some u :=
  ReferenceDriver.finish_of_bound (fun _ _ path => (prefix_bound eager closed normal path).1)

/-- The history-sensitive reference driver may choose a different first pair.
    Every successful execution still denotes exactly the same argument. -/
theorem driver_iff (eager : A [] = true) (closed : t.Closed) (normal : t.normal = true)
    (done_ : ReferenceDriver.finish? o k (refInit A (source t)) = some u) :
    AmbientCopySpec.reference.denotes u v ↔ t = v := by
  obtain ⟨⟨_,_,steps⟩,halt⟩ := ReferenceDriver.sound done_
  exact AmbientCopySpec.of_ordinary ((terminal_iff eager closed normal steps halt).mpr rfl)

/-- The successful-driver conversion obligation for this whole family. -/
theorem driver_sound (eager : A [] = true) (closed : t.Closed) (normal : t.normal = true)
    (done_ : ReferenceDriver.finish? o k (refInit A (source t)) = some u) :
    ∃ v, AmbientCopySpec.reference.denotes u v ∧ Quot.mk Term.Beta (source t) = Quot.mk Term.Beta v :=
  ⟨t,(driver_iff eager closed normal done_).mpr rfl,Quot.sound (Term.Beta.contract (.var 0) t)⟩

end S8S10.IdentityNormalDriver
