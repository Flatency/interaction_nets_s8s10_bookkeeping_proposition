import S8S10.LazyIdentitySpine

namespace S8S10.LazyNormalOperand

open Compiler (Builder emit)
open IdentityBetaRead (source)
open ConservativeCopyBound (Kind kind Cell color Context Painted normalActions)
open Schedule (Trace Steps Terminal MaximalRun)
open PortOrigin

private def header : Builder :=
  ⟨3,[(2,.lam),(1,.lapp),(0,.nfrcNeg)],
    [(.port 2 1,.port 2 2),(.port 1 2,.port 2 0),(.port 0 0,.port 1 0),(.pin 0,.port 0 1)]⟩

private theorem layout (frozen : A [] = false) (t : Term) :
    let arg := emit A [.arg] (.port 1 1) header t
    compileRoot A (source t) = ⟨arg.1.nodes.reverse,arg.1.wires.reverse⟩ := by
  simp only [compileRoot,rootFragment,source,emit,frozen,Bool.false_eq_true,if_false]
  rfl

private abbrev after (g : Net Tag) :=
  IdentityBetaContext.after (LazyIdentitySpine.rotate g 1 0) 2 g.nextId

/-- The actual rotation and beta expose the whole operand, including
    its native binder-fork paths, before any step within it is taken. -/
theorem first_two (o : Oracle) (frozen : A [] = false) (ht : t.Closed) :
    ∃ a f u, Trace (RefFire o) [a,f] (refInit A (source t)) u ∧ a.action = actionOf .lapp .nfrcNeg false ∧
      f.action = actionOf .lam .app false ∧ u.net = after (compileRoot A (source t)) ∧
      DemandTransparentRead.ReadsRoot u.net t := by
  let g := compileRoot A (source t)
  let arg := emit A [.arg] (.port 1 1) header t
  have eq : g = ⟨arg.1.nodes.reverse,arg.1.wires.reverse⟩ := layout frozen t
  have inside : Compiler.ContainsBuilder g arg.1 := by
    constructor
    · intro _ m; rw [eq]; exact List.mem_reverse.mpr m
    · intro _ m; rw [eq]; exact .inl (List.mem_reverse.mpr m)
  have ext := Compiler.CompiledForks.emit_extends A [.arg] (.port 1 1) header t
  have ns {x} (m : x ∈ header.nodes) := inside.nodes _ (ext.nodes m)
  have ws {w} (m : w ∈ header.wires) := inside.wires _ (ext.wires m)
  have live : ActiveAt nativeSignature g 1 0 .lapp .nfrcNeg :=
    ⟨by decide,ns (by decide),ns (by decide),rfl,rfl,(ws (w := (.port 0 0,.port 1 0)) (by decide)).symm⟩
  apply LazyIdentitySpine.rotate_beta (i := 2) o (compileRoot_wellFormed A _ (IdentityNormalDriver.source_closed ht)) live
  · exact ws (w := (.pin 0,.port 0 1)) (by decide)
  · exact ns (by decide)
  · exact ws (w := (.port 1 2,.port 2 0)) (by decide)
  · exact ws (w := (.port 2 1,.port 2 2)) (by decide)
  · apply Compiler.emit_syntax t A [.arg] _ header _ [] (by simp) (by simp) inside
    intro i sink pending
    exact False.elim (Nat.not_lt_zero i (((Compiler.emit_scoped t 0 ..).mpr ht) _ pending))

private def shadow : Builder := {header with nodes := [(0,.nfrcNeg)]}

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

private theorem monochrome {g rhs : Net Tag} (c : Endpoint → K) (k : K)
    (old : ∀ x y, (x,y) ∈ g.wires → c x = c y)
    (left : ∀ s, c (.port i s) = k) (right : ∀ s, c (.port j s) = k)
    (fresh : ∀ x y, (x,y) ∈ rhs.wires →
      (match ContractWire.newEnd g.nextId x with | .outer e => c e | .socket _ => k) =
      (match ContractWire.newEnd g.nextId y with | .outer e => c e | .socket _ => k)) :
    ∀ x y, (x,y) ∈ (contract nativeSignature g i j a b rhs).wires → c x = c y := by
  let paint : ContractWire.Joint → K | .outer e => c e | .socket _ => k
  have same (e : Endpoint) (z : ContractWire.Joint)
      (h : ContractWire.oldEnd i j a.aux.length e = some z) : paint z = c e := by
    cases e with
    | pin => cases h; rfl
    | port n s =>
      by_cases hi : n = i
      · subst n; cases s <;> simp [ContractWire.oldEnd] at h
        subst z; exact (left _).symm
      by_cases hj : n = j
      · subst n; cases s <;> simp [ContractWire.oldEnd,hi] at h
        subst z; exact (right _).symm
      simp [ContractWire.oldEnd,hi,hj] at h
      subst z; rfl
  exact ContractWire.color_contract paint (fun x y mem u v hx hy =>
    (same x u hx).trans ((old x y mem).trans (same y v hy).symm)) fresh

private theorem post_painted (frozen : A [] = false) (ht : t.Closed) (normal : t.normal = true) :
    ∃ c, Painted (after (compileRoot A (source t))) (fun _ => kind t) c := by
  let g := compileRoot A (source t)
  let k := kind t
  let actual := emit A [.arg] (.port 1 1) header t
  let model := emit A [.arg] (.port 1 1) shadow t
  have eq : g = ⟨actual.1.nodes.reverse,actual.1.wires.reverse⟩ := layout frozen t
  have agrees : IdentityNormalDriver.Agree header shadow := by
    refine ⟨rfl,rfl,?_⟩
    simp [header,shadow]
    grind
  have agreement : IdentityNormalDriver.Agree actual.1 model.1 :=
    (IdentityNormalDriver.agree_emit t A _ _ header shadow agrees).1
  obtain ⟨d,keep,_⟩ := ConservativeCopyBound.emit_normal t normal A [.arg] (.port 1 1) shadow
    (initial k) ⟨by change 1 < 3; decide,rfl⟩
  let c (n : Nat) : ConservativeCopyBound.Cell := if n < g.nextId then d.cells n else .wave false k
  let col := color (fun _ => k) c
  have wf : g.WellFormed nativeSignature [.neg] := compileRoot_wellFormed A _ (IdentityNormalDriver.source_closed ht)
  have oldColor (e : Endpoint) (m : e ∈ FanNativeWires.ends g.wires) :
      col e = color (fun _ => k) d.cells e := by
    cases e with
    | pin => rfl
    | port n s =>
      obtain ⟨_,node,_⟩ := ReachableSlots.of_wf wf m
      simp [col,color,c,g.lt_nextId_of_mem node]
  have wire : ∀ x y, (x,y) ∈ g.wires → col x = col y := by
    intro x y m
    have edge : g.HasWire x y := .inl m
    rw [oldColor x (FanNativeWires.end_of_wire edge),oldColor y (FanNativeWires.end_of_wire edge.symm)]
    rw [eq] at m
    exact (d.wires _ _ (agreement.wires ▸ List.mem_reverse.mp m)).2.2
  have prefixColor (n s : Nat) (h : n < 3) : col (.port n s) = k := by
    by_cases small : n < g.nextId
    · simpa only [col,color,c,if_pos small] using (keep (.port n s) k ⟨h,rfl⟩).2
    · simp [col,color,c,small,Cell.slot]
  have fresh (n s : Nat) : col (.port (g.nextId+n) s) = k := by
    simp [col,color,c,Cell.slot,show ¬g.nextId+n < g.nextId by omega]
  have rotation : ∀ x y, (x,y) ∈ (LazyIdentitySpine.rotate g 1 0).wires → col x = col y := by
    apply monochrome col k wire (fun s => prefixColor 1 s (by decide)) (fun s => prefixColor 0 s (by decide))
    intro x y mem
    simp only [LazyIdentitySpine.patch,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq|eq|eq|eq <;> cases eq <;> simp only [ContractWire.newEnd,fresh]
  refine ⟨c,⟨?_,?_⟩⟩
  · intro n a mem
    change (n,a) ∈ ((LazyIdentitySpine.rotate g 1 0).nodes.filter (fun x => x.1 != 2 && x.1 != g.nextId)) ++ [] at mem
    simp only [List.append_nil,List.mem_filter,Bool.and_eq_true,bne_iff_ne] at mem
    obtain ⟨mr,h2,hb⟩ := mem
    rcases List.mem_append.mp mr with old | born
    · obtain ⟨old,clear⟩ := List.mem_filter.mp old
      have h1 : n ≠ 1 := by
        exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp clear).1
      have tags := g.lt_nextId_of_mem old
      rw [eq] at old
      simpa only [c,if_pos tags] using
        (d.nodes _ _ (agreement.nodes _ _ h2 h1 (List.mem_reverse.mp old))).2
    · obtain ⟨⟨offset,tag⟩,nd,match_⟩ := List.mem_map.mp born
      rcases List.mem_cons.mp nd with a | b
      · cases a; cases match_; simp at hb
      · cases List.mem_singleton.mp b; cases match_
        simp [c,Cell.tag,show ¬g.nextId+1 < g.nextId by omega]
  · apply monochrome col k rotation (fun s => prefixColor 2 s (by decide)) (fun s => fresh 0 s)
    intro x y mem
    change (x,y) ∈ [(.pin 0,.pin 2),(.pin 1,.pin 3)] at mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq; rfl
    · cases List.mem_singleton.mp tail; rfl

private theorem frozen_witness (frozen : A [] = false) (ht : t.Closed) (normal : t.normal = true) :
    let o := FixedReference.oracle false
    ∃ fs u, Trace (RefFire o) fs (refInit A (source t)) u ∧ Terminal (RefStep o) u ∧
      (∀ f ∈ fs, f.action.pairing = none) ∧ fs.length ≤ 6*(compileRoot A (source t)).nodes.length ∧
      ReadsRoot u.net t := by
  let o := FixedReference.oracle false
  have ct := IdentityNormalDriver.source_closed ht
  obtain ⟨a,f,r,start,rot,beta,net,read⟩ := first_two o frozen ht
  obtain ⟨d,paint⟩ := post_painted frozen ht normal
  rw [← net] at paint
  have wf := reference_wellFormed start.steps (compileRoot_wellFormed A _ ct)
  have allowed {gs v} (tail : Trace (RefFire o) gs r v) := (ConservativeCopyBound.painted_trace wf paint tail).1
  have bound {gs v} (tail : Trace (RefFire o) gs r v) :
      ([a,f] ++ gs).length ≤ 6*(compileRoot A (source t)).nodes.length := by
    have zero : AffinePotential.copies (([a,f] ++ gs).map Frame.action) = 0 := by
      apply List.countP_eq_zero.mpr
      intro act mem
      obtain ⟨frame,h,rfl⟩ := List.mem_map.mp mem
      rcases List.mem_cons.mp h with rfl | h
      · rw [rot]; decide
      rcases List.mem_cons.mp h with rfl | h
      · rw [beta]; decide
      · simp [(ConservativeCopyBound.normal_action_restrictions (allowed tail _ h)).2.2.2.2.2.2.2]
    simpa only [zero,Nat.mul_zero,Nat.add_zero] using AffinePotential.compiled_prefix ct (start.append tail)
  obtain ⟨u,finished⟩ := ReferenceDriver.finish_of_bound (o := o) (r := r)
    (k := 6*(compileRoot A (source t)).nodes.length) (by
      intro n v steps
      obtain ⟨gs,tail,len⟩ := steps.labels
      have b := bound tail
      simp only [List.length_append,List.length_cons,List.length_nil,len] at b
      omega)
  obtain ⟨⟨_,_,steps⟩,halt⟩ := ReferenceDriver.sound finished
  obtain ⟨gs,tail,_⟩ := steps.labels
  refine ⟨_,u,start.append tail,halt,?_,bound tail,?_⟩
  · intro frame hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [rot]; rfl
    rcases List.mem_cons.mp hm with rfl | hm
    · rw [beta]; rfl
    · exact (ConservativeCopyBound.normal_action_restrictions (allowed tail _ hm)).2.1
  · exact (DemandTransparentTerminal.terminal_iff ct (start.append tail).steps halt).mp
      ((DemandSkeletonTransport.read_iff tail wf (fun g mem =>
        NormalInputReadback.preserves _ (allowed tail g mem))).mp read)

theorem prefix_bound (ht : t.Closed) (normal : t.normal = true)
    (run : Steps (RefStep o) k (refInit A (source t)) u) :
    k ≤ 6*(compileRoot A (source t)).nodes.length ∧
      ∀ i j, ¬ActiveAt nativeSignature u.net i j .dupPos .dupNeg := by
  cases marking : A [] with
  | true => exact IdentityNormalDriver.prefix_bound marking ht normal run
  | false =>
    obtain ⟨_,_,path,halt,off,bound,_⟩ := frozen_witness marking ht normal
    obtain ⟨_,prefix_,len⟩ := run.labels
    obtain ⟨_,short,absent⟩ := FanFreeDescent.no_exposed
      (compileRoot_wellFormed A _ (IdentityNormalDriver.source_closed ht)) path halt off prefix_
    exact ⟨len ▸ Nat.le_trans short bound,absent⟩

/-- Every terminal under every placement and every fan oracle reads the
    original closed normal operand. The operand may contain nonlinear binders. -/
theorem terminal_iff (ht : t.Closed) (normal : t.normal = true)
    (run : Steps (RefStep o) k (refInit A (source t)) u) (stop : Terminal (RefStep o) u) :
    ReadsRoot u.net v ↔ t = v := by
  cases marking : A [] with
  | true => exact IdentityNormalDriver.terminal_iff marking ht normal run stop
  | false =>
    obtain ⟨_,s,path,halt,off,_,read⟩ := frozen_witness marking ht normal
    obtain ⟨u',_,out,_,same,_⟩ := FanFreeDescent.maximal
      (compileRoot_wellFormed A _ (IdentityNormalDriver.source_closed ht)) path halt off (MaximalRun.finite run stop)
    obtain rfl : u = u' := (Prod.mk.inj (Option.some.inj out)).2
    have ordinary : GraphReadsRoot (graphOf u.net) t := same.symm ▸ (show GraphReadsRoot (graphOf s.net) t from read)
    exact ⟨ReadsRoot.unique ordinary,fun eq => eq ▸ ordinary⟩

theorem driver_finishes (o : Oracle) (A : Placement) (ht : t.Closed) (normal : t.normal = true) :
    ∃ u, ReferenceDriver.finish? o (6*(compileRoot A (source t)).nodes.length) (refInit A (source t)) = some u :=
  ReferenceDriver.finish_of_bound (fun _ _ run => (prefix_bound ht normal run).1)

theorem driver_iff (ht : t.Closed) (normal : t.normal = true)
    (done_ : ReferenceDriver.finish? o k (refInit A (source t)) = some u) :
    AmbientCopySpec.reference.denotes u v ↔ t = v := by
  obtain ⟨⟨_,_,run⟩,halt⟩ := ReferenceDriver.sound done_
  exact AmbientCopySpec.of_ordinary ((terminal_iff ht normal run halt).mpr rfl)

theorem driver_sound (ht : t.Closed) (normal : t.normal = true)
    (done_ : ReferenceDriver.finish? o k (refInit A (source t)) = some u) :
    ∃ v, AmbientCopySpec.reference.denotes u v ∧ Quot.mk Term.Beta (source t) = Quot.mk Term.Beta v :=
  ⟨t,(driver_iff ht normal done_).mpr rfl,Quot.sound (Term.Beta.contract (.var 0) t)⟩

theorem bounded_copies (A : Placement) (ht : t.Closed) (normal : t.normal = true) :
    FrontCopyFanRefinement.BoundedCopies A (source t) := by
  obtain ⟨u,done_⟩ := driver_finishes FrontCopyFanHistory.compareRequests A ht normal
  exact (FrontCopyFanRefinement.halt_iff_bounded_copies (IdentityNormalDriver.source_closed ht) A).mp ⟨_,u,done_⟩

theorem all_schedules (A : Placement) (ht : t.Closed) (normal : t.normal = true) :
    ∃ k ≤ 6*(compileRoot A (source t)).nodes.length, ∃ h,
      Steps (RunStep FrontCopyMachine.implementation) k
        (start FrontCopyMachine.implementation A (source t) (IdentityNormalDriver.source_closed ht)) h ∧
      Terminal (RunStep FrontCopyMachine.implementation) h ∧
      (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
        (start FrontCopyMachine.implementation A (source t) (IdentityNormalDriver.source_closed ht)) out →
        out = some (k,h)) ∧
      ∀ v, AmbientCopySpec.physical h.val v ↔ t = v := by
  obtain ⟨r,done_⟩ := driver_finishes FrontCopyFanHistory.compareRequests A ht normal
  obtain ⟨⟨k,bound,path⟩,halt⟩ := ReferenceDriver.sound done_
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨h,steps,rel⟩ := sim.replay_length (fun e => FrontCopyMachine.commit_visible e)
    (sim.initial A (source t) (IdentityNormalDriver.source_closed ht)) path
  have stop := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  exact ⟨k,bound,h,steps,stop,fun _ => Schedule.maximalOutcome sim.diamond steps stop,
    fun v => (sim.observe rel stop v).trans (driver_iff ht normal done_)⟩

end S8S10.LazyNormalOperand
