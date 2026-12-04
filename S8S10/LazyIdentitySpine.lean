import S8S10.IdentitySpineDriver

namespace S8S10.LazyIdentitySpine

open Compiler (SyntaxAt Builder)
open IdentitySpineDriver (identity spine)
open Schedule (Trace Steps Terminal MaximalRun)
open ContractWire ContractWire.Connectivity ContractWirePath
open PortOrigin

def patch : Net Tag :=
  ⟨[(0,.app),(1,.nfrcNeg)],[(.pin 0,.port 0 1),(.pin 1,.port 0 0),
    (.port 1 0,.port 0 2),(.pin 2,.port 1 1)]⟩

private theorem rotate_rule (bit : Bool) : nativeRhs bit .lapp .nfrcNeg = some patch := by
  cases bit <;> rfl

abbrev rotate (g : Net Tag) (j d : Nat) := contract nativeSignature g j d .lapp .nfrcNeg patch

private theorem plugged (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g j d .lapp .nfrcNeg)
    (wire : g.HasWire e v) (he : oldEnd j d 2 e = some (.outer e))
    (hv : oldEnd j d 2 v = some (.socket k))
    (plug : (Endpoint.pin k, .port i s) ∈ patch.wires)
    (ne : e ≠ .port (g.nextId+i) s) : (rotate g j d).HasWire e (.port (g.nextId+i) s) := by
  apply (hasWire_iff wf live (nativeRhs_valid _ _ false _ (rotate_rule false)) ..).mpr
  apply And.intro ne
  have frame {u w : Endpoint} {x y : Joint} (m : (u,w) ∈ g.wires)
      (a : oldEnd j d 2 u = some x) (b : oldEnd j d 2 w = some y) :
      Walk (staged nativeSignature g j d .lapp patch) x y :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(u,w),m,by
      change both (oldEnd j d 2) (u,w) = some (x,y)
      simp [both,a,b]⟩))
  have left := wire.elim (fun w => frame w he hv) (fun w => (frame w hv he).symm)
  exact left.trans (.edge (List.mem_append_right _ (List.mem_map_of_mem (f := fun (u,v) =>
    (newEnd g.nextId u,newEnd g.nextId v)) plug)))

private theorem rotate_wire (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g j d .lapp .nfrcNeg) :
    (rotate g j d).HasWire (.port (g.nextId+1) 0) (.port g.nextId 2) := by
  apply (hasWire_iff wf live (nativeRhs_valid _ _ false _ (rotate_rule false)) ..).mpr
  exact ⟨by simp,.edge (List.mem_append_right _ (by simp [ContractInventory.patch,patch,newEnd]))⟩

private theorem retain (wire : g.HasWire p q) (hp : p.away i j) (hq : q.away i j) :
    (contract sig g i j a b rhs).HasWire p q :=
  wire.elim (fun m => .inl (contract_retains_wire m hp hq)) (fun m => .inr (contract_retains_wire m hq hp))

private inductive Cursor (j d base : Nat) : Endpoint → Endpoint → Prop
  | argument : Cursor j d base (.port j 1) (.port base 1)
  | inside (hj : n ≠ j) (hd : n ≠ d) (k) : Cursor j d base (.port n k) (.port n k)

private theorem route (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g j d .lapp .nfrcNeg)
    (cursor : Cursor j d g.nextId s s') (node : (n,tag) ∈ g.nodes)
    (away : n ≠ j ∧ n ≠ d) (wire : g.HasWire s (.port n k)) :
    (rotate g j d).HasWire s' (.port n k) := by
  cases cursor with
  | argument =>
    have lt := g.lt_nextId_of_mem node
    have h := plugged (i := 0) (s := 1) (k := 0) wf live wire.symm
      (by simp [oldEnd,away.1,away.2]) (by simp [oldEnd]) (by decide) (by simp; omega)
    exact h.symm
  | inside a b _ => exact retain wire ⟨a,b⟩ away

private theorem rotate_bound (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g j d .lapp .nfrcNeg)
    (p : Compiler.BinderReadPath g s endPort) (owner : (n,Tag.lam) ∈ g.nodes)
    (eq : endPort = .port n 1) (cursor : Cursor j d g.nextId s s') :
    Compiler.BinderReadPath (rotate g j d) s' endPort := by
  let reg := FanNativeWires.Regular.of_wellFormed wf
  induction p generalizing s' with
  | direct wire =>
    cases eq
    have a : n ≠ j ∧ n ≠ d := by
      constructor
      · rintro rfl; cases reg.tag_eq owner live.2.1
      · rintro rfl; cases reg.tag_eq owner live.2.2.1
    exact .direct (route wf live cursor owner a wire)
  | @via _ _ i _ wire slot fan _ ih =>
    have a : i ≠ j ∧ i ≠ d := by
      constructor
      · rintro rfl; cases reg.tag_eq fan live.2.1
      · rintro rfl; cases reg.tag_eq fan live.2.2.1
    exact .via (route wf live cursor fan a wire) slot (contract_retains_node fan a.1 a.2)
      (ih eq (.inside a.1 a.2 0))

/-- Rotation changes the consumer of the argument but preserves every
    constructor and every lexical binder along its syntax tree. -/
private theorem rotate_argument (wf : g.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature g j d .lapp .nfrcNeg)
    (term : SyntaxAt g env s t) (cursor : Cursor j d g.nextId s s') :
    SyntaxAt (rotate g j d) env s' t := by
  let reg := FanNativeWires.Regular.of_wellFormed wf
  have apart {n : Nat} {a : Tag} (mem : (n,a) ∈ g.nodes) (hj : a ≠ .lapp) (hd : a ≠ .nfrcNeg) :
      n ≠ j ∧ n ≠ d :=
    ⟨fun eq => hj (reg.tag_eq (eq ▸ mem) live.2.1),fun eq => hd (reg.tag_eq (eq ▸ mem) live.2.2.1)⟩
  induction term generalizing s' with
  | var nd lookup node path =>
    have a := apart node (by decide) (by decide)
    exact .var nd lookup (contract_retains_node node a.1 a.2) (rotate_bound wf live path node rfl cursor)
  | lam node wire _ ih =>
    have a := apart node (by decide) (by decide)
    exact .lam (contract_retains_node node a.1 a.2) (route wf live cursor node a wire) (ih (.inside a.1 a.2 _))
  | app node wire _ _ fn arg =>
    have a := apart node (by decide) (by decide)
    exact .app (contract_retains_node node a.1 a.2) (route wf live cursor node a wire)
      (fn (.inside a.1 a.2 _)) (arg (.inside a.1 a.2 _))
  | @lapp sink env f x n node wire _ _ fn arg =>
    have hd : n ≠ d := fun eq => by cases reg.tag_eq (eq ▸ node) live.2.2.1
    have hj : n ≠ j := by
      rintro rfl
      have same := unique_mate reg.unique wire.symm live.2.2.2.2.2
      cases cursor <;> simp_all
    exact .lapp (contract_retains_node node hj hd) (route wf live cursor node ⟨hj,hd⟩ wire)
      (fn (.inside hj hd _)) (arg (.inside hj hd _))

private structure Root (g : Net Tag) (d : Nat) (t : Term) : Prop where
  demand : (d,Tag.nfrcNeg) ∈ g.nodes
  pin : g.HasWire (.pin 0) (.port d 1)
  syntaxAt : SyntaxAt g [] (.port d 0) t

private theorem initial (ht : t.Closed) : Root (compileRoot A t) 0 t := by
  let seed : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
  have ext := Compiler.CompiledForks.emit_extends A [] (.port 0 0) seed t
  exact ⟨List.mem_reverse.mpr (ext.nodes (by simp [seed])),
    .inl (List.mem_reverse.mpr (ext.wires (by simp [seed]))),Compiler.compileRoot_syntax A t ht⟩

private theorem Root.transparent (h : Root g d t) (wf : g.WellFormed nativeSignature boundary) :
    DemandTransparentRead.ReadsRoot g t := by
  let reg := FanNativeWires.Regular.of_wellFormed wf
  obtain ⟨k,seen⟩ := h.syntaxAt.read reg
  refine ⟨_,DemandTransparentRead.root_of_input (g := g) (k := k) ?_⟩
  simpa [Readback.readInput,ReadbackSockets.mate_of_wire reg h.pin,ReadbackSockets.label_of_mem reg h.demand,guard]
    using seen

private theorem beta (o : Oracle) (wf : r.net.WellFormed nativeSignature boundary)
    (win : IdentityBetaRead.Window r.net i j d) (pin : r.net.HasWire (.pin 0) (.port d 1))
    (arg : SyntaxAt r.net [] (.port j 1) t) :
    ∃ f u, RefFire o r f u ∧ f.action = actionOf .lam .app false ∧ Root u.net d t ∧
      u.net.nodes.length + 2 = r.net.nodes.length ∧ u.net = IdentityBetaContext.after r.net i j := by
  let reg := FanNativeWires.Regular.of_wellFormed wf
  have di : d ≠ i := by rintro rfl; cases reg.tag_eq win.demand win.live.2.1
  have dj : d ≠ j := by rintro rfl; cases reg.tag_eq win.demand win.live.2.2.1
  have step := RefFire.fire (oracle := o) (r := r) win.live (IdentityBetaContext.native_patch _)
  have size := (ContractInventory.ordered (ReachableNodeIds.of_wellFormed wf) win.live).length_eq
  refine ⟨_,_,step,rfl,⟨contract_retains_node win.demand di dj,retain pin (by trivial) ⟨di,dj⟩,
    IdentityBetaRead.argument wf win arg⟩,?_,rfl⟩
  change (ContractInventory.residents i j r.net ++ []).length + 2 = _
  simpa [Nat.add_assoc] using size.symm

private theorem activate (o : Oracle) (wf : r.net.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature r.net j d .lapp .nfrcNeg) (pin : r.net.HasWire (.pin 0) (.port d 1))
    (lam : (i,Tag.lam) ∈ r.net.nodes) (fn : r.net.HasWire (.port j 2) (.port i 0))
    (body : r.net.HasWire (.port i 1) (.port i 2))
    (arg : SyntaxAt r.net [] (.port j 1) t) :
    ∃ f u, RefFire o r f u ∧ f.action = actionOf .lapp .nfrcNeg false ∧
      IdentityBetaRead.Window u.net i r.net.nextId (r.net.nextId+1) ∧
      u.net.HasWire (.pin 0) (.port (r.net.nextId+1) 1) ∧
      SyntaxAt u.net [] (.port r.net.nextId 1) t ∧ u.net.nodes.length = r.net.nodes.length ∧
      u.net = rotate r.net j d := by
  let g := r.net
  let reg := FanNativeWires.Regular.of_wellFormed wf
  have ij : i ≠ j := by rintro rfl; cases reg.tag_eq lam live.2.1
  have id' : i ≠ d := by rintro rfl; cases reg.tag_eq lam live.2.2.1
  have lt := g.lt_nextId_of_mem lam
  have step := RefFire.fire (oracle := o) (r := r) live (rotate_rule _)
  have rotated : (g.nextId,Tag.app) ∈ (rotate g j d).nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(0,Tag.app),by decide,rfl⟩)
  have demand : (g.nextId+1,Tag.nfrcNeg) ∈ (rotate g j d).nodes :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(1,Tag.nfrcNeg),by decide,rfl⟩)
  have fn' := plugged (k := 1) (i := 0) (s := 0) wf live fn.symm
    (by simp [oldEnd,ij,id']) (by simp [oldEnd]) (by decide) (by simp; exact Nat.ne_of_lt lt)
  have out := plugged (k := 2) (i := 1) (s := 1) wf live pin rfl
    (by simp [oldEnd,live.1.symm]) (by decide) (by simp)
  have size := (ContractInventory.ordered (ReachableNodeIds.of_wellFormed wf) live).length_eq
  refine ⟨_,_,step,rfl,⟨⟨Nat.ne_of_lt lt,contract_retains_node lam ij id',rotated,rfl,rfl,fn'⟩,
    retain body ⟨ij,id'⟩ ⟨ij,id'⟩,demand,(rotate_wire wf live).symm⟩,
    out,rotate_argument wf live arg .argument,?_,rfl⟩
  change (ContractInventory.residents j d r.net ++ _).length = _
  rw [List.length_append]
  simpa [Nat.add_assoc] using size.symm

private theorem peel (o : Oracle) (n : Nat) (wf : r.net.WellFormed nativeSignature boundary)
    (free : FanFree r.net) (root : Root r.net d (spine n t)) :
    ∃ fs u e, Trace (RefFire o) fs r u ∧ Root u.net e t ∧
      u.net.nodes.length + 2*n = r.net.nodes.length ∧
      (fs.map Frame.action).count (actionOf .lam .app false) = n ∧ fs.length ≤ 2*n := by
  induction n generalizing r d with
  | zero => exact ⟨[],r,d,.nil,root,by simp,by simp,by simp⟩
  | succ n ih =>
    cases root.syntaxAt with
    | app tag out fn arg =>
      rename_i j
      obtain ⟨i,lam,principal,body⟩ := IdentitySpineDriver.identity_ports free fn
      have ij : i ≠ j := by rintro rfl; cases (FanNativeWires.Regular.of_wellFormed wf).tag_eq lam tag
      have win : IdentityBetaRead.Window r.net i _ d :=
        ⟨⟨ij,lam,tag,rfl,rfl,principal.symm⟩,body,root.demand,out.symm⟩
      obtain ⟨f,u,step,action,rt,size,_⟩ := beta o wf win root.pin arg
      obtain ⟨fs,v,e,tail,atRoot,sz,ct,len⟩ := ih (step.wellFormed wf) (free.fire step).1 rt
      exact ⟨f::fs,v,e,.cons step tail,atRoot,by omega,by simp [action,ct],by simp; omega⟩
    | lapp tag out fn arg =>
      rename_i j
      obtain ⟨i,lam,principal,body⟩ := IdentitySpineDriver.identity_ports free fn
      have jd : j ≠ d := by rintro rfl; cases (FanNativeWires.Regular.of_wellFormed wf).tag_eq tag root.demand
      have live : ActiveAt nativeSignature r.net _ d .lapp .nfrcNeg :=
        ⟨jd,tag,root.demand,rfl,rfl,out.symm⟩
      obtain ⟨a,v,activate_,rot,win,pin,arg',same,_⟩ := activate o wf live root.pin lam principal body arg
      obtain ⟨f,u,step,action,rt,size,_⟩ := beta o (activate_.wellFormed wf) win pin arg'
      obtain ⟨fs,v',e,tail,atRoot,sz,ct,len⟩ :=
        ih (step.wellFormed (activate_.wellFormed wf)) ((free.fire activate_).1.fire step).1 rt
      have unequal : actionOf .lapp .nfrcNeg false ≠ actionOf .lam .app false := by decide
      exact ⟨a::f::fs,v',e,.cons activate_ (.cons step tail),atRoot,by omega,
        by simp [action,rot,ct,unequal],by simp; omega⟩

/-- A frozen identity at the demanded root exposes its operand, including
    variables reached via internal binder forks, in two actual native steps. -/
theorem rotate_beta (o : Oracle) (wf : r.net.WellFormed nativeSignature boundary)
    (live : ActiveAt nativeSignature r.net j d .lapp .nfrcNeg) (pin : r.net.HasWire (.pin 0) (.port d 1))
    (lam : (i,Tag.lam) ∈ r.net.nodes) (fn : r.net.HasWire (.port j 2) (.port i 0))
    (body : r.net.HasWire (.port i 1) (.port i 2)) (arg : SyntaxAt r.net [] (.port j 1) t) :
    ∃ a f u, Trace (RefFire o) [a,f] r u ∧ a.action = actionOf .lapp .nfrcNeg false ∧
      f.action = actionOf .lam .app false ∧
      u.net = IdentityBetaContext.after (rotate r.net j d) i r.net.nextId ∧ DemandTransparentRead.ReadsRoot u.net t := by
  obtain ⟨a,v,first,rot,win,out,arg',_,net⟩ := activate o wf live pin lam fn body arg
  obtain ⟨f,u,second,b,root,_,after⟩ := beta o (first.wellFormed wf) win out arg'
  exact ⟨a,f,u,.cons first (.cons second .nil),rot,b,net ▸ after,
    root.transparent (second.wellFormed (first.wellFormed wf))⟩

/-- Expose any closed affine operand at the root under arbitrary marking.
    Each frozen wrapper makes one extra rotation before its beta step. -/
theorem beta_prefix (o : Oracle) (A : Placement) (n : Nat) (ht : t.Closed) (ha : t.Affine) :
    ∃ fs u, Trace (RefFire o) fs (refInit A (spine n t)) u ∧
      (fs.map Frame.action).count (actionOf .lam .app false) = n ∧ fs.length ≤ 2*n ∧
      DemandTransparentRead.ReadsRoot u.net t := by
  have ct := IdentitySpineDriver.closed ht n
  have wf := compileRoot_wellFormed A _ ct
  obtain ⟨fs,u,_,path,root,_,ct',len⟩ := peel o n (r := refInit A (spine n t)) wf
    ((IdentitySpineDriver.affine ha n).fanFree A) (initial ct)
  exact ⟨fs,u,path,ct',len,root.transparent (reference_wellFormed path.steps wf)⟩

private theorem emit_size (A : Placement) (n : Nat) (s : Builder) (path sink) :
    (Compiler.emit A path sink s (spine n identity)).1.nodes.length = s.nodes.length + 2*n + 1 := by
  induction n generalizing s path sink with
  | zero => rfl
  | succ n ih =>
    change (Compiler.emit A (path ++ [.arg]) (.port s.next 1) _ (spine n identity)).1.nodes.length = _
    rw [ih]
    change (s.nodes.length + 2) + 2*n + 1 = _
    omega

theorem compiled_size (A : Placement) (n : Nat) : (compileRoot A (spine n identity)).nodes.length = 2*n+2 := by
  simp only [compileRoot,rootFragment,List.length_reverse,emit_size,List.length_cons,List.length_nil]
  omega

private theorem idClosed : identity.Closed := Nat.zero_lt_succ _
private theorem idAffine : identity.Affine := ⟨trivial,by decide⟩

private theorem fixed_run (A : Placement) (n : Nat) :
    let o := FixedReference.oracle false
    ∃ fs r, Trace (RefFire o) fs (refInit A (spine n identity)) r ∧
      Terminal (RefStep o) r ∧ ReadsRoot r.net identity := by
  let o := FixedReference.oracle false
  have ct := IdentitySpineDriver.closed idClosed n
  have aff := IdentitySpineDriver.affine idAffine n
  have wf := compileRoot_wellFormed A _ ct
  obtain ⟨fs,s,d,beginning,root,size,_,_⟩ := peel o n (r := refInit A (spine n identity)) wf
    (aff.fanFree A) (initial ct)
  have remains : s.net.nodes.length = 2 := by
    change _ = (compileRoot A (spine n identity)).nodes.length at size
    rw [compiled_size] at size
    omega
  obtain ⟨u,finished⟩ := ReferenceDriver.finish_of_bound (o := o) (r := s)
    (k := 6 * (compileRoot A (spine n identity)).nodes.length) (by
      intro k v steps
      obtain ⟨hs,path,len⟩ := steps.labels
      have bound := AffinePotential.affine_steps ct aff (beginning.append path).steps
      simp only [List.length_append,len] at bound
      omega)
  obtain ⟨⟨_,_,suffix⟩,stop⟩ := ReferenceDriver.sound finished
  obtain ⟨hs,tail,_⟩ := suffix.labels
  have atS := reference_wellFormed beginning.steps wf
  have shapes : ∀ f ∈ hs, AffineAdminPatch.shapePreserving f.action.positive f.action.negative = true := by
    cases root.syntaxAt with
    | lam tag _ _ => exact IdentitySpineDriver.two_node_shapes remains root.demand tag tail
  exact ⟨_,u,beginning.append tail,stop,
    (DemandTransparentTerminal.terminal_iff ct (beginning.append tail).steps stop).mp
      ((DemandSkeletonTransport.read_iff tail atS shapes).mp (root.transparent atS))⟩

/-- Full ordinary readback on every terminal schedule, for an arbitrary
    mixture of eager and frozen applications and any prior fan answers. -/
theorem terminal_iff (run : Steps (RefStep o) k (refInit A (spine n identity)) u)
    (stop : Terminal (RefStep o) u) : ReadsRoot u.net v ↔ identity = v := by
  have ct := IdentitySpineDriver.closed idClosed n
  have free := (IdentitySpineDriver.affine idAffine n).fanFree A
  obtain ⟨fs,s,path,halt,reads⟩ := fixed_run A n
  obtain ⟨v',_,out,_,same,_⟩ := FanFreeDescent.maximal (compileRoot_wellFormed A _ ct)
    path halt (FanFree.trace free path).2 (MaximalRun.finite run stop)
  obtain rfl : u = v' := (Prod.mk.inj (Option.some.inj out)).2
  have ordinary : GraphReadsRoot (graphOf u.net) identity := same.symm ▸
    (show GraphReadsRoot (graphOf s.net) identity from reads)
  exact ⟨ReadsRoot.unique ordinary,fun eq => eq ▸ ordinary⟩

theorem driver_finishes (o : Oracle) (A : Placement) (n : Nat) :
    ∃ r, ReferenceDriver.finish? o (12*n+12) (refInit A (spine n identity)) = some r := by
  apply ReferenceDriver.finish_of_bound
  intro k r path
  have bound := AffinePotential.affine_steps (IdentitySpineDriver.closed idClosed n)
    (IdentitySpineDriver.affine idAffine n) path
  rw [compiled_size] at bound
  omega

theorem driver_iff (done_ : ReferenceDriver.finish? o k (refInit A (spine n identity)) = some r) :
    AmbientCopySpec.reference.denotes r v ↔ identity = v := by
  obtain ⟨⟨_,_,run⟩,halt⟩ := ReferenceDriver.sound done_
  exact AmbientCopySpec.of_ordinary ((terminal_iff run halt).mpr rfl)

theorem driver_sound (done_ : ReferenceDriver.finish? o k (refInit A (spine n identity)) = some r) :
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta (spine n identity) = Quot.mk Term.Beta v := by
  refine ⟨identity,(driver_iff done_).mpr rfl,?_⟩
  clear done_
  induction n with
  | zero => rfl
  | succ n ih => exact (Quot.sound (Term.Beta.contract (.var 0) (spine n identity))).trans ih

theorem all_schedules (A : Placement) (n : Nat) :
    ∃ k ≤ 12*n+12, ∃ h, Steps (RunStep FrontCopyMachine.implementation) k
        (start FrontCopyMachine.implementation A (spine n identity) (IdentitySpineDriver.closed idClosed n)) h ∧
      Terminal (RunStep FrontCopyMachine.implementation) h ∧
      (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
        (start FrontCopyMachine.implementation A (spine n identity) (IdentitySpineDriver.closed idClosed n)) out →
        out = some (k,h)) ∧
      ∀ v, AmbientCopySpec.physical h.val v ↔ identity = v := by
  obtain ⟨r,done_⟩ := driver_finishes FrontCopyFanHistory.compareRequests A n
  obtain ⟨⟨k,bound,path⟩,halt⟩ := ReferenceDriver.sound done_
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨h,steps,rel⟩ := sim.replay_length (fun e => FrontCopyMachine.commit_visible e)
    (sim.initial A (spine n identity) (IdentitySpineDriver.closed idClosed n)) path
  have stop := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  exact ⟨k,bound,h,steps,stop,fun _ => Schedule.maximalOutcome sim.diamond steps stop,
    fun v => (sim.observe rel stop v).trans (driver_iff done_)⟩

end S8S10.LazyIdentitySpine
