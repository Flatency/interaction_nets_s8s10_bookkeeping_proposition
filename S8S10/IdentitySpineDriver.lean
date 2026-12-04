import S8S10.IdentityNormalDriver
import S8S10.AffineSchedules
import S8S10.EagerTerminal

namespace S8S10.IdentitySpineDriver

open Compiler (Builder SyntaxAt BinderReadPath)
open Schedule (Trace Steps Terminal MaximalRun)
open PortOrigin

def identity : Term := .lam (.var 0)

private theorem identity_closed : identity.Closed := Nat.zero_lt_succ _
private theorem identity_affine : identity.Affine := ⟨trivial,by decide⟩

def spine : Nat → Term → Term
  | 0, t => t
  | n+1, t => .app identity (spine n t)

abbrev eager : Placement := fun _ => true

theorem closed (ht : t.Closed) (n : Nat) : (spine n t).Closed := by
  induction n with
  | zero => exact ht
  | succ n ih => exact ⟨Nat.zero_lt_succ _,ih⟩

theorem affine (ht : t.Affine) (n : Nat) : (spine n t).Affine := by
  induction n with
  | zero => exact ht
  | succ n ih => exact ⟨⟨trivial,by decide⟩,ih⟩

private structure Root (g : Net Tag) (t : Term) : Prop where
  demand : (0,Tag.nfrcNeg) ∈ g.nodes
  pin : g.HasWire (.pin 0) (.port 0 1)
  syntaxAt : SyntaxAt g [] (.port 0 0) t

private theorem initial (ht : t.Closed) : Root (compileRoot A t) t := by
  let seed : Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
  have ext := Compiler.CompiledForks.emit_extends A [] (.port 0 0) seed t
  exact ⟨List.mem_reverse.mpr (ext.nodes (by simp [seed])),
    .inl (List.mem_reverse.mpr (ext.wires (by simp [seed]))),Compiler.compileRoot_syntax A t ht⟩

private theorem Root.transparent (h : Root g t) (wf : g.WellFormed nativeSignature bdy) :
    DemandTransparentRead.ReadsRoot g t := by
  let reg := FanNativeWires.Regular.of_wellFormed wf
  obtain ⟨k,seen⟩ := h.syntaxAt.read reg
  refine ⟨_,DemandTransparentRead.root_of_input (g := g) (k := k) ?_⟩
  simpa [Readback.readInput,ReadbackSockets.mate_of_wire reg h.pin,ReadbackSockets.label_of_mem reg h.demand,guard]
    using seen

theorem identity_ports (free : FanFree g) (fn : SyntaxAt g [] sink identity) :
    ∃ i, (i,Tag.lam) ∈ g.nodes ∧ g.HasWire sink (.port i 0) ∧
      g.HasWire (.port i 1) (.port i 2) := by
  cases fn with
  | @lam _ _ i _ tag principal body =>
    cases body with
    | var _ index _ path =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at index
      subst_vars
      cases path with
      | direct wire => exact ⟨_,tag,principal,wire.symm⟩
      | via _ _ fan _ => exact ((free _ _ fan).2 rfl).elim

private theorem root_step (o : Oracle) (wf : r.net.WellFormed nativeSignature boundary)
    (free : FanFree r.net) (noLazy : ∀ i, (i,Tag.lapp) ∉ r.net.nodes)
    (root : Root r.net (.app identity t)) :
    ∃ f u, RefFire o r f u ∧ f.action = actionOf .lam .app false ∧ Root u.net t ∧
      (∀ n, (n,Tag.lapp) ∉ u.net.nodes) ∧ u.net.nodes.length + 2 = r.net.nodes.length := by
  cases root.syntaxAt with
  | lapp tag _ _ _ => exact (noLazy _ tag).elim
  | app tag result fn arg =>
    rename_i j
    obtain ⟨i,lam,principal,body⟩ := identity_ports free fn
    let reg := FanNativeWires.Regular.of_wellFormed wf
    have ij : i ≠ j := by rintro rfl; cases reg.tag_eq lam tag
    have ni : 0 ≠ i := by rintro rfl; cases reg.tag_eq root.demand lam
    have nj : 0 ≠ j := by rintro rfl; cases reg.tag_eq root.demand tag
    have win : IdentityBetaRead.Window r.net i j 0 :=
      ⟨⟨ij,lam,tag,rfl,rfl,principal.symm⟩,body,root.demand,result.symm⟩
    have fire := RefFire.fire (oracle := o) (r := r) win.live (IdentityBetaContext.native_patch _)
    refine ⟨_,_,fire,rfl,⟨contract_retains_node root.demand ni nj,?_,IdentityBetaRead.argument wf win arg⟩,?_,?_⟩
    · exact root.pin.elim (fun m => .inl (contract_retains_wire m (by trivial) ⟨ni,nj⟩))
        (fun m => .inr (contract_retains_wire m ⟨ni,nj⟩ (by trivial)))
    · intro n mem
      change (n,Tag.lapp) ∈ ContractInventory.residents i j r.net ++ [] at mem
      exact noLazy n (List.mem_filter.mp (by simpa using mem : (n,Tag.lapp) ∈ ContractInventory.residents i j r.net)).1
    · have size := (ContractInventory.ordered (ReachableNodeIds.of_wellFormed wf) win.live).length_eq
      change (ContractInventory.residents i j r.net ++ []).length + 2 = _
      simpa [Nat.add_assoc] using size.symm

private theorem peel (o : Oracle) (n : Nat) (wf : r.net.WellFormed nativeSignature boundary)
    (free : FanFree r.net) (noLazy : ∀ i, (i,Tag.lapp) ∉ r.net.nodes)
    (root : Root r.net (spine n t)) :
    ∃ fs u, Trace (RefFire o) fs r u ∧ fs.length = n ∧
      (∀ f ∈ fs, f.action = actionOf .lam .app false) ∧ Root u.net t ∧
      u.net.nodes.length + 2*n = r.net.nodes.length := by
  induction n generalizing r with
  | zero => exact ⟨[],r,.nil,rfl,by simp,root,by simp⟩
  | succ n ih =>
    obtain ⟨f,u,step,action,rt,lazy',size⟩ := root_step o wf free noLazy root
    obtain ⟨fs,v,rest,len,all,atRoot,sz⟩ := ih (step.wellFormed wf) (free.fire step).1 lazy' rt
    exact ⟨f::fs,v,.cons step rest,by simp [len],by simpa [action] using all,atRoot,by omega⟩

/-- An eager identity spine over any closed affine operand exposes that
    operand after exactly one native beta per wrapper, with its de Bruijn
    binders intact, regardless of the fan oracle. -/
theorem beta_prefix (o : Oracle) (n : Nat) (ht : t.Closed) (ha : t.Affine) :
    ∃ fs u, Trace (RefFire o) fs (refInit eager (spine n t)) u ∧ fs.length = n ∧
      (∀ f ∈ fs, f.action = actionOf .lam .app false) ∧ DemandTransparentRead.ReadsRoot u.net t := by
  have wf := compileRoot_wellFormed eager _ (closed ht n)
  obtain ⟨fs,u,path,len,all,rt,_⟩ := peel o n (r := refInit eager (spine n t)) wf
    ((affine ha n).fanFree eager) (EagerTerminal.compiled _) (initial (closed ht n))
  exact ⟨fs,u,path,len,all,rt.transparent (reference_wellFormed path.steps wf)⟩

private theorem emit_size (n : Nat) (s : Builder) (path sink) :
    (Compiler.emit eager path sink s (spine n identity)).1.nodes.length = s.nodes.length + 2*n + 1 := by
  induction n generalizing s path sink with
  | zero => rfl
  | succ n ih =>
    change (Compiler.emit eager (path ++ [.arg]) (.port s.next 1) _ (spine n identity)).1.nodes.length = _
    rw [ih]
    change (s.nodes.length + 2) + 2*n + 1 = _
    omega

theorem compiled_size (n : Nat) : (compileRoot eager (spine n identity)).nodes.length = 2*n + 2 := by
  simp only [compileRoot,rootFragment,List.length_reverse,emit_size,List.length_cons,List.length_nil]
  omega

private def residualTag : Tag → Bool
  | .lam | .nfrcNeg | .nfrcPos => true
  | _ => false

private def Residual (g : Net Tag) := ∀ i t, (i,t) ∈ g.nodes → residualTag t = true

private theorem two_nodes {xs : List (Nat × Tag)} (size : xs.length = 2)
    (wave : (d,.nfrcNeg) ∈ xs) (lam : (k,.lam) ∈ xs) :
    ∀ i t, (i,t) ∈ xs → residualTag t = true := by
  obtain ⟨a,bs,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by intro eq; simp [eq] at size)
  obtain ⟨b,tail,rfl⟩ := List.exists_cons_of_ne_nil (show bs ≠ [] by intro eq; simp [eq] at size)
  have eq : tail = [] := by simpa using size
  subst tail
  simp only [List.mem_cons,List.not_mem_nil,or_false] at *
  rintro i t (hit | hit) <;> rcases wave with h | h <;> rcases lam with h' | h' <;>
    cases h <;> cases h' <;> cases hit <;> rfl

private theorem residual_fire (h : Residual r.net) (step : RefFire o r f u) :
    Residual u.net ∧ AffineAdminPatch.shapePreserving f.action.positive f.action.negative = true := by
  cases step with
  | @fire i j a b rhs active chosen =>
    have ha := h i a active.2.1
    have hb := h j b active.2.2.1
    have table : (nativeRhs (o r i j) a b).all (fun patch =>
        AffineAdminPatch.shapePreserving a b && patch.nodes.all (fun x => residualTag x.2)) = true := by
      cases a <;> cases b <;> first | contradiction | (cases o r i j <;> decide)
    rw [chosen] at table
    obtain ⟨safe,born⟩ := Bool.and_eq_true_iff.mp table
    refine ⟨?_,safe⟩
    intro n tag live
    rcases List.mem_append.mp live with kept | new
    · exact h _ _ (List.mem_filter.mp kept).1
    · obtain ⟨⟨slot,t⟩,old,eq⟩ := List.mem_map.mp new
      cases eq
      exact List.all_eq_true.mp born _ old

private theorem residual_shapes (start : Residual r.net) (path : Trace (RefFire o) fs r u) :
    ∀ f ∈ fs, AffineAdminPatch.shapePreserving f.action.positive f.action.negative = true := by
  induction path with
  | nil => simp
  | cons step _ ih =>
    obtain ⟨next,shape⟩ := residual_fire start step
    simpa [shape] using ih next

theorem two_node_shapes (size : r.net.nodes.length = 2) (wave : (d,Tag.nfrcNeg) ∈ r.net.nodes)
    (lam : (i,Tag.lam) ∈ r.net.nodes) (path : Trace (RefFire o) fs r u) :
    ∀ f ∈ fs, AffineAdminPatch.shapePreserving f.action.positive f.action.negative = true :=
  residual_shapes (two_nodes size wave lam) path

private theorem fixed_run (n : Nat) :
    let o := FixedReference.oracle false
    ∃ fs r, Trace (RefFire o) fs (refInit eager (spine n identity)) r ∧
      Terminal (RefStep o) r ∧ ReadsRoot r.net identity := by
  let o := FixedReference.oracle false
  have ct := closed identity_closed n
  have aff := affine identity_affine n
  have wf := compileRoot_wellFormed eager _ ct
  obtain ⟨fs,s,beginning,count,_,root,size⟩ := peel o n (r := refInit eager (spine n identity)) wf
    (aff.fanFree eager) (EagerTerminal.compiled _) (initial ct)
  have remains : s.net.nodes.length = 2 := by
    change _ = (compileRoot eager (spine n identity)).nodes.length at size
    rw [compiled_size] at size
    omega
  have shape : Residual s.net := by
    cases root.syntaxAt with
    | lam tag _ _ => exact two_nodes remains root.demand tag
  obtain ⟨u,finished⟩ := ReferenceDriver.finish_of_bound (o := o) (r := s)
    (k := 6 * (compileRoot eager (spine n identity)).nodes.length) (by
      intro k v steps
      obtain ⟨hs,path,len⟩ := steps.labels
      have bound := AffinePotential.affine_steps ct aff (beginning.append path).steps
      simp only [List.length_append,len] at bound
      omega)
  obtain ⟨⟨_,_,suffix⟩,stop⟩ := ReferenceDriver.sound finished
  obtain ⟨hs,tail,_⟩ := suffix.labels
  have atS := reference_wellFormed beginning.steps wf
  exact ⟨_,u,beginning.append tail,stop,
    (DemandTransparentTerminal.terminal_iff ct (beginning.append tail).steps stop).mp
      ((DemandSkeletonTransport.read_iff tail atS (residual_shapes shape tail)).mp (root.transparent atS))⟩

theorem terminal_iff (run : Steps (RefStep o) k (refInit eager (spine n identity)) u)
    (stop : Terminal (RefStep o) u) : ReadsRoot u.net v ↔ identity = v := by
  have ct := closed identity_closed n
  have free := (affine identity_affine n).fanFree eager
  obtain ⟨fs,s,path,halt,reads⟩ := fixed_run n
  obtain ⟨v',_,out,_,same,_⟩ := FanFreeDescent.maximal (compileRoot_wellFormed eager _ ct)
    path halt (FanFree.trace free path).2 (MaximalRun.finite run stop)
  obtain rfl : u = v' := (Prod.mk.inj (Option.some.inj out)).2
  have ordinary : GraphReadsRoot (graphOf u.net) identity := same.symm ▸
    (show GraphReadsRoot (graphOf s.net) identity from reads)
  exact ⟨ReadsRoot.unique ordinary,fun eq => eq ▸ ordinary⟩

theorem driver_finishes (o : Oracle) (n : Nat) :
    ∃ r, ReferenceDriver.finish? o (12*n + 12) (refInit eager (spine n identity)) = some r := by
  apply ReferenceDriver.finish_of_bound
  intro k r path
  have bound := AffinePotential.affine_steps (closed identity_closed n)
    (affine identity_affine n) path
  rw [compiled_size] at bound
  omega

theorem driver_iff (done_ : ReferenceDriver.finish? o k (refInit eager (spine n identity)) = some r) :
    AmbientCopySpec.reference.denotes r v ↔ identity = v := by
  obtain ⟨⟨_,_,run⟩,halt⟩ := ReferenceDriver.sound done_
  exact AmbientCopySpec.of_ordinary ((terminal_iff run halt).mpr rfl)

/-- Every maximal physical schedule terminates at the same quotient with
    the same exact length. The ambient physical observer returns the identity. -/
theorem all_schedules (n : Nat) :
    ∃ k ≤ 12*n+12, ∃ h, Steps (RunStep FrontCopyMachine.implementation) k
        (start FrontCopyMachine.implementation eager (spine n identity) (closed identity_closed n)) h ∧
      Terminal (RunStep FrontCopyMachine.implementation) h ∧
      (∀ out, MaximalRun (RunStep FrontCopyMachine.implementation)
        (start FrontCopyMachine.implementation eager (spine n identity) (closed identity_closed n)) out →
        out = some (k,h)) ∧
      ∀ v, AmbientCopySpec.physical h.val v ↔ identity = v := by
  obtain ⟨r,done_⟩ := driver_finishes FrontCopyFanHistory.compareRequests n
  obtain ⟨⟨k,bound,path⟩,halt⟩ := ReferenceDriver.sound done_
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨h,steps,rel⟩ := sim.replay_length (fun e => FrontCopyMachine.commit_visible e)
    (sim.initial eager (spine n identity) (closed identity_closed n)) path
  have stop := sim.coupled_halt (fun e => FrontCopyMachine.commit_visible e) rel halt
  exact ⟨k,bound,h,steps,stop,fun _ => Schedule.maximalOutcome sim.diamond steps stop,
    fun v => (sim.observe rel stop v).trans (driver_iff done_)⟩

theorem driver_sound (done_ : ReferenceDriver.finish? o k (refInit eager (spine n identity)) = some r) :
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta (spine n identity) = Quot.mk Term.Beta v := by
  refine ⟨identity,(driver_iff done_).mpr rfl,?_⟩
  clear done_
  induction n with
  | zero => rfl
  | succ n ih => exact (Quot.sound (Term.Beta.contract (.var 0) (spine n identity))).trans ih

end S8S10.IdentitySpineDriver
