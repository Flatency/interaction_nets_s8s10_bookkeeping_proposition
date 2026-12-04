import S8S10.NativeBindingProbe

namespace S8S10.PortOrigin.NativeContactReadings

open Lamping
open NativeBindingProbe (demandedOwner)
open LampingProjection (encode)
open Source (Addr binderAt)
open FiniteSourceHistory (initial run)
open LampingContactReadings (Table Observed Ports Allows)
open ProducerBindingTransport (Key key)

/-- Extract the marked reduct of a particular reachable graph, retaining its
    original input regardless of the boundary index used in the projection. -/
theorem project_from (ct : t.Closed) {src : Lambda.Term}
    (eq : (Lambda.Labelled.initLabels (encode t)).erase = src)
    {target : AG.ActualNet (AG.Boundary src)}
    (reached : AG.GraphReachable (AG.ActualNet.initial src) target) :
    ∃ ps u, run (initial t) ps = some u ∧ t.Reduces u.erase ∧
      AG.Matches target.net (.inl ()) (encode u.erase) := by
  subst src
  obtain ⟨_,trace⟩ := reached
  obtain ⟨_,_,u,_,_,replay,_,reduces,matching,_⟩ := LampingProjection.project ct target trace
  exact ⟨_,u,replay,reduces,matching⟩

private def selects (pin : PropagatedSocket.Socket) (s u : Development.Marked) (v : Addr) : Bool :=
  let nodes := FiniteSourceHistory.addresses u
  nodes.contains v && nodes.any fun root => root.isPrefixOf v && pin.uses.any fun use =>
    pin.focus.any fun obj => SourceEventOrigins.read s u root == some [use,obj]

private theorem selects_iff : selects pin s u v = true ↔ LampingSocketAccess.Selects pin s u v := by
  simp [selects,LampingSocketAccess.Selects,List.any_eq_true]

private def accepts (seed : Net Tag) (name : Key) (i j : Bool) (v b : Addr) : Ports → Bool
  | .cut region pins s u => region.all (·.isPrefixOf v) &&
      selects (pins.pos.get i) s u v && selects (pins.neg.get j) s u v
  | .histories s u z xs ys =>
    let test := do
      let left ← LampingProducerPorts.positive seed u name.1 i
      let right ← LampingProducerPorts.negative seed s z name.2 j
      return LampingJoinedPorts.accepts s u left xs v b && LampingJoinedPorts.accepts s z right ys v b
    test.getD false

private theorem accepts_iff (ports : Ports) :
    accepts seed name i j v b ports = true ↔ ports.admits seed name i j v b := by
  cases ports with
  | cut region pins s u =>
    cases region <;> simp [accepts,Ports.admits,selects_iff,List.isPrefixOf_iff_prefix,and_assoc]
  | histories s u z xs ys =>
    have yes (m : Option Bool) : m.getD false = true ↔ m = some true := by cases m <;> simp
    simp only [accepts,yes,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq,
      Bool.and_eq_true,Ports.admits,LampingRootFanBindings.AdmittedByPorts,LampingJoinedPorts.accepts,Option.any_eq_true]
    constructor
    · rintro ⟨l,hl,r,hr,⟨a,ha,al⟩,c,hc,ar⟩
      exact ⟨l,r,a,c,hl,hr,ha,hc,al,ar⟩
    · rintro ⟨l,r,a,c,hl,hr,ha,hc,al,ar⟩
      exact ⟨l,hl,r,hr,⟨a,ha,al⟩,c,hc,ar⟩

/-- Enumerate variables on the graph's own readback tree, then ask its cursor
    for their owners. A missing pair of ports stays distinct from an empty
    list. No reference table or ANN/COMM bit is an input. -/
def scan (native seed : Net Tag) (name : Key) (ports : Ports) (i j : Bool) : Option (List (Addr × Addr)) := do
  guard (ports.ready seed name i j)
  let t ← Readback.graphInput? (graphOf native)
  return (FiniteSourceHistory.addresses (initial t)).filterMap fun v => do
    let b ← demandedOwner native v
    guard (accepts seed name i j v b ports)
    return (v,b)

private theorem scan_ready (input : Readback.graphInput? (graphOf native) = some t) :
    (scan native seed name ports i j).isSome = ports.ready seed name i j := by
  cases h : ports.ready seed name i j <;> simp [scan,h,input,guard,failure]

private theorem scan_member (input : Readback.graphInput? (graphOf native) = some t)
    (read : demandedOwner native = binderAt t) (ready : ports.ready seed name i j = true) :
    (∃ ws, scan native seed name ports i j = some ws ∧ (v,b) ∈ ws) ↔
      binderAt t v = some b ∧ ports.admits seed name i j v b := by
  simp only [scan,ready,input,read,guard,ite_true,Option.bind_some,bind,pure,Option.some.injEq,
    exists_eq_left',List.mem_filterMap]
  constructor
  · rintro ⟨a,_,hit⟩
    obtain ⟨owner,found,hit⟩ := Option.bind_eq_some_iff.mp hit
    by_cases ok : accepts seed name i j a owner ports = true
    · simp [ok] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨found,(accepts_iff ports).mp ok⟩
    · simp [ok,failure] at hit
  · rintro ⟨bound,ok⟩
    have marked : binderAt (initial t).erase v = some b := by simpa only [FiniteSourceHistory.initial_erase] using bound
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total _ marked).1
    exact ⟨v,SourceMarkWords.address_mem hit,by simp [bound,(accepts_iff ports).mpr ok]⟩

/-- Equality of observations preserves lookup failure, emptiness and every
    specific (variable, binder) pair, independently of enumeration order. -/
def SameCells (a b : Table) : Prop :=
  ∀ i j, (a i j).isSome = (b i j).isSome ∧ ∀ v l,
    (∃ ws, a i j = some ws ∧ (v,l) ∈ ws) ↔ ∃ ws, b i j = some ws ∧ (v,l) ∈ ws

private theorem same_cells (input : Readback.graphInput? (graphOf native) = some t)
    (read : demandedOwner native = binderAt t) (mask : ∀ i j, (cells i j).isSome = ports.ready seed name i j)
    (rows : ∀ i j v b, (∃ ws, cells i j = some ws ∧ (v,b) ∈ ws) ↔
      binderAt t v = some b ∧ ports.admits seed name i j v b) :
    SameCells cells (scan native seed name ports) := by
  intro i j
  refine ⟨(mask i j).trans (scan_ready input).symm,fun v b => ?_⟩
  cases h : ports.ready seed name i j with
  | true => exact (rows i j v b).trans (scan_member input read h).symm
  | false =>
    have invalid {a : Option (List (Addr × Addr))} (empty : a.isSome = false) :
        ¬ ∃ ws, a = some ws ∧ (v,b) ∈ ws := by
      rintro ⟨w,rfl,_⟩
      contradiction
    exact iff_of_false (invalid ((mask i j).trans h)) (invalid ((scan_ready input).trans h))

/-- One finite source replay and the four source ports reproduce the complete
    report at every placement of the residual. The scan is independent of
    the report and preserves failed lookups as well as wrong binders. -/
theorem realize (ct : t.Closed) (seen : Observed t r p n cells) :
    ∃ name ports ps u, key r p n = some name ∧ run (initial t) ps = some u ∧ t.Reduces u.erase ∧
      ∀ A, SameCells cells (scan (compileRoot A u.erase) r.initialNet name ports) := by
  obtain ⟨name,ports,target,named,reached,mask,edges⟩ := LampingContactReadings.graph_ready ct seen
  obtain ⟨ps,u,replay,reduces,matching⟩ := project_from ct (Lambda.Labelled.erase_initLabels _) reached
  have closed := reduces.scoped ct
  refine ⟨name,ports,ps,u,named,replay,reduces,fun A =>
    same_cells (Readback.graphInput_compile A closed) (NativeBindingProbe.compiled A closed) mask ?_⟩
  intro i j v b
  rw [edges,← LampingBindingCursor.binding_iff matching]

private theorem binding_iff (a : Table) : BindingChoice.binding a i j ↔
    ∃ v b ws, a i j = some ws ∧ (v,b) ∈ ws := by
  cases h : a i j with
  | none => simp [BindingChoice.binding,h]
  | some ws =>
    cases ws with
    | nil => simp [BindingChoice.binding,h]
    | cons w ws =>
      obtain ⟨v,b⟩ := w
      exact ⟨fun _ => ⟨v,b,_,rfl,.head _⟩,fun _ => by simp [BindingChoice.binding,h]⟩

theorem SameCells.fits (same : SameCells a b) : LampingPrefixMeaning.Fits a d ↔ LampingPrefixMeaning.Fits b d := by
  have occ i j : BindingChoice.binding a i j ↔ BindingChoice.binding b i j := by
    simp only [binding_iff, (same i j).2]
  simp only [LampingPrefixMeaning.Fits, (same _ _).1, occ]

/-- Replace each report by its scan in the public obligation without
    changing the choices that it permits. -/
theorem allows_iff (ct : t.Closed) : Allows t r p n d ↔
    ∀ cells, Observed t r p n cells → ∃ name ports ps u,
      key r p n = some name ∧ run (initial t) ps = some u ∧ t.Reduces u.erase ∧
      (∀ A, SameCells cells (scan (compileRoot A u.erase) r.initialNet name ports)) ∧
      ∀ A, LampingPrefixMeaning.Fits (scan (compileRoot A u.erase) r.initialNet name ports) d := by
  constructor
  · intro ok cells seen
    obtain ⟨name,ports,ps,u,named,replay,reduces,rows⟩ := realize ct seen
    exact ⟨name,ports,ps,u,named,replay,reduces,rows,fun A => (rows A).fits.mp (ok cells seen)⟩
  · intro h cells seen
    obtain ⟨_,_,_,_,_,_,_,rows,fit⟩ := h cells seen
    exact (rows allLAPP).fits.mpr (fit allLAPP)

/-- A finite input graph and its binder probe determine the entire scan. -/
theorem scan_congr (input : Readback.graphInput? (graphOf g) = Readback.graphInput? (graphOf h))
    (owners : demandedOwner g = demandedOwner h) :
    scan g seed name ports = scan h seed name ports := by
  funext i j
  simp only [scan,input,owners]

private theorem erase_root (fire : FiniteSourceHistory.step (initial (FrozenHeadBeta.source body arg)) [] = some u) :
    u.erase = body.instantiate arg := by
  obtain ⟨old,val,atRoot,after_⟩ := LampingProjection.beta_at fire
  rw [FiniteSourceHistory.initial_erase] at atRoot
  change some (Lambda.Term.app (.lam (encode body)) (encode arg)) = some (.app (.lam old) val) at atRoot
  cases atRoot
  exact LampingProjection.encode_injective ((Option.some.inj after_).symm.trans (LampingProjection.contract body arg).symm)

/-- A root-cut report can be tested on the actual shared residual of the
    two demand/beta interactions, including when the reported contact was
    reached at a different placement of the original input. -/
theorem root_report (ct : (FrozenHeadBeta.source body arg).Closed)
    (pre : Schedule.Steps (Schedule.Unlabelled (LampingReadingSpec.PermittedFire (FrozenHeadBeta.source body arg))) 2
      (FrozenHeadBeta.initial body arg) anchor)
    (pins : LampingCommonCut.Ports) (fire : FiniteSourceHistory.step (initial (FrozenHeadBeta.source body arg)) [] = some u) :
    let t := FrozenHeadBeta.source body arg
    let ports := Ports.cut none pins (initial t) u
    SameCells (pins.rows t u) (scan anchor.net seed name ports) ∧
      ∀ A, scan anchor.net seed name ports = scan (compileRoot A u.erase) seed name ports := by
  dsimp only
  have input := (FrozenHeadSubstitution.prefix_binds ct pre).1
  have owners := NativeBindingProbe.after_prefix ct pre
  rw [← erase_root fire] at input owners
  have closed := Term.scoped_instantiate ct.1 ct.2
  rw [← erase_root fire] at closed
  refine ⟨same_cells input owners (fun _ _ => rfl) ?_, fun A =>
    scan_congr (input.trans (Readback.graphInput_compile A closed).symm) (owners.trans (NativeBindingProbe.compiled A closed).symm)⟩
  intro i j v b
  have side (pin : PropagatedSocket.Socket) : (v,b) ∈ PropagatedSocket.wires (initial (FrozenHeadBeta.source body arg)) u pin ↔
      binderAt u.erase v = some b ∧ LampingSocketAccess.Selects pin (initial (FrozenHeadBeta.source body arg)) u v :=
    PropagatedSocket.mem_wires
  simp [LampingCommonCut.Ports.rows,Ports.admits,side,and_left_comm,and_assoc,and_comm]

/-- Identify all four actual auxiliary ports of a later live contact. Their
    native ids come from that execution; its APP/LAPP placement can differ
    from the conservative run providing the binding probe. -/
theorem at_root_contact (ct : (FrozenHeadBeta.source body arg).Closed)
    (anchorRun : Schedule.Steps (Schedule.Unlabelled (LampingReadingSpec.PermittedFire (FrozenHeadBeta.source body arg))) 2
      (FrozenHeadBeta.initial body arg) anchor)
    (named : key r p n = some name) (located : LampingCommonCut.ports r.initialNet name = some pins)
    (root : pins.commonCut (FrozenHeadBeta.source body arg) = some [])
    (fire : FiniteSourceHistory.step (initial (FrozenHeadBeta.source body arg)) [] = some u) :
    let t := FrozenHeadBeta.source body arg
    Observed t r p n (pins.rows t u) ∧
    (∀ i, PropagatedSocket.socket r p .dupPos i = some (pins.pos.get i) ∧
          PropagatedSocket.socket r n .dupNeg i = some (pins.neg.get i)) ∧
    SameCells (pins.rows t u) (scan anchor.net r.initialNet name (.cut none pins (initial t) u)) := by
  exact ⟨⟨name,named,.initialCut located root fire⟩,LampingCommonCut.native_ports named located,
    (root_report ct anchorRun pins fire).1⟩

theorem permitted_steps (ct : t.Closed)
    (pre : Schedule.Steps (Schedule.Unlabelled (LampingReadingSpec.PermittedFire t)) k (refInit A t) r) :
    ∃ o, Schedule.Steps (RefStep o) k (refInit A t) r := by
  obtain ⟨_,tr,rfl⟩ := pre.labels
  obtain ⟨_,path⟩ := LampingReadingSpec.realize_trace ct tr
  exact ⟨_,path.steps⟩

/-- A common name on the same input gives both permitted schedules the
    same four queried cells, even when earlier choices differ. -/
theorem across (ct : t.Closed)
    (pre : Schedule.Steps (Schedule.Unlabelled (LampingReadingSpec.PermittedFire t)) k (refInit A t) r)
    (other : Schedule.Steps (Schedule.Unlabelled (LampingReadingSpec.PermittedFire t)) l (refInit A t) s)
    (same : ProducerBindingTransport.Same r p n s a b)
    (seen : Observed t r p n cells) :
    Observed t s a b cells ∧ ∃ name ports ps u, key r p n = some name ∧ key s a b = some name ∧
      run (initial t) ps = some u ∧ t.Reduces u.erase ∧ ∀ B,
        SameCells cells (scan (compileRoot B u.erase) s.initialNet name ports) := by
  obtain ⟨name,ports,ps,u,id,replay,red,sample⟩ := realize ct seen
  obtain ⟨_,left⟩ := permitted_steps ct pre
  obtain ⟨_,right⟩ := permitted_steps ct other
  obtain ⟨_,one,two⟩ := same
  cases Option.some.inj (one.symm.trans id)
  exact ⟨LampingContactReadings.observed_at_same left right ⟨_,id,two⟩ ▸ seen,
    _,ports,ps,u,id,two,replay,red,fun B => by
      simpa only [RefState.initialNet_of_steps right,RefState.initialNet_of_steps left] using sample B⟩

theorem SameCells.select (same : SameCells a b) : BindingChoice.select a = BindingChoice.select b := by
  apply Option.ext
  intro d
  simp only [BindingChoice.select_eq_some_iff,PreservesBinding,binding_iff,(same _ _).1,(same _ _).2]

/-- Read a stage directly from its two producer histories. Resolution of
    a missing stage or failed residual replay does not supply any bindings. -/
def fromStage (A : Placement) (seed : Net Tag) (name : Key) (st : LampingPrefixObservation.Stage) (i j : Bool) :
    Option (List (Addr × Addr)) := do
  let u ← run (initial st.left.erase) st.leftTail
  scan (compileRoot A u.erase) seed name (.histories st.before st.left st.right st.leftTail st.rightTail) i j

theorem stage_eq (ct : t.Closed) (found : LampingPrefixObservation.stage t seed name ms = some st) :
    fromStage A seed name st = st.cells seed name := by
  obtain ⟨before,p,q,events⟩ := LampingPrefixObservation.stage_inputs found
  have cb := (FiniteSourceHistory.reach_of_run before).erase.scoped (FiniteSourceHistory.initial_erase t ▸ ct)
  have cl := (FiniteSourceHistory.step_beta (LampingJoinedPorts.events_legal events).1).scoped cb
  funext i j
  cases l : run (initial st.left.erase) st.leftTail with
  | none =>
    cases pos : LampingProducerPorts.positive seed st.left name.1 i <;>
      cases neg : LampingProducerPorts.negative seed st.before st.right name.2 j <;>
      simp [fromStage,l,LampingPrefixObservation.Stage.cells,LampingJoinedPorts.table,events,pos,neg]
  | some u =>
    have closed := (FiniteSourceHistory.reach_of_run l).erase.scoped (FiniteSourceHistory.initial_erase st.left.erase ▸ cl)
    have input := Readback.graphInput_compile A closed
    have owners := NativeBindingProbe.compiled A closed
    cases pos : LampingProducerPorts.positive seed st.left name.1 i <;>
      cases neg : LampingProducerPorts.negative seed st.before st.right name.2 j <;>
      simp [fromStage,l,scan,Ports.ready,pos,neg,LampingPrefixObservation.Stage.cells,LampingJoinedPorts.table,
        events,input,owners,guard,failure]
    rename_i left right
    cases r : run (initial st.right.erase) st.rightTail with
    | none => simp
    | some z =>
      by_cases eq : u.erase = z.erase
      · simp [eq]
        apply congrArg (fun f => (FiniteSourceHistory.addresses (initial z.erase)).filterMap f)
        funext v
        cases binderAt z.erase v with
        | none => rfl
        | some b => simp [accepts,pos,neg,guard]; rfl
      · simp [eq]


/-- Named producer stage from one finite source script. The same physical
    rows are used when looking up the two marked parents of each wire. -/
def atContact (A : Placement) (t : Term) (r : RefState) (p n : Nat) (ps : List Lambda.Path) := do
  let name ← key r p n
  let st ← LampingPrefixObservation.stage t r.initialNet name ps
  let rows := fromStage A r.initialNet name st
  return (rows,LampingPrefixObservation.parentCells st.left st.right st.leftTail st.rightTail rows)

theorem atContact_iff (ct : t.Closed) (A : Placement) :
    (∃ ps, LampingContactAudit.Legal t ps ∧ atContact A t r p n ps = some (xs,marks)) ↔
      LampingPrefixObservation.AtContact t r p n xs marks := by
  constructor
  · rintro ⟨_,⟨mid,past,whole,rfl⟩,hit⟩
    obtain ⟨name,named,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨st,found,eq⟩ := Option.bind_eq_some_iff.mp hit
    change some (_,_) = some (xs,marks) at eq
    rw [stage_eq ct found] at eq
    obtain ⟨rows,parents⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨name,named,mid,past,st,whole,found,rows,parents⟩
  · rintro ⟨name,named,mid,past,st,whole,found,rfl,rfl⟩
    exact ⟨_,⟨mid,past,whole,rfl⟩,by simp [atContact,named,found,stage_eq ct found,LampingPrefixObservation.Stage.parents]⟩

theorem atContact_same (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (other : Schedule.Steps (RefStep o') l (refInit A t) s) (same : ProducerBindingTransport.Same r p n s a b) :
    atContact B t r p n = atContact B t s a b := by
  obtain ⟨name,left,right⟩ := same
  funext ps
  simp only [atContact,left,right,RefState.initialNet_of_steps pre,RefState.initialNet_of_steps other]

end S8S10.PortOrigin.NativeContactReadings
