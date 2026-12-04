import S8S10.OmegaGridDescendants
import S8S10.ProducerOmegaCofinal

namespace S8S10.PortOrigin.OmegaGridGenerations

open Source (Addr)
open Development (Marked)
open SocketCausality (Tree)
open FiniteSourceHistory (run initial)
open CompletePortLamping (Arm PortMap Ports ports table transported lexical)
open OmegaLampingProducerPorts (state leaf)
open OmegaDynamicSource (arm parents spread)
open OmegaGenerationReport (steps crossingRows frozenRows)
open OmegaFrozenHistory (producers)
open OmegaAuditedOrigins (g seed Shape)
open ReferenceExamples (omega)
open CommPortBindings (comm joint carry)

/-- Read a non-COMM producer at its current beta. A LAPP output obtains its
    operand from its native socket. A lambda-copy front or an input fork
    obtains the binder or the fork's variable from its own producer. -/
private def base (t : Term) (net : Net Tag) (pol : Bool) (tree : Tree) (xs : List Addr) (s : Marked) (i : Bool) :=
  if ProducerOperandPorts.recognizes pol tree then ProducerOperandPorts.fromNative t net pol tree xs s i
  else ProducerCrossingPorts.fromNative t net pol tree xs s i

/-- In this interpretation a COMM column meets its application operand at
    birth. A returning COMM row reaches a fresh lambda-copy front one beta
    later. The two ends recover their coordinates from the native RHS. -/
def read (t : Term) (net : Net Tag) : Tree → Bool → List Addr → Marked → Bool → Arm
  | .input obj, pol, xs, s, i => base t net pol (.input obj) xs s i
  | .output act slot p n, pol, xs, s, aux =>
    if act = comm then
      if pol then do
        let col ← GroupedResidualPins.commPort act slot
        joint (read t net p true xs s aux) (read t net n false xs s col)
      else do
        let row ← BilateralPortGeometry.row act slot
        let cut ← xs.getLast?
        let birth ← run (initial t) xs.dropLast
        carry birth [cut] (joint (read t net p true xs.dropLast birth row) (read t net n false xs.dropLast birth aux))
    else base t net pol (.output act slot p n) xs s aux

def map : PortMap := fun t net pol name xs s i => do
  let tree ← ProducerOperandPorts.oldTree t net name
  read t net tree pol xs s i

theorem row_at (ran : run (initial t) ps = some birth) (p n : Tree) (row aux : Bool) :
    read t net (.output comm row.toNat p n) false (ps ++ [cut]) now aux =
      carry birth [cut] (joint (read t net p true ps birth row) (read t net n false ps birth aux)) := by
  have slot := BilateralPortGeometry.row_iff.mpr (show comm = comm ∧ row.toNat = row.toNat from ⟨rfl,rfl⟩)
  simp [read,slot,ran]

theorem column_at (p n : Tree) (col aux : Bool) :
    read t net (.output comm (2+col.toNat) p n) true xs s aux =
      joint (read t net p true xs s aux) (read t net n false xs s col) := by
  have slot := GroupedResidualPins.port_iff.mpr (show comm = comm ∧ 2+col.toNat = 2+col.toNat from ⟨rfl,rfl⟩)
  simp [read,slot]

abbrev binding (a : Arm) (side use : Bool) := a.map fun f => f (leaf side use) (arm side)

theorem binding_joint (a b : Arm) (side use : Bool) : binding (joint a b) side use =
    (do return (← binding a side use) && (← binding b side use)) := by cases a <;> cases b <;> rfl

/-- The current side can be either copy. Its preimage at a nonempty suffix
    lies in the argument of the birth cut, retaining the same inner use. -/
theorem binding_carry (birth k : Nat) (a : Arm) (side use : Bool) :
    binding (carry (state birth) (steps (k+1)) a) side use = binding a true use := by
  cases a <;> simp [binding,carry,CommPortBindings.descendant,OmegaGridDescendants.wire_after]

abbrev crossPos (k : Nat) := spread (parents k) 2
abbrev crossNeg (k : Nat) := (parents k).inner

private theorem positive (A : Placement) (k : Nat) (i : Bool) :
    read omega (compileRoot A omega) (crossPos k) true (steps (k+1)) (state (k+1)) i =
      some (fun _ b => b == arm i) := (ProducerCrossingPorts.arms A k i false).1

private theorem outer_eq (i j : Bool) : (arm i == arm j) = (i == j) := by cases i <;> cases j <;> rfl

private theorem leaf_eq (i j a b : Bool) : (leaf i j == leaf a b) = ((i == a) && (j == b)) := by
  cases i <;> cases j <;> cases a <;> cases b <;> rfl

/-- The initial negative producer is the input fork. Every successor
    negative producer is the preceding COMM's native row at slot one. -/
theorem negative (A : Placement) (k : Nat) (j side use : Bool) :
    binding (read omega (compileRoot A omega) (crossNeg k) false (steps (k+1)) (state (k+1)) j) side use =
      some (use == j) := by
  induction k generalizing side with
  | zero =>
    change binding (ProducerCrossingPorts.fromNative omega _ false (crossNeg 0) _ _ j) side use = _
    rw [(ProducerCrossingPorts.arms A 0 false j).2]
    simp [binding,LampingProducerPorts.Port.admits,OmegaLampingProducerPorts.parents_at_leaf,leaf_eq]
  | succ k ih =>
    have script : steps (k+2) = steps (k+1) ++ [[]] := List.replicate_succ'
    change binding (read omega _ (.output comm true.toNat (crossPos k) (crossNeg k)) false _ _ j) _ _ = _
    rw [script,row_at (OmegaDynamicSource.source_history (k+1))]
    have lifted := binding_carry (k+1) 0 (joint (read omega (compileRoot A omega) (crossPos k) true
      (steps (k+1)) (state (k+1)) true) (read omega (compileRoot A omega) (crossNeg k) false
      (steps (k+1)) (state (k+1)) j)) side use
    apply lifted.trans
    rw [binding_joint,positive,ih true]
    rfl

/-- A new column reads the intersection of the current crossing's two
    auxiliaries. The independent LAPP output tests its variable occurrence. -/
theorem operand (A : Placement) (k : Nat) (col arg i j side use : Bool) :
    binding (read omega (compileRoot A omega) (producers k col arg).pos true (steps (k+1)) (state (k+1)) i)
      side use = some ((side == i) && (use == col)) ∧
    binding (read omega (compileRoot A omega) (producers k col arg).neg false (steps (k+1)) (state (k+1)) j)
      side use = some ((side == j) && (use == arg)) := by
  constructor
  · change binding (read omega _ (.output comm (2+col.toNat) (crossPos k) (crossNeg k)) true _ _ i) _ _ = _
    rw [column_at,binding_joint,positive,negative]
    simp [binding,outer_eq]
  · change binding (ProducerOperandPorts.fromNative omega _ false (producers k col arg).neg _ _ j) _ _ = _
    rw [(ProducerOperandPorts.arms A k col arg i j).2]
    simp [binding,leaf_eq]

private theorem front_binding (A : Placement) (k : Nat) (i side use : Bool) :
    binding (read omega (compileRoot A omega) (crossPos k) true (steps (k+1)) (state (k+1)) i) side use =
      some (side == i) := by rw [positive]; simp [binding,outer_eq]

private def entry (k : Nat) (l r : Arm) (a b : Bool) : Option (List (Development.Mark × Development.Mark)) := do
  let keep := (← binding l a b) && (← binding r a b)
  return (if keep then some (OmegaGenerationReport.wire k a b) else none).toList

private theorem four_entries (k : Nat) (l r : Arm) :
    (do return ProducerShellRows.fastEntries (state (k+1)) (← l) (← r)) =
      (do return (← entry k l r false false) ++ ((← entry k l r false true) ++
          ((← entry k l r true false) ++ ((← entry k l r true true) ++ [])))) := by
  cases l <;> cases r <;> rfl

private def rawPorts (t : Term) (net : Net Tag) (p n : Tree) (xs : List Addr) (s : Marked) : Ports :=
  ⟨read t net p true xs s, read t net n false xs s⟩

theorem table_of_bindings (k : Nat) (q r : Ports)
    (positive : ∀ i side use, binding (q.positive i) side use = binding (r.positive i) side use)
    (negative : ∀ j side use, binding (q.negative j) side use = binding (r.negative j) side use) :
    table (state (k+1)) (lexical (state (k+1))) q = table (state (k+1)) (lexical (state (k+1))) r := by
  rw [ProducerShellRows.fast_eq,ProducerShellRows.fast_eq]
  funext i j
  simp only [ProducerShellRows.fastTable,four_entries,entry,positive,negative]

theorem crossing_of_bindings (k : Nat) (q : Ports)
    (p : ∀ i side use, binding (q.positive i) side use = some (side == i))
    (n : ∀ j side use, binding (q.negative j) side use = some (use == j)) :
    table (state (k+1)) (lexical (state (k+1))) q = crossingRows k := by
  rw [ProducerShellRows.fast_eq]
  funext i j
  simp only [ProducerShellRows.fastTable,four_entries,entry,p,n]
  cases i <;> cases j <;> rfl

theorem operand_of_bindings (k : Nat) (col arg : Bool) (q : Ports)
    (p : ∀ i side use, binding (q.positive i) side use = some ((side == i) && (use == col)))
    (n : ∀ j side use, binding (q.negative j) side use = some ((side == j) && (use == arg))) :
    table (state (k+1)) (lexical (state (k+1))) q = frozenRows k col arg := by
  rw [ProducerShellRows.fast_eq]
  funext i j
  simp only [ProducerShellRows.fastTable,four_entries,entry,p,n]
  cases i <;> cases j <;> cases col <;> cases arg <;> rfl

theorem crossing_table (A : Placement) (k : Nat) :
    table (state (k+1)) (lexical (state (k+1)))
      (rawPorts omega (compileRoot A omega) (crossPos k) (crossNeg k) (steps (k+1)) (state (k+1))) =
      crossingRows k := crossing_of_bindings k _ (front_binding A k) (negative A k)

theorem operand_table (A : Placement) (k : Nat) (col arg : Bool) :
    table (state (k+1)) (lexical (state (k+1)))
      (rawPorts omega (compileRoot A omega) (producers k col arg).pos (producers k col arg).neg
        (steps (k+1)) (state (k+1))) = frozenRows k col arg := operand_of_bindings k col arg _
  (fun i s u => (operand A k col arg i false s u).1) (fun j s u => (operand A k col arg false j s u).2)

/-- The positive producer locates the last beta on a legal source history.
    The complete named graph supplies both endpoint trees independently. -/
def reports : CompleteKeyReference.Reports := fun t net name xs w =>
  ∃ ps cut before after tree, ProducerOperandPorts.oldTree t net name.1 = some tree ∧
    run (initial t) ps = some before ∧ LampingProducerPorts.event net before tree = some (cut,after) ∧
    xs = ps ++ [cut] ∧ table after (transported t xs after) (ports map t net name xs after) = w

private theorem closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

private theorem report_at {net : Net Tag} {name : CompleteMeetingKeys.Key} {p n : Tree} (k : Nat)
    (left : ProducerOperandPorts.oldTree omega net name.1 = some p)
    (right : ProducerOperandPorts.oldTree omega net name.2 = some n)
    (mover : LampingProducerPorts.movingBinder net p = some (OmegaDynamicSource.call k).fn.ports.owner)
    (cells : table (state (k+1)) (lexical (state (k+1)))
      (rawPorts omega net p n (steps (k+1)) (state (k+1))) = target) :
    reports omega net name xs w ↔ xs = steps (k+1) ∧ w = target := by
  have edges : transported omega (steps (k+1)) (state (k+1)) = lexical (state (k+1)) :=
    funext fun _ => funext fun _ => propext (AddressWireTransport.input closed (OmegaDynamicSource.source_history _))
  have allPorts : ports map omega net name (steps (k+1)) (state (k+1)) =
      rawPorts omega net p n (steps (k+1)) (state (k+1)) := by
    simp only [ports,rawPorts,Ports.mk.injEq]
    exact ⟨funext fun i => by simp [map,left], funext fun j => by simp [map,right]⟩
  constructor
  · rintro ⟨ps,cut,before,after,tree,raw,ready,fire,rfl,content⟩
    obtain rfl := Option.some.inj (raw.symm.trans left)
    obtain ⟨rfl,rfl,rfl⟩ := (OmegaLampingProducerPorts.event_iff mover ready).mp fire
    have script : List.replicate k ([] : Addr) ++ [[]] = steps (k+1) := List.replicate_succ'.symm
    rw [script,edges,allPorts] at content
    exact ⟨script,content.symm.trans cells⟩
  · rintro ⟨rfl,rfl⟩
    have ready := OmegaDynamicSource.source_history k
    exact ⟨steps k,[],state k,state (k+1),p,left,ready,(OmegaLampingProducerPorts.event_iff mover ready).mpr
      ⟨rfl,rfl,rfl⟩,List.replicate_succ',by rw [edges,allPorts,cells]⟩

theorem crossing_report (names : ProducerCrossingPorts.Names A nm k) :
    reports omega (compileRoot A omega) nm xs w ↔ xs = steps (k+1) ∧ w = crossingRows k :=
  report_at k names.1 names.2 (OmegaLampingProducerPorts.crossing_mover A k) (crossing_table A k)

theorem operand_report (names : ProducerOperandPorts.Names A nm k col arg) :
    reports omega (compileRoot A omega) nm xs w ↔ xs = steps (k+1) ∧ w = frozenRows k col arg :=
  report_at k names.1 names.2 (OmegaLampingProducerPorts.frozen_mover A k col arg) (operand_table A k col arg)

private abbrev full := ProducerOmegaPeriod.completeTree (SourcePlacementRecovery.fromGraph g) omega g

private theorem full_pair (h : ProducerOmegaPeriod.completeName s = some nm) :
    full s.producers.1 = some nm.1 ∧ full s.producers.2 = some nm.2 := by
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hy,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨hx,hy⟩

private theorem full_output (hp : full p = some x) (hn : full n = some y) :
    full (.output act slot p n) = some (.output act slot x y) := by
  change (full p >>= fun a => full n >>= fun b => some (TotalProducerHistory.Tree.output act slot a b)) = _
  simp [hp,hn]

/-- These are equalities of complete native producer trees. The successor
    negative is row one of this very crossing, and the operand positive is
    its own column output at the same crossing. -/
theorem successor_row (now : ProducerOmegaPeriod.completeName (.crossing k) = some nm)
    (later : ProducerOmegaPeriod.completeName (.crossing (k+1)) = some next) :
    next.2 = CommPortBindings.row nm.1 nm.2 true :=
  Option.some.inj ((full_pair later).2.symm.trans (full_output (full_pair now).1 (full_pair now).2))

theorem operand_column (now : ProducerOmegaPeriod.completeName (.crossing k) = some nm)
    (operand_ : ProducerOmegaPeriod.completeName (.operand k col) = some op) :
    op.1 = CommPortBindings.column nm.1 nm.2 col :=
  Option.some.inj ((full_pair operand_).1.symm.trans (full_output (full_pair now).1 (full_pair now).2))

theorem operand_lapp (named : ProducerOmegaPeriod.completeName (.operand k arg) = some nm) :
    ∃ app front, full (OmegaFrozenHistory.application k) = some app ∧
      full (spread (parents k) 3) = some front ∧
      nm.2 = .output (actionOf .lapp .dupNeg false) (if arg then 2 else 3) app front := by
  have lower := (full_pair named).2
  change (full (OmegaFrozenHistory.application k) >>= fun p => full (spread (parents k) 3) >>= fun n =>
    some (.output (actionOf .lapp .dupNeg false) (if arg then 2 else 3) p n)) = some nm.2 at lower
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp lower
  obtain ⟨b,hb,eq⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨a,b,ha,hb,(Option.some.inj eq).symm⟩

theorem named_legs (h : OmegaAuditedOrigins.Names nm s) :
    ProducerOperandPorts.oldTree omega g nm.1 = some s.producers.1 ∧
      ProducerOperandPorts.oldTree omega g nm.2 = some s.producers.2 := by
  obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y,hy,eq⟩ := Option.bind_eq_some_iff.mp rest
  have pair : (x,y) = s.producers := Option.some.inj eq
  exact ⟨hx.trans (congrArg (fun z => some z.1) pair),hy.trans (congrArg (fun z => some z.2) pair)⟩

theorem shape_report (named : OmegaAuditedOrigins.Names nm s) :
    reports omega g nm xs w ↔ xs = s.script ∧ w = s.rows := by
  obtain ⟨p,n⟩ := named_legs named
  cases s with
  | crossing k => exact crossing_report (A := allLAPP) (k := k) ⟨p,n⟩
  | operand k b => exact operand_report (A := allLAPP) (k := k) (col := b) (arg := b) ⟨p,n⟩

abbrev reader := CompleteKeyReference.reader reports

theorem named_choice (input : r.initialNet = g) (actual : CompleteMeetingKeys.key omega r p n = some nm)
    (named : OmegaAuditedOrigins.Names nm shape) (b : Bool) :
    SourceTableSemantics.Justifies reader omega r p n b ↔ shape.choice = some b := by
  rw [CompleteKeyDecisions.at_key actual,input]
  constructor
  · rintro ⟨xs,w,seen,bit⟩
    obtain ⟨_,rfl⟩ := (shape_report named).mp seen
    exact bit
  · intro bit
    exact ⟨shape.script,shape.rows,(shape_report named).mpr ⟨rfl,rfl⟩,bit⟩

/-- The native cofinality theorem classifies every live reference contact
    of all-LAPP Omega. The retained rows and columns have just the same
    forced decision there, including contacts on competing schedules. -/
theorem waiting (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) l seed r)
    (live : HistoryOracle.LiveFan r p n) (b : Bool) :
    SourceTableSemantics.Justifies reader omega r p n b ↔ b = FrontCopyFanHistory.compareRequests r p n := by
  obtain ⟨s,shape⟩ := ProducerOmegaCofinal.classify pre live
  obtain ⟨nm,actual,code,named⟩ := ProducerOmegaPeriod.actual_name pre live shape
  have zero : s = .crossing 0 → nm = ProducerShellFrontier.firstKey := by
    rintro rfl
    exact Option.some.inj (code.symm.trans (by decide +kernel : ProducerOmegaPeriod.completeName (.crossing 0) = _))
  obtain ⟨xs,w,seen,pick⟩ := (ProducerOmegaCofinal.waiting pre live _).mpr rfl
  have same := ((ProducerEventFamilyExamples.selected_shape pre actual named zero).mp ⟨seen,pick⟩).2.2
  rw [named_choice (RefState.initialNet_of_steps pre) actual named,same,Option.some.injEq,eq_comm]

theorem agreement :
    SourceAllowedRuns.AgreesFrom seed (SourceTableSemantics.Fires reader omega) (RefFire FrontCopyFanHistory.compareRequests) := by
  intro l r pre f u
  constructor
  · rintro ⟨⟨_,edge⟩,explain⟩
    exact SourcePrefixReplay.switch_step edge fun b bit =>
      ((waiting pre (SourcePrefixReplay.fan_active edge bit) b).mp (explain b bit)).symm
  · intro edge
    exact SourceTableSemantics.of_justified edge fun b bit =>
      (waiting pre (SourcePrefixReplay.fan_active edge bit) b).mpr (SourceTableReference.recorded edge bit).symm

theorem all_schedules : ∀ {fs u}, Schedule.Trace (SourceTableSemantics.Fires reader omega) fs seed u ↔
    Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests) fs seed u := fun {_ _} => agreement.traces .nil

/-- Every generation, including both application operands, actually fires
    on a native trajectory admitted by this reader. The recorded name and
    the live pair refer to the same occurrence in that trajectory. -/
theorem occurs (s : Shape) :
    ∃ fs r ps u c nm, Schedule.Trace (SourceTableSemantics.Fires reader omega) fs seed r ∧
      Schedule.Trace (SourceTableSemantics.Fires reader omega) ps r u ∧ c ∈ TraceSourceJoin.contacts r.past ps ∧
      (∃ l, Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) l seed c.state) ∧
      HistoryOracle.LiveFan c.state c.positive c.negative ∧
      CompleteMeetingKeys.key omega c.state c.positive c.negative = some nm ∧
      ProducerOmegaPeriod.completeName s = some nm ∧ OmegaAuditedOrigins.Names nm s := by
  obtain ⟨k,member⟩ : ∃ k, s ∈ ProducerOmegaPeriod.shapes k := by
    cases s with
    | crossing k => exact ⟨k,by simp [ProducerOmegaPeriod.shapes]⟩
    | operand k b => exact ⟨k,by cases b <;> simp [ProducerOmegaPeriod.shapes]⟩
  obtain ⟨fs,r,ps,u,c,nm,start,fire,at_,name,code,both,_⟩ := ProducerOmegaPeriod.all_generations k s member
  have head := ProducerOmegaCofinal.all_schedules.mp start
  have body := (ProducerOmegaCofinal.agreement.traces head.steps).mp fire
  exact ⟨fs,r,ps,u,c,nm,all_schedules.mpr head,(agreement.traces head.steps).mpr body,at_,
    TraceSourceJoin.reached head.steps body c at_,(TraceContactCommit.realized body c at_).1,name,code,both⟩

theorem full_name (s : Shape) : ∃ nm, ProducerOmegaPeriod.completeName s = some nm ∧ OmegaAuditedOrigins.Names nm s := by
  obtain ⟨_,_,_,_,_,nm,_,_,_,_,_,_,name,shape⟩ := occurs s
  exact ⟨nm,name,shape⟩

theorem names_of_complete (code : ProducerOmegaPeriod.completeName s = some nm) : OmegaAuditedOrigins.Names nm s := by
  obtain ⟨_,other,h⟩ := full_name s
  exact Option.some.inj (other.symm.trans code) ▸ h

theorem crossing_event (code : ProducerOmegaPeriod.completeName (.crossing k) = some nm)
    (ran : run (initial omega) xs = some before) :
    (ProducerOperandPorts.oldTree omega g nm.1).bind (LampingProducerPorts.event g before) = some (cut,after) ↔
      xs = steps k ∧ cut = [] ∧ after = state (k+1) := by
  rw [(named_legs (names_of_complete code)).1,Option.bind_some]
  exact OmegaLampingProducerPorts.event_iff (OmegaLampingProducerPorts.crossing_mover allLAPP k) ran

theorem crossing_front (code : ProducerOmegaPeriod.completeName (.crossing k) = some nm) (i : Bool) :
    ((ProducerOperandPorts.oldTree omega g nm.1).bind fun tree =>
      LampingProducerPorts.positive g (state (k+1)) tree i) = some (.binder (arm i)) := by
  rw [(named_legs (names_of_complete code)).1,Option.bind_some]
  exact (OmegaLampingProducerPorts.crossing_ports allLAPP k i false).1

theorem initial_bindings (i side use : Bool) :
    let q := ports FrozenOperandPortBindings.map omega g ProducerShellFrontier.firstKey [[]] (state 1)
    binding (q.positive i) side use = some (side == i) ∧ binding (q.negative i) side use = some (use == i) := by
  cases i <;> cases side <;> cases use <;> decide +kernel

/-- The complete operand name is a real LAPP copy. Consequently the
    existing base interpretation used by the generic history reader selects
    the LAPP variable on this negative endpoint at every generation. -/
theorem operand_fallback (code : ProducerOmegaPeriod.completeName (.operand k arg) = some nm) (j : Bool) :
    FrozenOperandPortBindings.map omega g false nm.2 (steps (k+1)) (state (k+1)) j =
      some (fun v _ => v == leaf j arg) := by
  obtain ⟨_,_,_,_,c,old,_,_,_,⟨_,pre⟩,_,id,canonical,named⟩ := occurs (.operand k arg)
  have eq : old = nm := Option.some.inj (canonical.symm.trans code)
  subst old
  obtain ⟨app,front,_,_,shape⟩ := operand_lapp code
  have raw := (named_legs named).2
  have extracted := CompleteMeetingKeys.legacy_eq ((CompleteMeetingKeys.key_iff.mp id).2)
  change SocketCausality.atNode c.state c.negative .dupNeg = ProducerOperandPorts.oldTree omega c.state.initialNet nm.2 at extracted
  rw [RefState.initialNet_of_steps pre] at extracted
  have feasible := SocketCausality.feasible_of_extract (extracted.trans raw)
  rw [RefState.initialNet_of_steps pre] at feasible
  have shell : ProducerShellPorts.fromTree omega g false nm.2 = none := by
    cases found : ProducerShellPorts.fromTree omega g false nm.2 with
    | none => rfl
    | some tickets =>
      obtain ⟨tree,read,front⟩ := Option.bind_eq_some_iff.mp found
      obtain rfl := Option.some.inj (read.symm.trans raw)
      have impossible := (ProducerShellNative.front_action false feasible front).1
      contradiction
  have noFork : ProducerForkPorts.request omega g nm.2 = none := by rw [shape]; rfl
  have fallback : ProducerPortFamilies.map omega g false nm.2 (steps (k+1)) (state (k+1)) j =
      ProducerOperandPorts.map omega g false nm.2 (steps (k+1)) (state (k+1)) j := by
    change (if (ProducerShellPorts.fromTree omega g false nm.2).isSome ||
      (!false && (ProducerForkPorts.request omega g nm.2).isSome) then _ else _) = _
    simp [shell,noFork]
  have noComm : FrozenOperandPortBindings.map omega g false nm.2 (steps (k+1)) (state (k+1)) j =
      ProducerPortFamilies.map omega g false nm.2 (steps (k+1)) (state (k+1)) j := by
    rw [shape]
    exact congrFun (CommPortBindings.other _ (by decide : actionOf .lapp .dupNeg false ≠ comm)) j
  rw [noComm,fallback]
  unfold ProducerOperandPorts.map
  rw [raw]
  exact (ProducerOperandPorts.arms allLAPP k arg arg false j).2

theorem all_maximal_diverge :
    Schedule.InfiniteRun (Schedule.Unlabelled (SourceTableSemantics.Fires reader omega)) seed ∧
      ∀ {out}, Schedule.MaximalRun (Schedule.Unlabelled (SourceTableSemantics.Fires reader omega)) seed out →
        out = none := by
  constructor
  · have inf := agreement.maximal.mpr (Schedule.MaximalRun.infinite FrontCopyOmegaLoop.reference_all_diverge.1)
    cases inf with | infinite path => exact path
  · exact fun h => FrontCopyOmegaLoop.reference_all_diverge.2 (agreement.maximal.mp h)

end S8S10.PortOrigin.OmegaGridGenerations
