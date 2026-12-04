import S8S10.LampingNeededExpansion

namespace S8S10.PortOrigin.LampingStandardConstruction

open Schedule (Trace)
open Source (Addr binderAt subtermAt)
open Development (Marked)
open FiniteSourceHistory (initial run)
open FrozenResidualTransfer (SiteGraph site observation)
open SourceTableSemantics (Reader Fires)
open ReachableSourceReference (FrozenHalt)
open ConservativeHeadAcceptance (Head)
open IdentityOperandCells (mapCells)

/-- The two positive ports propose binder addresses. The two negative ports
    independently propose variable addresses in one erased source snapshot. -/
structure Ports where
  binders : Bool → List Addr
  variables : Bool → List Addr

def Ports.Valid (p : Ports) (t : Term) : Prop :=
  (∀ i b, b ∈ p.binders i → ∃ a, subtermAt t b = some (.lam a)) ∧
    ∀ j v, v ∈ p.variables j → (binderAt t v).isSome = true

def Ports.candidates (p : Ports) (t : Term) : IdentityOperandCells.Candidates := fun i j =>
  (p.variables j).filter fun v => (binderAt t v).any (p.binders i).contains

/-- The same probe inspects the two distinguished native cells and the
    current source syntax at every input. It may fail. Its output contains
    port addresses, with no input for a patch or for an expected result. -/
abbrev Probe := SiteGraph → Term → Option Ports

def reader (probe : Probe) : Reader := fun t r p n moves rows =>
  ∃ s ports, run (initial t) moves = some s ∧ probe (site r.net p n) s.erase = some ports ∧
    ports.Valid s.erase ∧ rows = IdentityOperandCells.read s (ports.candidates s.erase)

/-- One inverse root contraction with the exact cost of removing its shell. -/
inductive Shell : Term → Term → Nat → Prop where
  | identity (b : Term) : Shell b (IdentityOperandReduction.program b) 2
  | discard (b : Term) (ca : a.Closed) :
      Shell b (DiscardedSourceHistories.program b a) (DiscardedArgumentReference.overhead a)

theorem Shell.closed (w : Shell b t k) (cb : b.Closed) : t.Closed := by
  cases w with
  | identity => exact IdentityNormalDriver.source_closed cb
  | discard _ ca => exact DiscardedArgumentReference.closed cb ca

theorem Shell.beta (w : Shell b t k) (cb : b.Closed) : t.nextBeta = some b := by
  cases w with
  | identity => rfl
  | discard => exact DiscardedSourceHistories.next cb _

private theorem discarded_run (cb : b.Closed) (a : Term) (moves : List Addr) :
    run (initial (DiscardedSourceHistories.program b a)) ([] :: moves) =
      (run (initial b) moves).map (SourceMarkSubstitution.lift DiscardedSourceHistories.bodyOrigin) := by
  obtain ⟨z,fire⟩ : ∃ z, FiniteSourceHistory.step (initial (DiscardedSourceHistories.program b a)) [] =
      some z := ⟨_,rfl⟩
  have atRoot : run (initial (DiscardedSourceHistories.program b a)) ([] ++ [] :: []) = some z := by
    simp [run,fire]
  obtain ⟨ms,u,hms,small,sz⟩ := DiscardedSourceHistories.project cb atRoot List.not_mem_nil
  have nil : ms = [] := List.map_eq_nil_iff.mp hms
  subst ms
  cases small
  rw [run,fire,Option.bind_some,sz,SourceMarkSubstitution.run_eq]

/-- Each transported report has a legal root contraction followed by the
    original script. Both marks of every lexical wire are transported and
    selection is checked after those marks have been read on the new input. -/
theorem Shell.report (w : Shell b t k) (cb : b.Closed)
    (same : site r.net p n = site s.net q m) (rd : reader probe b r p n xs rows) :
    ∃ updated, reader probe t s q m ([] :: xs) updated ∧ BindingChoice.select updated = BindingChoice.select rows := by
  obtain ⟨v,ports,legal,asked,valid,rfl⟩ := rd
  cases w with
  | identity =>
    let lifted := IdentityOperandMarks.lift v
    have erased := IdentityOperandMarks.erase v
    have path := (IdentityOperandMarks.run_iff ..).mpr legal
    refine ⟨_,⟨lifted,ports,path,by rwa [← same,erased],erased ▸ valid,rfl⟩,?_⟩
    rw [erased,IdentityOperandCells.read_lift,IdentityOperandCells.select_mapCells]
  | @discard a b ca =>
    let lifted := SourceMarkSubstitution.lift DiscardedSourceHistories.bodyOrigin v
    have erased := SourceMarkSubstitution.erase DiscardedSourceHistories.bodyOrigin v
    have path : run (initial (DiscardedSourceHistories.program b a)) ([] :: xs) = some lifted := by
      rw [discarded_run cb,legal]; rfl
    refine ⟨_,⟨lifted,ports,path,by rwa [← same,erased],erased ▸ valid,rfl⟩,?_⟩
    rw [erased,DiscardedSourceHistories.cells,IdentityOperandCells.select_mapCells]

private theorem Shell.front (w : Shell b t k) (cb : b.Closed) :
    ∃ fs z, Trace (RefFire (FixedReference.oracle false)) fs (refInit allLAPP t) z ∧
      graphOf z.net = graphOf (compileRoot allLAPP b) ∧
      (∀ f ∈ fs, f.action.pairing = none) ∧ fs.length = k := by
  cases w with
  | identity =>
    exact ⟨_,_,(FrozenHeadBeta.trace _ (IdentityNormalDriver.source_closed cb)).1,
      FrozenResidualTransfer.identity_graph cb,by
        intro f mem
        rcases List.mem_cons.mp mem with rfl | tail
        · rfl
        · cases List.mem_singleton.mp tail; rfl,rfl⟩
  | discard _ ca => exact DiscardedArgumentReference.cleanup cb ca _

private def ReportsMove (R Q : Reader) (b t : Term) : Prop :=
  ∀ {r s : RefState} {p n q m xs rows}, site r.net p n = site s.net q m → R b r p n xs rows →
    ∃ ys updated, Q t s q m ys updated ∧ BindingChoice.select updated = BindingChoice.select rows

private theorem aligned (move : ReportsMove R Q b t)
    (old : Trace (Fires R b) fs r u) (raw : Trace LampingReferenceTraces.AnyFire gs s v)
    (views : gs.map observation = fs.map observation) : Trace (Fires Q t) gs s v := by
  induction old generalizing gs s with
  | nil =>
    cases raw with
    | nil => exact .nil
    | cons => cases views
  | @cons r f x fs u edge tail ih =>
    cases raw with
    | nil => cases views
    | @cons s h y hs z new rest =>
      have parts := List.cons.inj views
      obtain ⟨o,native⟩ := new
      obtain ⟨⟨_,prior⟩,supports⟩ := edge
      have before {g h : RefState} {f : Frame} {oracle : Oracle} (e : RefFire oracle g f h) :
          f.before = g.net := by cases e; rfl
      have point := congrArg Prod.fst parts.1
      simp only [observation,before native,before prior] at point
      apply Trace.cons (SourceTableSemantics.of_justified native ?_) (ih rest parts.2)
      intro d bit
      have action : h.action = f.action := congrArg Prod.snd parts.1
      obtain ⟨xs,rows,rd,sel⟩ := supports d (by rwa [← action])
      obtain ⟨ys,z,seen,kept⟩ := move point.symm rd
      exact ⟨ys,z,seen,kept.trans sel⟩

def fanLog (fs : List Frame) : List (SiteGraph × Bool) :=
  (fs.map observation).filterMap fun (g,a) => a.pairing.map (g,·)

private theorem log_append (fs gs : List Frame) : fanLog (fs ++ gs) = fanLog fs ++ fanLog gs := by
  simp only [fanLog,List.map_append,List.filterMap_append]

private theorem no_log (plain : ∀ f ∈ fs, f.action.pairing = none) : fanLog fs = [] := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have off := plain f List.mem_cons_self
    simpa [fanLog,observation,List.filterMap_cons,off] using ih (fun g m => plain g (List.mem_cons_of_mem _ m))

private theorem first_fan (path : Trace (Fires R t) fs r z) (paid : fanLog fs ≠ []) :
    ∃ k u p n, Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k r u ∧ HistoryOracle.LiveFan u p n := by
  induction path with
  | nil => exact (paid rfl).elim
  | @cons r f s fs z edge tail ih =>
    obtain ⟨_,raw⟩ := edge.1
    cases atFan : f.action.pairing with
    | some d => exact ⟨0,r,_,_,.nil,SourcePrefixReplay.fan_active raw atFan⟩
    | none =>
      have plain : fanLog [f] = [] := no_log (fun g mem => (List.mem_singleton.mp mem) ▸ atFan)
      have still : fanLog fs ≠ [] := by
        intro empty
        apply paid
        exact (log_append [f] fs).trans (by rw [plain,empty]; rfl)
      obtain ⟨_,v,p,n,pre,live⟩ := ih still
      have next := SourcePrefixReplay.switch_step (other := FrontCopyFanHistory.compareRequests) raw
        (fun _ h => by rw [atFan] at h; contradiction)
      exact ⟨_,v,p,n,.cons ⟨_,next⟩ pre,live⟩

theorem outside_of_log (ct : t.Closed) (path : Trace (Fires R t) fs (refInit allLAPP t) z)
    (paid : fanLog fs ≠ []) : ¬ LampingCommCriterion.Covered t := by
  obtain ⟨_,_,_,_,pre,live⟩ := first_fan path paid
  exact LampingNeededExpansion.outside_of_live ct pre live

private theorem Shell.replay (w : Shell b t k) (cb : b.Closed) (move : ReportsMove R Q b t)
    (path : Trace (Fires R b) fs (refInit allLAPP b) u) :
    ∃ gs v, Trace (Fires Q t) gs (refInit allLAPP t) v ∧
      gs.length = k + fs.length ∧ fanLog gs = fanLog fs ∧ graphOf v.net = graphOf u.net := by
  obtain ⟨pre,s,front,same,plain,paid⟩ := w.front cb
  have wf := FixedReference.wellFormed_trace (compileRoot_wellFormed _ _ (w.closed cb)) front
  obtain ⟨hs,v,raw,views,last⟩ := DiscardedNativeSuffix.raw (FiniteNativeReplay.forgetReader path) wf same.symm
  have suffix := aligned move path raw views
  have len : hs.length = fs.length := by simpa using congrArg List.length views
  have log : fanLog hs = fanLog fs := by simp only [fanLog,views]
  exact ⟨_,v,(FrozenExpansionTransfer.report_trace front plain).append suffix,by simp [paid,len],
    by rw [log_append,no_log plain,List.nil_append,log],last.symm⟩

/-- On every finite admitted prefix, including unfinished ones, the residual
    has the same whole graph. Every pointed fan action is retained in order,
    and all native work outside the body is counted. -/
theorem Shell.trace (w : Shell b t k) (cb : b.Closed)
    (path : Trace (Fires (reader probe) b) fs (refInit allLAPP b) u) :
    ∃ gs v, Trace (Fires (reader probe) t) gs (refInit allLAPP t) v ∧
      gs.length = k + fs.length ∧ fanLog gs = fanLog fs ∧ graphOf v.net = graphOf u.net :=
  w.replay cb (fun same rd => let ⟨updated,read,kept⟩ := w.report cb same rd; ⟨_,updated,read,kept⟩) path

theorem Shell.limited_trace (w : Shell b t k) (cb : b.Closed)
    (path : Trace (Fires (SourceTableWitnessBound.limited (reader probe) m) b) fs (refInit allLAPP b) u) :
    ∃ gs v, Trace (Fires (SourceTableWitnessBound.limited (reader probe) (m+1)) t) gs (refInit allLAPP t) v ∧
      gs.length = k + fs.length ∧ fanLog gs = fanLog fs ∧ graphOf v.net = graphOf u.net := by
  apply w.replay cb ?_ path
  intro r s p n q j xs rows same rd
  obtain ⟨updated,read,kept⟩ := w.report cb same rd.2
  exact ⟨[] :: xs,updated,⟨Nat.succ_le_succ rd.1,read⟩,kept⟩

theorem context_trace (ctx : Head b t k) (cb : b.Closed)
    (path : Trace (Fires (reader probe) b) fs (refInit allLAPP b) u) :
    ∃ gs v, Trace (Fires (reader probe) t) gs (refInit allLAPP t) v ∧
      gs.length = k + fs.length ∧ fanLog gs = fanLog fs ∧ graphOf v.net = graphOf u.net := by
  induction ctx with
  | base => exact ⟨_,_,path,by simp,rfl,rfl⟩
  | identity ctx ih =>
    obtain ⟨gs,v,prior,work,log,end_⟩ := ih
    obtain ⟨hs,z,tr,len,acts,last⟩ := (Shell.identity _).trace (ctx.closed cb) prior
    exact ⟨_,z,tr,by omega,acts.trans log,last.trans end_⟩
  | discard ctx ca ih =>
    obtain ⟨gs,v,prior,work,log,end_⟩ := ih
    obtain ⟨hs,z,tr,len,acts,last⟩ := (Shell.discard _ ca).trace (ctx.closed cb) prior
    exact ⟨_,z,tr,by omega,acts.trans log,last.trans end_⟩

private theorem stopped_of_graph {u v : RefState} (wu : FixedReference.WF u) (wv : FixedReference.WF v)
    (end_ : graphOf v.net = graphOf u.net) (stop : ReferenceCertificate.stopped u.net = true) :
    ReferenceCertificate.stopped v.net = true := by
  let o := FixedReference.oracle false
  have old := (ref_terminal_iff o u).mp ((ReferenceCertificate.stopped_iff o u).mp stop)
  exact (ReferenceCertificate.stopped_iff o v).mpr ((ref_terminal_iff o v).mpr
    (DiscardedNativeSuffix.stopped wu wv end_.symm old))

private theorem stopped_of_traces (cb : b.Closed) (ct : t.Closed)
    (old : Trace (Fires R b) fs (refInit allLAPP b) u) (new : Trace (Fires Q t) gs (refInit allLAPP t) v)
    (same : graphOf v.net = graphOf u.net) (clear : ReferenceCertificate.stopped u.net = true) :
    ReferenceCertificate.stopped v.net = true := by
  obtain ⟨_,left⟩ := FiniteNativeReplay.fixed old
  obtain ⟨_,right⟩ := FiniteNativeReplay.fixed new
  exact stopped_of_graph (FixedReference.wellFormed_trace (compileRoot_wellFormed _ _ cb) left)
    (FixedReference.wellFormed_trace (compileRoot_wellFormed _ _ ct) right) same clear

theorem context_halt (ctx : Head b t k) (cb : b.Closed)
    (path : Trace (Fires (reader probe) b) fs (refInit allLAPP b) u)
    (stop : ReferenceCertificate.stopped u.net = true) :
    ∃ gs v, Trace (Fires (reader probe) t) gs (refInit allLAPP t) v ∧ ReferenceCertificate.stopped v.net = true ∧
      gs.length = k + fs.length ∧ fanLog gs = fanLog fs ∧ graphOf v.net = graphOf u.net := by
  obtain ⟨gs,v,tr,len,acts,last⟩ := context_trace ctx cb path
  exact ⟨gs,v,tr,stopped_of_traces cb (ctx.closed cb) path tr last stop,len,acts,last⟩

private theorem Shell.head (w : Shell b t k) : Head b t k := by
  cases w with
  | identity => exact .identity (.base _)
  | discard _ ca => exact .discard (.base _) ca

/-- These inverse contractions no longer contribute a test to the public
    criterion, even when the contracted input can halt only through fans. -/
theorem outside_iff (probe : Probe) : LampingCommCriterion.OutsideExpansion (reader probe) ↔
    ∀ {t u : Term}, t.Closed → ¬ LampingCommCriterion.Covered t → (¬ ∃ k, Shell u t k) →
      t.nextBeta = some u → FrozenHalt (reader probe) u → FrozenHalt (reader probe) t := by
  constructor
  · exact fun exp _ _ ct outside _ => exp ct outside
  · intro rem t u ct outside step halt
    by_cases wrapped : ∃ k, Shell u t k
    · obtain ⟨_,w⟩ := wrapped
      obtain ⟨fs,z,tr,stop⟩ := halt
      obtain ⟨gs,v,path,clear,_⟩ := context_halt w.head ((Term.nextBeta_sound step).scoped ct) tr stop
      exact ⟨gs,v,path,clear⟩
    · exact rem ct outside wrapped step halt

namespace CopiedOperand

open LampingNeededExpansion.Duplicate (value residual suffix last contacts)
open FrozenBetaSimulation.LambdaSpine (duplicatedSelf many)

private abbrev Label := Tag × Bool × Bool

private def arm (g : Net Label) (pos side : Bool) (label : Tag) (slot : Nat) : Prop :=
  ∃ a ∈ g.nodes, (if pos then a.2.2.1 else a.2.2.2) = true ∧
    ∃ b ∈ g.nodes, b.2.1 = label ∧ g.HasWire (.port a.1 (side.toNat+1)) (.port b.1 slot)

private instance (g : Net Label) (pos side : Bool) (label : Tag) (slot : Nat) :
    Decidable (arm g pos side label slot) := by
  unfold arm Net.HasWire
  infer_instance

private theorem arm_present (view : Presentation g h) (hit : arm g pos side label slot) :
    arm h pos side label slot := by
  obtain ⟨⟨a,l⟩,first,mark,⟨b,m⟩,second,tag,edge⟩ := hit
  cases view with
  | rename f inv left right =>
    refine ⟨(f a,l),List.mem_map.mpr ⟨_,first,rfl⟩,mark,(f b,m),List.mem_map.mpr ⟨_,second,rfl⟩,tag,?_⟩
    exact edge.imp (fun w => List.mem_map.mpr ⟨_,w,rfl⟩) (fun w => List.mem_map.mpr ⟨_,w,rfl⟩)
  | order nodes wires => exact ⟨_,nodes.mem_iff.mp first,mark,_,nodes.mem_iff.mp second,tag,
      edge.imp wires.mem_iff.mp wires.mem_iff.mp⟩
  | flip x y rest eq =>
    refine ⟨_,first,mark,_,second,tag,?_⟩
    simp only [Net.HasWire,eq,List.mem_cons,Prod.mk.injEq] at edge ⊢
    grind

/-- Inspect the tag and socket number at the far end of one distinguished
    fan arm. Wire orientation, node numbering and table order are immaterial. -/
def neighbor (g : SiteGraph) (pos side : Bool) (label : Tag) (slot : Nat) : Bool :=
  Quot.lift (fun (net : Net Label) => decide (arm net pos side label slot)) (by
    intro a b view
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨arm_present view,arm_present (RepresentativeLift.presentation_back view)⟩) g

private def binder : Bool → Addr
  | false => [.body,.fn,.arg]
  | true => [.body,.arg]

private def use (copy field : Bool) : Addr :=
  binder copy ++ [.body,if field then .arg else .fn]

/-- A fork arm picks one occurrence in each copy. An application socket
    picks the function or argument occurrence in its own copy. -/
private def variables (g : SiteGraph) (side : Bool) : Option (List Addr) :=
  if neighbor g false side .dupNeg 0 then some [use false side,use true side]
  else if neighbor g false side .app 0 then some [use side false]
  else if neighbor g false side .app 1 then some [use side true]
  else none

/-- A partial port interpretation of a lambda containing two applied
    abstraction operands. The two positive arms identify the copies in
    order. Each negative arm is followed separately to its incident node. -/
def probe (g : SiteGraph) : Term → Option Ports
  | .lam (.app (.app _ (.lam _)) (.lam _)) => do
    guard ([false,true].all fun i => neighbor g true i .nfrcPos 0 ||
      neighbor g true i .dupNeg 1 || neighbor g true i .dupNeg 2)
    let left ← variables g false
    let right ← variables g true
    return ⟨fun i => [binder i],fun j => if j then right else left⟩
  | _ => none

private def valid (p : Ports) (t : Term) : Bool :=
  [false,true].all fun i =>
    (p.binders i).all (fun b => (subtermAt t b).any Term.isLam) &&
    (p.variables i).all (fun v => (binderAt t v).isSome)

private theorem sound_valid (h : valid p t = true) : p.Valid t := by
  have side (i : Bool) := List.all_eq_true.mp h i (show i ∈ [false,true] by cases i <;> simp)
  constructor
  · intro i b mem
    obtain ⟨node,found,lam⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (side i)).1 b mem)
    cases node with
    | lam body => exact ⟨body,found⟩
    | var | app => contradiction
  · intro j v mem
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (side j)).2 v mem

private def computed (c : SourceHistoryJoin.Contact) : Option FanJointWitness.Cells := do
  let s ← run (initial duplicatedSelf) [[]]
  let ports ← probe (site c.state.net c.positive c.negative) s.erase
  guard (valid ports s.erase)
  return IdentityOperandCells.read s (ports.candidates s.erase)

private theorem read_computed (c : SourceHistoryJoin.Contact) (found : computed c = some rows) :
    reader probe duplicatedSelf c.state c.positive c.negative [[]] rows := by
  unfold computed at found
  obtain ⟨s,moves,rest⟩ := (Option.bind_eq_some_iff (x := run (initial duplicatedSelf) [[]])).mp found
  obtain ⟨ports,read,rest⟩ := Option.bind_eq_some_iff.mp rest
  by_cases ok : valid ports s.erase = true
  · have saved : IdentityOperandCells.read s (ports.candidates s.erase) = rows := by simpa [guard,ok] using rest
    exact ⟨s,ports,moves,read,sound_valid ok,saved.symm⟩
  · simp [guard,ok,failure] at rest

private def check (c : SourceHistoryJoin.Contact) : Bool :=
  (computed c).bind BindingChoice.select == some c.answer

private theorem supports (c : SourceHistoryJoin.Contact) (test : check c = true) :
    SourceTableSemantics.Justifies (SourceTableWitnessBound.limited (reader probe) 1)
      duplicatedSelf c.state c.positive c.negative c.answer := by
  obtain ⟨rows,seen,choice⟩ := Option.bind_eq_some_iff.mp (beq_iff_eq.mp test)
  exact ⟨[[]],rows,⟨Nat.le_refl _,read_computed c seen⟩,choice⟩

private def lexical (c : SourceHistoryJoin.Contact) : Option FanJointWitness.Cells :=
  ((DynamicBinderMeeting.locate c.state c.positive c.negative).map
    fun (d : DynamicBinderContact.Description) => d.cell (initial duplicatedSelf)).orElse fun _ =>
      (FrozenFanContact.locate c.state c.positive c.negative).map
        fun (d : FrozenFanContact.Site) => d.cell (initial duplicatedSelf)

private theorem read_lexical (c : SourceHistoryJoin.Contact) (found : lexical c = some rows)
    (sel : BindingChoice.select rows = some d) :
    SourceBindingAgreement.Read duplicatedSelf c.state c.positive c.negative [] rows := by
  cases dyn : DynamicBinderMeeting.locate c.state c.positive c.negative with
  | some desc =>
    have same : desc.cell (initial duplicatedSelf) = rows := by simpa [lexical,dyn] using found
    subst rows
    exact SourceBindingAgreement.Read.dynamic dyn rfl
      ((DynamicBinderContact.answer_iff (.refl (initial duplicatedSelf)) desc).mp sel).1
  | none =>
    cases fr : FrozenFanContact.locate c.state c.positive c.negative with
    | none => simp [lexical,dyn,fr] at found
    | some desc =>
      have same : desc.cell (initial duplicatedSelf) = rows := by simpa [lexical,dyn,fr] using found
      subst rows
      exact SourceBindingAgreement.Read.frozen fr rfl ((BindingChoice.select_eq_some_iff ..).mp sel).1

private def compareRows (c : SourceHistoryJoin.Contact) : Option Bool := do
  let a ← computed c
  let b ← lexical c
  return [false,true].all fun i => [false,true].all fun j => a i j == b i j

private abbrev body := Term.lam (many 2 (.var 0) (.var 1))
private def front := [FrozenHeadBeta.rotationEvent body ReferenceExamples.dupTerm,
  FrozenHeadBeta.betaEvent body ReferenceExamples.dupTerm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checks : contacts.all check = true ∧ (fanLog (front ++ suffix)).map Prod.snd = [false,true,true] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem row_check : contacts.all (fun c => compareRows c == some true) = true := by decide +kernel

/-- At each of the three contacts the old producer-based reader on the
    initial source and the graph-arm probe on the true beta successor read
    exactly the same variable and binder marks in all four ordered cells. -/
theorem same_lexical_rows (c) (mem : c ∈ contacts) : ∃ rows,
    SourceBindingAgreement.Read duplicatedSelf c.state c.positive c.negative [] rows ∧
    reader probe duplicatedSelf c.state c.positive c.negative [[]] rows ∧
    BindingChoice.select rows = some c.answer := by
  have same := beq_iff_eq.mp (List.all_eq_true.mp row_check c mem)
  obtain ⟨a,computed_,rest⟩ := Option.bind_eq_some_iff.mp same
  obtain ⟨b,lexical_,eq⟩ := Option.bind_eq_some_iff.mp rest
  have audited := Option.some.inj eq
  have both (i : Bool) : i ∈ [false,true] := by cases i <;> simp
  have ab : a = b := funext fun i => funext fun j => beq_iff_eq.mp
    (List.all_eq_true.mp (List.all_eq_true.mp audited i (both i)) j (both j))
  have pick : BindingChoice.select a = some c.answer := by
    have hit := List.all_eq_true.mp checks.1 c mem
    simpa [check,computed_] using hit
  exact ⟨a,read_lexical c (ab ▸ lexical_) pick,read_computed c computed_,pick⟩

private theorem limited_trace : Trace (Fires (SourceTableWitnessBound.limited (reader probe) 1) duplicatedSelf) (front ++ suffix)
    (refInit allLAPP duplicatedSelf) last := by
  have h : Trace (RefFire (FixedReference.oracle false)) front (refInit allLAPP duplicatedSelf) residual :=
    (FrozenHeadBeta.trace _ LampingNeededExpansion.Duplicate.closed).1
  have plain (f) (mem : f ∈ front) : f.action.pairing = none := by
    rcases List.mem_cons.mp mem with rfl | rest
    · rfl
    · cases List.mem_singleton.mp rest; rfl
  exact (FrozenExpansionTransfer.report_trace h plain).append ((LampingNeededExpansion.Duplicate.suffix_iff _).mpr
    (fun c mem => supports c (List.all_eq_true.mp checks.1 c mem)))

private theorem body_trace : Trace (Fires (reader probe) duplicatedSelf) (front ++ suffix)
    (refInit allLAPP duplicatedSelf) last :=
  SourceTableSemantics.mono_trace (P := SourceTableWitnessBound.limited (reader probe) 1) (fun h => h.2) limited_trace

/-- Every finite nesting around this mixed-fan body has a source-admitted
    whole-net halt. One genuine COMM and two ANN remain in order. The final
    ordinary root and Flatency's needed graph both return the displayed term. -/
theorem contexts (ctx : Head duplicatedSelf t k) :
    ∃ fs z, Trace (Fires (reader probe) t) fs (refInit allLAPP t) z ∧
      ReferenceCertificate.stopped z.net = true ∧ fs.length = k + 25 ∧
      (fanLog fs).map Prod.snd = [false,true,true] ∧ ReadsRoot z.net value ∧
      ∃ has, NeededResultSpec.result (ctx.closed LampingNeededExpansion.Duplicate.closed) has =
        LampingProjection.encode value := by
  have ct := LampingNeededExpansion.Duplicate.closed
  obtain ⟨gs,z,path,stop,len,bits,lastEq⟩ := context_halt ctx ct body_trace LampingNeededExpansion.Duplicate.audit.2.2.1
  have size : (front ++ suffix).length = 25 := by
    rw [List.length_append,LampingNeededExpansion.Duplicate.audit.2.1]; rfl
  have rd : ReadsRoot z.net value := by
    change GraphReadsRoot (graphOf z.net) value
    apply (Readback.graphRoot_spec ..).mpr
    rw [lastEq]
    exact LampingNeededExpansion.Duplicate.audit.2.2.2
  have nf := (ctx.normalForms ct value).mpr FrozenBetaSimulation.LambdaSpine.self_reported.2.1
  exact ⟨gs,z,path,stop,by rwa [size] at len,by rw [bits,checks.2],rd,
    (NeededResultSpec.graph_result_iff (ctx.closed ct)).mp ((LampingProjection.lampingResult_iff (ctx.closed ct)).mpr nf)⟩

theorem outside (ctx : Head duplicatedSelf t k) : ¬ LampingCommCriterion.Covered t := by
  obtain ⟨_,_,path,_,_,acts,_⟩ := contexts ctx
  exact outside_of_log (ctx.closed LampingNeededExpansion.Duplicate.closed) path (fun no => by simp [no] at acts)

open IdentitySpineDriver (identity spine)

private def delay : Term → Nat
  | .app f a => if f = identity then delay a + 1 else 1
  | _ => 0

private theorem delay_beta (step : t.Beta u) : delay t ≤ delay u + 1 := by
  induction step with
  | contract body a =>
    by_cases id : Term.lam body = identity
    · have eq : body = .var 0 := Term.lam.inj id
      subst body
      simp [delay,identity,Term.instantiate,Term.substitute]
    · simp [delay,id]
  | @fn f next a step ih =>
    by_cases id : f = identity
    · subst f
      cases step with | body h => cases h
    · simp [delay,id]
  | @arg a next f step ih =>
    by_cases id : f = identity <;> simp [delay,id] <;> omega
  | body => simp [delay]

private theorem delay_run (done_ : run s xs = some z) : delay s.erase ≤ xs.length + delay z.erase := by
  induction xs generalizing s with
  | nil => cases done_; simp
  | cons p xs ih =>
    obtain ⟨u,beta,rest⟩ := Option.bind_eq_some_iff.mp done_
    have first := delay_beta (FiniteSourceHistory.step_beta beta)
    have later := ih rest
    simp only [List.length_cons]
    omega

private theorem spine_delay (n : Nat) : delay (spine n duplicatedSelf) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spine,delay,ih]

private theorem reads_lambda (seen : probe g t = some ports) : delay t = 0 := by
  cases t with
  | lam => rfl
  | var | app => cases seen

private theorem limited_halt (n : Nat) :
    FrozenHalt (SourceTableWitnessBound.limited (reader probe) (n+1)) (spine n duplicatedSelf) := by
  induction n with
  | zero => exact ⟨_,_,limited_trace,LampingNeededExpansion.Duplicate.audit.2.2.1⟩
  | succ n ih =>
    obtain ⟨fs,u,old,clear⟩ := ih
    have cb := IdentitySpineDriver.closed LampingNeededExpansion.Duplicate.closed n
    let w := Shell.identity (spine n duplicatedSelf)
    obtain ⟨gs,v,new,_,_,lastEq⟩ := w.limited_trace cb old
    exact ⟨gs,v,new,stopped_of_traces cb (w.closed cb) old new lastEq clear⟩

private theorem spine_context (n : Nat) : Head duplicatedSelf (spine n duplicatedSelf) (2*n) := by
  induction n with
  | zero => exact .base _
  | succ n ih => simpa only [Nat.mul_succ,Nat.add_comm (2*n) 2] using Head.identity ih

private theorem no_report_halt (ct : t.Closed) (ctx : Head duplicatedSelf t k)
    (noneAt : ∀ {r p n xs rows}, ¬ R t r p n xs rows) : ¬ FrozenHalt R t := by
  rintro ⟨fs,z,path,stop⟩
  have off {s v gs} (run_ : Trace (Fires R t) gs s v) : ∀ f ∈ gs, f.action.pairing = none := by
    induction run_ with
    | nil => simp
    | @cons s f u more end_ edge _ ih =>
      intro j atJ
      rcases List.mem_cons.mp atJ with rfl | later
      · cases bit : j.action.pairing with
        | none => rfl
        | some d =>
          obtain ⟨_,_,table,_⟩ := edge.2 d bit
          exact (noneAt table).elim
      · exact ih j later
  obtain ⟨_,raw⟩ := FiniteNativeReplay.fixed path
  have fixed := FixedReference.switch_trace raw (off path) (FixedReference.oracle false)
  obtain ⟨_,_,mixed,_,_,acts,_⟩ := contexts ctx
  obtain ⟨_,_,p,n,pre,live⟩ := first_fan mixed (fun empty => by simp [empty] at acts)
  obtain ⟨_,prefixRun,_⟩ := pre.labels
  exact (FanFreeDescent.no_exposed (compileRoot_wellFormed _ _ ct) fixed
    ((ReferenceCertificate.stopped_iff ..).mp stop) (off path) prefixRun).2.2 p n live

/-- The least per-contact source-script budget grows exactly with the
    number of surrounding identities. Necessity applies to every schedule
    and every legal choice of source redexes. -/
theorem witness_budget (n m : Nat) :
    FrozenHalt (SourceTableWitnessBound.limited (reader probe) m) (spine n duplicatedSelf) ↔ n + 1 ≤ m := by
  constructor
  · intro stopped
    by_cases miss : n + 1 ≤ m
    · exact miss
    exfalso
    apply no_report_halt (IdentitySpineDriver.closed LampingNeededExpansion.Duplicate.closed n) (spine_context n) ?_ stopped
    rintro r p q xs rows ⟨len,s,ports,legal,seen,_,_⟩
    have needed := delay_run legal
    rw [FiniteSourceHistory.initial_erase,spine_delay,reads_lambda seen,Nat.add_zero] at needed
    exact miss (by omega)
  · intro enough
    obtain ⟨fs,z,path,clear⟩ := limited_halt n
    exact ⟨fs,z,SourceTableSemantics.mono_trace (P := SourceTableWitnessBound.limited (reader probe) (n+1))
      (fun read => ⟨Nat.le_trans read.1 enough,read.2⟩) path,clear⟩

/-- With any positive fixed budget there is an identity redex whose
    contracted operand has an admitted halt and whose frozen source has none. -/
theorem bounded_fails (n : Nat) :
    ¬ LampingCommCriterion.OutsideExpansion (SourceTableWitnessBound.limited (reader probe) (n+1)) := by
  intro expand
  have ctx := spine_context (n+1)
  have ct := ctx.closed LampingNeededExpansion.Duplicate.closed
  have before := expand ct (outside ctx) (show (spine (n+1) duplicatedSelf).nextBeta = some (spine n duplicatedSelf) from rfl)
    (limited_halt n)
  have impossible := (witness_budget (n+1) (n+1)).mp before
  omega

end CopiedOperand

namespace LexicalGap

open FrozenBetaSimulation.LambdaSpine (closedData closedValue result closedData_step closedData_normalizes)
open FrontCopyFanHistory (compareRequests)

abbrev source := closedData 2
abbrev reduct := result 2 closedValue
def waiting := Nat.repeat (ReferenceDriver.tick compareRequests) 20 (refInit allLAPP source)

private theorem closed : source.Closed := by
  simp [source,closedData,FrozenBetaSimulation.LambdaSpine.wrapper,FrozenBetaSimulation.LambdaSpine.many,
    closedValue,Term.Closed,Term.Scoped]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem inspection :
    (⟨28,57,.dupPos,.dupNeg⟩ : PortOrigin.Trace.Move) ∈ First.moves waiting.net ∧
    DynamicBinderMeeting.locate waiting 28 57 = none ∧ FrozenFanContact.locate waiting 28 57 = none ∧
    GeneralIdentityBindings.locate waiting 28 57 = none := by decide +kernel

private theorem live : HistoryOracle.LiveFan waiting 28 57 :=
  (First.mem_moves waiting.net ⟨28,57,.dupPos,.dupNeg⟩).mp inspection.1

theorem no_halt : ¬ FrozenHalt SourceBindingAgreement.Read source := by
  rintro ⟨fs,z,path,stop⟩
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 20 (refInit allLAPP source)
  obtain ⟨_,_,_,_,_,⟨desc,where_,_⟩,_⟩ := SourceTableReference.witness_of_halt SourceReadJoin.compatible closed
    path stop pre live
  change SourceBindingAgreement.Located waiting 28 57 desc at where_
  cases desc with
  | dynamic => exact Option.noConfusion (inspection.2.1.symm.trans where_)
  | frozen => exact Option.noConfusion (inspection.2.2.1.symm.trans where_)
  | identity => exact Option.noConfusion (inspection.2.2.2.symm.trans where_)

/-- Retrying every marked script and changing the schedule cannot repair
    this particular older reader. The counterexample has a single root beta
    to a closed normal form with an ordinary whole-net halt. -/
theorem counterexample :
    ¬ LampingCommCriterion.Covered source ∧ source.nextBeta = some reduct ∧
      FrozenHalt SourceBindingAgreement.Read reduct ∧ ¬ FrozenHalt SourceBindingAgreement.Read source := by
  have next := closedData_step 2
  have cr := (Term.nextBeta_sound next).scoped closed
  obtain ⟨_,_,cert⟩ := IdentitySpineSeeds.normal cr (closedData_normalizes 2).2 allLAPP
  obtain ⟨fs,z,tr,halt,free,_,_⟩ := cert.realize (r := refInit allLAPP reduct) (compileRoot_wellFormed _ _ cr)
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 20 (refInit allLAPP source)
  exact ⟨LampingNeededExpansion.outside_of_live closed pre live,next,
    ⟨fs,z,FrozenExpansionTransfer.report_trace tr free,(ReferenceCertificate.stopped_iff ..).mpr halt⟩,no_halt⟩

theorem not_outside_expansion : ¬ LampingCommCriterion.OutsideExpansion SourceBindingAgreement.Read := by
  intro expand
  obtain ⟨outside,step,halt,missing⟩ := counterexample
  exact missing (expand closed outside step halt)

end LexicalGap

end S8S10.PortOrigin.LampingStandardConstruction
