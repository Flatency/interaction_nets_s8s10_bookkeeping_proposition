import S8S10.ConservativeProducerSites
import S8S10.FrozenResidualTransfer
import S8S10.CompleteKeySpecification
import S8S10.TotalProducerJoin

namespace S8S10.PortOrigin.ConservativeProducerExpansion

open TotalProducerPolicy (Node Record Policy decode machine oracle)
open TotalProducerHistory (Tree extract)
open CompiledSiteNames (Name seed)
open ConservativeProducerRoot (graft lifted)
open ConservativeProducerSites (relocated after_beta_site)
open IdentityOperandReduction (program)
open FrozenHeadBeta (afterBeta initial base)
open Schedule (Trace Steps Terminal)
open RepresentativeFire (Names)

abbrev sig := cellSignature (Record Name) Empty

def node : Node Name → Node Name
  | .core a r => .core a (r.map graft)
  | .manager _ m => nomatch m

abbrev image := Graph.mapLabels node

private theorem mem : (i,.core a r) ∈ (TotalProducerPolicy.decorate g lab).nodes ↔
    (i,a) ∈ g.nodes ∧ lab i a = r := by
  constructor
  · intro h
    obtain ⟨⟨j,b⟩,live,eq⟩ := List.mem_map.mp h
    cases eq; exact ⟨live,rfl⟩
  · rintro ⟨live,rfl⟩
    exact List.mem_map.mpr ⟨_,live,rfl⟩

private theorem label {lab : Nat → Tag → Record Name} :
    (TotalProducerPolicy.decorate g lab).mapLabels node = TotalProducerPolicy.decorate g (fun i a => (lab i a).map graft) := by
  cases g
  simp [TotalProducerPolicy.decorate,Net.mapLabels,List.map_map,node,Function.comp_def]

private theorem label_wf (wf : g.WellFormed nativeSignature bd) (lab : Nat → Tag → Record Name) :
    (TotalProducerPolicy.decorate g lab).WellFormed sig bd := by
  change (TotalProducerPolicy.decorate g lab).wellFormedB sig bd = true
  rwa [TotalProducerPolicy.decorate_wf]

/-- A literal two-step residual, with its full history and all its source
    labels, represents the entire initial operand graph in the image of graft.
    Isomorphism respects both the wiring and the source labels. -/
theorem residual_graph (ct : t.Closed) :
    image (graphOf (TotalProducerPolicy.decode (compileRoot allLAPP t) (seed allLAPP t) (refInit allLAPP t))) =
      graphOf (TotalProducerPolicy.decode (compileRoot allLAPP (program t)) (seed allLAPP (program t)) (afterBeta (.var 0) t)) := by
  let o := FixedReference.oracle false
  have cw : (program t).Closed := IdentityNormalDriver.source_closed ct
  obtain ⟨f,v,e,u,names,one,two,_,_,_,_,_,_,geom⟩ := IdentityOperandReduction.frozen_names o allLAPP ct rfl
  obtain ⟨first,second⟩ := FrozenHeadSchedule.reference o cw
  obtain ⟨_,rfl⟩ := (first _ _).mp one
  obtain ⟨_,rfl⟩ := (second _ _).mp two
  let g := compileRoot allLAPP t
  let lab := extract (seed allLAPP t) g []
  let h := (afterBeta (.var 0) t).net
  let lab' := extract (seed allLAPP (program t)) (compileRoot allLAPP (program t)) (afterBeta (.var 0) t).past
  change graphOf ((TotalProducerPolicy.decorate g lab).mapLabels node) = graphOf (TotalProducerPolicy.decorate h lab')
  rw [label]
  have wh := FixedReference.wellFormed (FixedReference.wellFormed (compileRoot_wellFormed allLAPP _ cw) one) two
  apply IdentityOperandReduction.graph_of_forward names (label_wf (compileRoot_wellFormed allLAPP t ct) _)
    (label_wf wh _)
  · intro i cell
    cases cell with
    | manager _ m => exact nomatch m
    | core a rec =>
      rw [mem,mem]
      have transport : (i,a) ∈ g.nodes ↔ (names.name i,a) ∈ h.nodes := geom.nodes i a
      rw [← transport]
      apply and_congr_right
      intro live
      obtain ⟨name,named⟩ := CompiledSiteNames.seed_total live
      have moved : names.name i = relocated t i := by
        by_cases x : i = 0
        · subst i; exact geom.root
        · simpa [relocated,x] using geom.shifted (Nat.pos_of_ne_zero x) live
      have record : lab' (relocated t i) a = some (graft (.input name)) := after_beta_site ct named
      have hit : lab i a = some (.input name) := by
        change (i,a) ∈ g.nodes at live
        simp only [lab,extract,if_pos live,named,Option.map_some]
      change (lab i a).map graft = rec ↔ lab' (names.name i) a = rec
      rw [moved,record,hit]
      rfl
  · exact geom.wires

private abbrev patch (k : Patch (Record Name) Empty) : Patch (Record Name) Empty :=
  ⟨k.rhs.mapLabels node,k.commit⟩

private def newborn (act : Action) (slot : Nat) (p n : Record Name) : Option (Tree Name) := do
  return .output act slot (← p) (← n)

private abbrev fanBit (pick : Policy Name) (a b : Tag) (p n : Record Name) :=
  if a = .dupPos ∧ b = .dupNeg then pick p n else false

private def rhs (pick : Policy Name) (a b : Tag) (p n : Record Name) : Option (Patch (Record Name) Empty) := do
  let bit := fanBit pick a b p n
  let g ← nativeRhs bit a b
  let act := actionOf a b bit
  return ⟨TotalProducerPolicy.decorate g (fun slot _ => newborn act slot p n),some act⟩

private theorem graft_pick (pick : Policy Name) (p n : Record Name) :
    lifted pick (p.map graft) (n.map graft) = pick p n := by
  cases p <;> cases n <;> simp [lifted,ConservativeProducerRoot.unroll_graft]

private theorem rule (pick : Policy Name) (a b : Node Name) :
    (machine (lifted pick)).rule (node a) (node b) = ((machine pick).rule a b).map patch := by
  cases a with
  | manager _ m => exact nomatch m
  | core a p =>
    cases b with
    | manager _ m => exact nomatch m
    | core b n =>
      change rhs (lifted pick) a b (p.map graft) (n.map graft) = (rhs pick a b p n).map patch
      unfold rhs fanBit
      rw [graft_pick]
      dsimp only
      cases nativeRhs (if a = .dupPos ∧ b = .dupNeg then pick p n else false) a b with
      | none => rfl
      | some g =>
        simp only [bind,Option.bind,pure,Pure.pure,Option.map_some,patch,label]
        cases p <;> cases n <;> rfl

private theorem principal (a : Node Name) : sig.principal (node a) = sig.principal a := by
  cases a with | core => rfl | manager _ m => exact nomatch m

private theorem aux (a : Node Name) : sig.aux (node a) = sig.aux a := by
  cases a with | core => rfl | manager _ m => exact nomatch m

private theorem next (g : Net (Node Name)) : (g.mapLabels node).nextId = g.nextId := by
  obtain ⟨ns,ws⟩ := g
  induction ns with
  | nil => rfl
  | cons a ns ih => exact congrArg (max (a.1+1)) ih

private theorem contract_image (g w : Net (Node Name)) (i j : Nat) (a b : Node Name) :
    (contract sig g i j a b w).mapLabels node =
      contract sig (g.mapLabels node) i j (node a) (node b) (w.mapLabels node) := by
  unfold contract
  rw [next,aux,aux]
  unfold Net.mapLabels
  simp only [Net.mk.injEq,List.map_append,List.map_map,List.filter_map]
  exact ⟨by congr 1,trivial⟩

private theorem forward_active (h : ActiveAt sig g i j a b) :
    ActiveAt sig (g.mapLabels node) i j (node a) (node b) :=
  ⟨h.1,List.mem_map_of_mem (f := fun v => (v.1,node v.2)) h.2.1,
    List.mem_map_of_mem (f := fun v => (v.1,node v.2)) h.2.2.1,
    (principal a).trans h.2.2.2.1,(principal b).trans h.2.2.2.2.1,h.2.2.2.2.2⟩

def mapEvent (e : ProducerEventDiamond.Event (Record Name) Empty) : ProducerEventDiamond.Event (Record Name) Empty :=
  ⟨node e.pos,node e.neg,e.charge⟩

theorem image_step (e : ProducerEventDiamond.Edge (machine pick) g c h) :
    ProducerEventDiamond.Edge (machine (lifted pick)) (image g) (mapEvent c) (image h) := by
  cases e with
  | @fire g i j a b k active selected =>
    have hit : (machine (lifted pick)).rule (node a) (node b) = some (patch k) := by rw [rule,selected]; rfl
    change ProducerEventDiamond.Edge _ (graphOf _) _ (graphOf ((contract sig g i j a b k.rhs).mapLabels node))
    rw [contract_image]
    simpa only [mapEvent,patch,noManagers] using ProducerEventDiamond.Edge.fire (forward_active active) hit

theorem image_trace (tr : Trace (ProducerEventDiamond.Edge (machine pick)) es g h) :
    Trace (ProducerEventDiamond.Edge (machine (lifted pick))) (es.map mapEvent) (image g) (image h) := by
  induction tr with
  | nil => exact .nil
  | cons step _ ih => exact .cons (image_step step) ih

abbrev graph (t : Term) (r : RefState) :=
  graphOf (TotalProducerPolicy.decode (compileRoot allLAPP t) (seed allLAPP t) r)
abbrev choice (t : Term) (pick : Policy Name) := oracle (compileRoot allLAPP t) (seed allLAPP t) pick
abbrev log (t : Term) (past fs : List Frame) := TotalProducerPolicy.events (compileRoot allLAPP t) (seed allLAPP t) past fs

private theorem core_image (g : Net (Node Name)) :
    (g.mapLabels node).mapLabels Cell.coreTag = g.mapLabels Cell.coreTag := by
  have core (a : Node Name) : Cell.coreTag (node a) = Cell.coreTag a := by
    cases a with | core => rfl | manager _ m => exact nomatch m
  cases g; simp [Net.mapLabels,List.map_map,Function.comp_def,core]

theorem erase_eq (eq : graph (program t) v = image (graph t u)) : graphOf v.net = graphOf u.net := by
  have same := congrArg (Graph.mapLabels Cell.coreTag) eq
  rw [show Graph.mapLabels Cell.coreTag (graph (program t) v) = graphOf v.net from TotalProducerPolicy.erase ..] at same
  change graphOf v.net = graphOf (((TotalProducerPolicy.decode _ _ u).mapLabels node).mapLabels Cell.coreTag) at same
  rw [core_image] at same
  exact same.trans (TotalProducerPolicy.erase ..)

/-- Every finite schedule of the operand can be replayed from the actual
    two-step wrapper residual. Both ordered input records of every event
    undergo the same source graft. No port evidence or termination is assumed. -/
theorem suffix (ct : t.Closed) (run : Trace (RefFire (choice t pick)) fs (refInit allLAPP t) u) :
    ∃ gs v, Trace (RefFire (choice (program t) (lifted pick))) gs (afterBeta (.var 0) t) v ∧
      graph (program t) v = image (graph t u) ∧
      log (program t) (afterBeta (.var 0) t).past gs = (log t [] fs).map mapEvent ∧
      gs.length = fs.length ∧ graphOf v.net = graphOf u.net := by
  let o := choice (program t) (lifted pick)
  have cw : (program t).Closed := IdentityNormalDriver.source_closed ct
  have prefixRun := (FrozenHeadBeta.trace o cw).1
  have wf := FixedReference.wellFormed_trace (compileRoot_wellFormed allLAPP _ cw) prefixRun
  have wanted := image_trace (TotalProducerPolicy.detailed
    (g := compileRoot allLAPP t) (base := seed allLAPP t) (choose := pick) run)
  rw [residual_graph ct] at wanted
  obtain ⟨gs,v,path,eq,events⟩ := TotalProducerJoin.reflect (g := compileRoot allLAPP (program t))
    (base := seed allLAPP (program t)) (choose := lifted pick) wf wanted
  have count := congrArg List.length events
  simp only [List.length_map,TotalProducerPolicy.length_events] at count
  exact ⟨gs,v,path,eq,events,count,erase_eq eq⟩

private theorem terminal (left : FixedReference.WF u) (right : FixedReference.WF v)
    (eq : graphOf v.net = graphOf u.net) (stop : NoActivePair nativeSignature u.net) : NoActivePair nativeSignature v.net := by
  have same : FixedReference.state v right = FixedReference.state u left := Subtype.ext eq
  have small := (FixedReference.terminal_iff left false).mpr ((ref_terminal_iff _ _).mpr stop)
  exact (ref_terminal_iff _ _).mp ((FixedReference.terminal_iff right false).mp (same ▸ small))

/-- A native halting witness at t gives one at I t with exactly two extra
    structural firings. The wrapper choice is obtained explicitly from the
    operand policy; it has the same answers on all reachable grafted pairs. -/
theorem expansion (ct : t.Closed) (run : Trace (RefFire (choice t pick)) fs (refInit allLAPP t) u)
    (stop : NoActivePair nativeSignature u.net) :
    ∃ hs v, Trace (RefFire (choice (program t) (lifted pick))) hs (refInit allLAPP (program t)) v ∧
      hs.length = fs.length+2 ∧ graph (program t) v = image (graph t u) ∧
      NoActivePair nativeSignature v.net ∧ graphOf v.net = graphOf u.net := by
  obtain ⟨gs,v,path,eq,_,len,bare⟩ := suffix ct run
  let o := choice (program t) (lifted pick)
  have cw : (program t).Closed := IdentityNormalDriver.source_closed ct
  have head := (FrozenHeadBeta.trace o cw).1
  have full := head.append path
  exact ⟨_,v,full,by simp [len],eq,
    terminal (FixedReference.wellFormed_trace (compileRoot_wellFormed allLAPP _ ct) run)
      (FixedReference.wellFormed_trace (compileRoot_wellFormed allLAPP _ cw) full) bare stop,bare⟩

theorem schedules (ct : t.Closed) (run : Trace (RefFire (choice t pick)) fs (refInit allLAPP t) u)
    (stop : NoActivePair nativeSignature u.net)
    (other : Schedule.MaximalRun (RefStep (choice (program t) (lifted pick))) (refInit allLAPP (program t)) out) :
    ∃ v, out = some (fs.length+2,v) ∧ graph (program t) v = image (graph t u) ∧ graphOf v.net = graphOf u.net := by
  obtain ⟨hs,w,full,len,shape,halt,bare⟩ := expansion ct run stop
  obtain ⟨v,end_,mapped,plain⟩ := TotalProducerPolicy.all_schedules
    (g := compileRoot allLAPP (program t)) (base := seed allLAPP (program t)) (choose := lifted pick)
    (compileRoot_wellFormed _ _ (IdentityNormalDriver.source_closed ct)) full.steps ((ref_terminal_iff _ _).mpr halt) other
  exact ⟨v,len ▸ end_,mapped.trans shape,plain.trans bare⟩

end S8S10.PortOrigin.ConservativeProducerExpansion
