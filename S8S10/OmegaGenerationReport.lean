import S8S10.LampingCoincidentEvents
import S8S10.LampingMarkedPortSpec
import S8S10.LampingUniqueSocketUse
import S8S10.OmegaLampingProducerPorts
import S8S10.AffinePlacements

namespace S8S10.PortOrigin.OmegaGenerationReport

open Lamping
open Development (Mark Marked)
open Source (Addr)
open OmegaDynamicSource (call arm parents spread)
open OmegaLampingProducerPorts (state history leaf)
open ReferenceExamples (omega)
open LampingProjection (encode address direction familyAt)
open ProducerBindingTransport (Key key)
open LampingProducerPorts (event movingBinder binderEvent)
open FiniteSourceHistory (initial run)
open LampingSourceTableReader (Window markings script)
open LampingPrefixObservation (Stage stageAt tail)
open LampingResidualCutReader (combined)

abbrev paths (k : Nat) : List Lambda.Path := List.replicate k []
abbrev steps (k : Nat) : List Addr := List.replicate k []

theorem history_paths (k : Nat) : (history k).derivation.paths = paths k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [history,Lambda.ParallelHistory.derivation_append,Lambda.Derivation.append,ih] using
      (List.replicate_succ' (n := k) (a := ([] : Lambda.Path))).symm

private theorem legal (k : Nat) : LampingContactAudit.Legal omega (paths k) :=
  ⟨_,history k,OmegaLampingProducerPorts.complete k,history_paths k⟩

private theorem from_paths (k : Nat) : (paths k).map address = steps k := by simp [paths,steps,address]

private theorem family (k : Nat) : familyAt (encode omega) (paths k) [] = some [[]] := by
  rw [← history_paths]
  exact LampingCoincidentEvents.only_family _ (by decide)

private theorem omega_tail : tail (encode omega) [] (encode omega) [[]] [[]] = [] := by decide

private def closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

/-- Both fields are obtained by interpreting the producer trees in the compiled
    input. The negative node may name a variable fork or a moving request. -/
def Located (g : Net Tag) (pair : Key) (k : Nat) : Prop :=
  movingBinder g pair.1 = some (call k).fn.ports.owner ∧
    (DynamicBinderPorts.decode g pair.2 = some (.fork (call k).arg.ports) ∨
     DynamicBinderPorts.decode g pair.2 = some (.moving (call k).fn.ports))

private theorem at_fn (k : Nat) : binderEvent (state k) (call k).fn.ports.owner = some ([],state (k+1)) := by
  have addr := SourceMarkWords.address_of_read
    (SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run (OmegaDynamicSource.source_history k))
      (SourceMarkWords.initial_free _))
    (show RepeatedSource.markAt (state k) [.fn] = some (call k).fn.ports.owner from rfl)
  simp [binderEvent,addr,guard,show FiniteSourceHistory.step (state k) [] = some (state (k+1)) from rfl]

private theorem at_arg (k : Nat) : binderEvent (state k) (call k).arg.ports.owner = none := by
  have addr := SourceMarkWords.address_of_read
    (SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run (OmegaDynamicSource.source_history k))
      (SourceMarkWords.initial_free _))
    (show RepeatedSource.markAt (state k) [.arg] = some (call k).arg.ports.owner from rfl)
  simp [binderEvent,addr,guard]

private theorem events (at_ : Located g pair k) : LampingJoinedPorts.events g (state k) pair =
    some (([],state (k+1)),([],state (k+1))) := by
  obtain ⟨named,h | h⟩ := at_ <;>
    simp [LampingJoinedPorts.events,event,named,at_fn,h]

theorem crossing_located (A : Placement) (k : Nat) :
    Located (compileRoot A omega) (spread (parents k) 2,(parents k).inner) k :=
  ⟨OmegaLampingProducerPorts.crossing_mover ..,.inl (OmegaDynamicSource.correspondence A k).2.2⟩

theorem frozen_located (A : Placement) (k : Nat) (col arg : Bool) :
    let b := OmegaFrozenHistory.producers k col arg
    Located (compileRoot A omega) (b.pos,b.neg) k := by
  refine ⟨OmegaLampingProducerPorts.frozen_mover ..,.inr ?_⟩
  have gen := OmegaDynamicSource.correspondence A k
  have body : DynamicBinderPorts.decode (compileRoot A omega) (spread (parents k) 3) =
      some (.moving (call k).fn.ports) := by
    simp only [spread,DynamicBinderPorts.decode,gen.1,gen.2.1]; rfl
  change DynamicBinderPorts.decode _ (DynamicBinderAncestry.lappOut (if arg then 2 else 3)
    (OmegaFrozenHistory.application k) (spread (parents k) 3)) = _
  simp only [DynamicBinderAncestry.lappOut,DynamicBinderPorts.decode,body]
  cases arg <;> rfl

def report (r : RefState) (p n k : Nat) : FanJointWitness.Cells :=
  markings (state (k+1)) (LampingProducerPorts.table r p n (state k))

/-- One selecting route is available at any generation with these producers.
    It uses the original marked source throughout, including on divergent inputs. -/
theorem available (named : key r p n = some pair) (at_ : Located r.initialNet pair k) :
    combined omega r p n (steps (k+1)) (report r p n k) := by
  have ran : run (initial omega) ((paths k).map address) = some (state k) := by
    rw [from_paths]; exact OmegaDynamicSource.source_history k
  have h := LampingCoincidentEvents.report named (legal k) (s := state k) ran (events at_) (family k) omega_tail
  simpa only [from_paths,← List.replicate_succ',steps,report] using h

private theorem restored_mark (env : Addr → Mark) (restored : SourceMarkSubstitution.lift env (LampingLinearPrefix.short s) = s)
    (hit : RepeatedSource.markAt s a = some m) : env m.origin = m := by
  have h := congrArg (fun z => RepeatedSource.markAt z a) restored
  simpa [SourceMarkSubstitution.lift,LampingLinearPrefix.short,SourceMarkSubstitution.at_path,hit,SourceMarkSubstitution.expand] using h

/-- After one root beta the two lambda nodes share an origin but have distinct
    dynamic marks. No environment indexed by original position can restore both. -/
theorem cannot_rebase (k : Nat) (env : Addr → Mark) :
    SourceMarkSubstitution.lift env (LampingLinearPrefix.short (state (k+1))) ≠ state (k+1) := by
  intro restored
  have left := restored_mark env restored (show RepeatedSource.markAt (state (k+1)) [.fn] =
    some (call (k+1)).fn.ports.owner from rfl)
  have right := restored_mark env restored (show RepeatedSource.markAt (state (k+1)) [.arg] =
    some (call (k+1)).arg.ports.owner from rfl)
  exact OmegaDynamicSource.different_binders (k+1) (left.symm.trans right)

private theorem empty_pre (built : LampingRebasedHistory.resume omega pre post g pair = some st) : pre = [] := by
  obtain ⟨raw,_,head,restore,_⟩ := LampingRebasedHistory.resume_spec built
  obtain ⟨_,eq⟩ := OmegaDynamicSource.legal_suffix (k := 0) head
  cases pre with
  | nil => rfl
  | cons p ps =>
    have eq' : raw = state (ps.length+1) := by simpa [state] using eq
    exact False.elim (cannot_rebase ps.length _ (eq' ▸ restore))

private def canonical (k : Nat) : Stage := ⟨state k,state (k+1),state (k+1),[],[]⟩

private theorem path_recover {ps : List Lambda.Path} (h : ps.map address = steps k) : ps = paths k := by
  have back (p : Lambda.Path) : (address p).map direction = p := by
    induction p with
    | nil => rfl
    | cons b bs ih => cases b <;> exact congrArg (_ :: ·) ih
  simpa [List.map_map,Function.comp_def,back,paths,steps] using congrArg (List.map (List.map direction)) h

private theorem stage_unique (at_ : Located g pair k)
    (built : LampingRebasedHistory.resume omega pre post g pair = some st) :
    pre = [] ∧ post = paths k ∧ st = canonical k := by
  obtain rfl := empty_pre built
  rw [LampingRebasedHistory.empty_split] at built
  obtain ⟨s,ran,stage⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨⟨a,u⟩,b,z⟩,ev,_⟩ := Option.bind_eq_some_iff.mp stage
  obtain ⟨script,_,_⟩ := (OmegaLampingProducerPorts.event_iff at_.1 ran).mp (LampingCoincidentEvents.first_event ev)
  obtain rfl := path_recover script
  have exactRun : run (initial omega) ((paths k).map address) = some (state k) := by
    rw [from_paths]; exact OmegaDynamicSource.source_history k
  cases Option.some.inj (ran.symm.trans exactRun)
  have t : (state k).erase = omega := rfl
  have u : (state (k+1)).erase = omega := rfl
  have intended : stageAt omega g pair (paths k) (state k) = some (canonical k) := by
    simp [stageAt,events at_,family k,t,u,omega_tail,canonical]
  exact ⟨rfl,rfl,Option.some.inj (stage.symm.trans intended)⟩

private theorem no_fork (at_ : Located g pair k)
    (built : LampingForkEndpoint.FromHistory omega pre post g pair st) : False := by
  obtain ⟨_,resume,fork⟩ := LampingForkEndpoint.audited_prefix built
  obtain ⟨rfl,rfl,rfl⟩ := stage_unique at_ resume
  obtain ⟨_,_,f,_,_,_,_,_,d,right,_⟩ := LampingForkEndpoint.fork_inputs fork
  rcases at_.2 with h | h
  · cases Option.some.inj (h.symm.trans d)
    change binderEvent (state k) (call k).arg.ports.owner = some _ at right
    rw [at_arg] at right; contradiction
  · cases Option.some.inj (h.symm.trans d)

/-- The full-mark report of the two-event reader has a unique source route
    at every generation. This quantifies all legal source developments and
    both choices of side without a bounded search. -/
theorem producer_reports (named : key r p n = some pair) (at_ : Located r.initialNet pair k)
    (read : LampingSourceTableReader.reader omega r p n ps rows) :
    ps = steps (k+1) ∧ rows = report r p n k := by
  obtain ⟨other,pre,post,st,a,b,xs,u,side,z,id_,_,w,_,route,ran,_,rfl⟩ := read
  cases Option.some.inj (id_.symm.trans named)
  cases w with
  | producers built ev =>
    obtain ⟨rfl,rfl,rfl⟩ := stage_unique at_ built
    cases Option.some.inj ((events at_).symm.trans ev)
    have path : ps = steps (k+1) := by
      rw [← route]
      cases side <;> simp [script,canonical,address,steps,List.replicate_succ']
    have image : z = state (k+1) := Option.some.inj ((path ▸ ran).symm.trans (OmegaDynamicSource.source_history _))
    exact ⟨path,image ▸ congrArg (markings (state (k+1))) (LampingCoincidentEvents.table_eq named (events at_))⟩
  | fork built _ _ _ => exact (no_fork at_ built).elim

private theorem bound_leaf (bound : Source.binderAt omega v = some b) : ∃ i j, v = leaf i j := by
  have mem := SourceMarkWords.address_mem (Option.isSome_iff_exists.mp
    (LexicalWireMarks.total (state 0) bound).1).choose_spec
  have positions : (FiniteSourceHistory.addresses (state 0)).all (fun p =>
      (Source.binderAt omega p).isNone || decide (∃ i j : Bool, p = leaf i j)) = true := by decide
  simpa [bound] using List.all_eq_true.mp positions v mem

/-- After the first root beta, every variable has a second residual of the
    same input occurrence. No four sockets, under any placement, can locate
    a common cut by looking for unique surviving occurrences at that stage. -/
theorem no_later_window (k : Nat) (pins : LampingCommonCut.Ports) :
    LampingResidualSockets.window (state (k+1)) pins = none := by
  cases win : LampingResidualSockets.window (state (k+1)) pins with
  | none => rfl
  | some w =>
    obtain ⟨old,v,b,found,bound⟩ := LampingUniqueSocketUse.necessary win
    obtain ⟨i,j,rfl⟩ := bound_leaf (show Source.binderAt omega v = some b from bound)
    obtain ⟨atV,unique⟩ := LampingResidualSockets.locate_spec found
    have twin : LampingResidualOrigins.originAt (state (k+1)) (leaf (!i) j) =
        LampingResidualOrigins.originAt (state (k+1)) (leaf i j) := by cases i <;> cases j <;> rfl
    have impossible := unique _ (twin.trans atV)
    cases i <;> simp [leaf,arm] at impossible

theorem residual_at_start (read : LampingResidualCutReader.reader omega r p n ps rows) :
    ∃ pins w, LampingResidualSockets.window (initial omega) pins = some w ∧
      (∃ pair, key r p n = some pair ∧ LampingCommonCut.ports r.initialNet pair = some pins) ∧
      ps = [[]] ∧ rows = markings (state 1) (w.rows omega) := by
  obtain ⟨pair,pins,prior,s,w,z,named,atPins,_,ran,win,_,rfl,fire,rfl⟩ := read
  cases prior with
  | nil =>
    cases ran
    obtain ⟨cut,rfl⟩ := OmegaDynamicSource.only_beta (call 0) fire
    exact ⟨pins,w,win,⟨pair,named,atPins⟩,by simp [cut],rfl⟩
  | cons p ps =>
    obtain ⟨_,eq⟩ := OmegaDynamicSource.legal_suffix (k := 0) ran
    have same : s = state (ps.length+1) := by simpa [state] using eq
    simp [same,no_later_window] at win

private abbrev rootRows (g : Net Tag) (pair : Key) := LampingJoinedPorts.table g (state 0) pair [] []

private def initialCheck (g : Net Tag) (pair : Key) (pins : LampingCommonCut.Ports) :=
  (pins.commonCut omega).all (fun _ => decide (∀ i j, pins.rows omega (state 1) i j = rootRows g pair i j)) &&
  (LampingResidualSockets.window (initial omega) pins).all (fun w => decide (∀ i j, w.rows omega i j = rootRows g pair i j))

private def PossibleCuts (g : Net Tag) (pair : Key) (k : Nat) : Prop :=
  ∀ pins, LampingCommonCut.ports g pair = some pins → k = 0 ∧ initialCheck g pair pins = true

private theorem exact_with_cuts (named : key r p n = some pair) (at_ : Located r.initialNet pair k)
    (cuts : PossibleCuts r.initialNet pair k) :
    combined omega r p n ps rows ↔ ps = steps (k+1) ∧ rows = report r p n k := by
  constructor
  · rintro ((read | common) | residual)
    · exact producer_reports named at_ read
    · obtain ⟨k',pins,c,u,name,found,same,step,rfl,rfl⟩ := common
      cases Option.some.inj (name.symm.trans named)
      obtain ⟨rfl,pass⟩ := cuts _ found
      obtain ⟨rfl,rfl⟩ := OmegaDynamicSource.only_beta (call 0) step
      have contents : ∀ i j, pins.rows omega (state 1) i j = rootRows r.initialNet pair i j := by
        exact of_decide_eq_true (by simpa only [same,Option.all_some] using (Bool.and_eq_true_iff.mp pass).1)
      exact ⟨rfl,congrArg (markings (state 1)) ((funext fun i => funext (contents i)).trans
        (LampingCoincidentEvents.table_eq named (events at_)))⟩
    · obtain ⟨pins,w,win,⟨_,name,found⟩,rfl,rfl⟩ := residual_at_start residual
      cases Option.some.inj (name.symm.trans named)
      obtain ⟨rfl,pass⟩ := cuts _ found
      have contents : ∀ i j, w.rows omega i j = rootRows r.initialNet pair i j := by
        exact of_decide_eq_true (by simpa only [win,Option.all_some] using (Bool.and_eq_true_iff.mp pass).2)
      exact ⟨rfl,congrArg (markings (state 1)) ((funext fun i => funext (contents i)).trans
        (LampingCoincidentEvents.table_eq named (events at_)))⟩
  · rintro ⟨rfl,rfl⟩; exact available named at_

private theorem socket_pair {g : Net Tag} {pair : Key} (ports : LampingCommonCut.ports g pair = some pins) :
    (SocketCausality.socket g pair.1 false).isSome ∧ (SocketCausality.socket g pair.2 false).isSome := by
  obtain ⟨l,left,rest⟩ := Option.bind_eq_some_iff.mp ports
  obtain ⟨h,right,_⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨Option.isSome_iff_exists.mpr ⟨_,(Option.bind_eq_some_iff.mp left).choose_spec.1⟩,
    Option.isSome_iff_exists.mpr ⟨_,(Option.bind_eq_some_iff.mp right).choose_spec.1⟩⟩

private theorem crossing_cuts (g : Net Tag) (k : Nat) :
    PossibleCuts g (spread (parents k) 2,(parents k).inner) k := by
  intro pins found
  obtain ⟨l,r⟩ := socket_pair found
  cases k with
  | zero => exact False.elim (Bool.noConfusion (show false = true from r))
  | succ _ => exact False.elim (Bool.noConfusion (show false = true from l))

private abbrev frozenKey (k : Nat) (col arg : Bool) : Key :=
  ((OmegaFrozenHistory.producers k col arg).pos,(OmegaFrozenHistory.producers k col arg).neg)

private def rootCheck (g : Net Tag) (col arg : Bool) :=
  (LampingCommonCut.ports g (frozenKey 0 col arg)).all (initialCheck g (frozenKey 0 col arg))

set_option maxHeartbeats 0 in
private theorem all_root : (AffinePlacements.markings omega).all (fun m => decide (∀ c a : Bool,
    rootCheck (compileRoot (AffinePlacements.place m) omega) c a = true)) = true := by decide +kernel

private theorem frozen_cuts (A : Placement) (k : Nat) (col arg : Bool) :
    PossibleCuts (compileRoot A omega) (frozenKey k col arg) k := by
  intro pins found
  cases k with
  | zero =>
    obtain ⟨m,mem,eq⟩ := AffinePlacements.covers omega A
    have verified := of_decide_eq_true (List.all_eq_true.mp all_root m mem) col arg
    simpa [rootCheck,eq,found] using verified
  | succ k =>
    have l := (socket_pair found).1
    cases col <;> exact False.elim (Bool.noConfusion (show false = true from l))

theorem crossing_reports (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaDynamicCoverage.locate r p n = some k) :
    combined omega r p n ps rows ↔ ps = steps (k+1) ∧ rows = report r p n k := by
  obtain ⟨_,_,px,ny⟩ := OmegaDynamicCoverage.locate_iff.mp hit
  exact exact_with_cuts (ProducerBindingTransport.key_iff.mpr ⟨px,ny⟩)
    (RefState.initialNet_of_steps pre ▸ crossing_located A k) (crossing_cuts r.initialNet k)

theorem frozen_reports (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaFrozenHistory.coordinates r p n = some (k,col,arg)) :
    combined omega r p n ps rows ↔ ps = steps (k+1) ∧ rows = report r p n k := by
  obtain ⟨px,ny⟩ := OmegaFrozenHistory.coordinates_iff.mp hit
  exact exact_with_cuts (ProducerBindingTransport.key_iff.mpr ⟨px,ny⟩)
    (RefState.initialNet_of_steps pre ▸ frozen_located A k col arg)
    (RefState.initialNet_of_steps pre ▸ frozen_cuts A k col arg)

private theorem omega_wires : LampingCoincidentEvents.lexicalWires omega =
    [(leaf false false,arm false),(leaf false true,arm false),(leaf true false,arm true),(leaf true true,arm true)] := rfl

/-- A wire records the copied argument's use and lambda, both decorated by
    the particular use of the function parameter that created this copy. -/
def wire (k : Nat) (i j : Bool) : Mark × Mark :=
  let c := call k
  (Lineage.inserted (c.fn.ports.uses.get i) (c.arg.ports.uses.get j),
    Lineage.inserted (c.fn.ports.uses.get i) c.arg.ports.owner)

def crossingRows (k : Nat) : FanJointWitness.Cells := fun i j => some [wire k i j]
def frozenRows (k : Nat) (col arg : Bool) : FanJointWitness.Cells := fun i j =>
  some (if i = j ∧ col = arg then [wire k i col] else [])

private theorem mark_wire (k : Nat) (i j : Bool) :
    LampingSourceTableReader.markedPair (state (k+1)) (leaf i j,arm i) = some (wire k i j) := by
  obtain ⟨v,b⟩ := OmegaDynamicSource.bound_marks k i j
  simp only [LampingSourceTableReader.markedPair,v,b,Option.bind_some,leaf,Option.bind_eq_bind]; rfl

theorem crossing_table (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaDynamicCoverage.locate r p n = some k) : report r p n k = crossingRows k := by
  obtain ⟨_,_,px,ny⟩ := OmegaDynamicCoverage.locate_iff.mp hit
  have named : key r p n = some (spread (parents k) 2,(parents k).inner) := ProducerBindingTransport.key_iff.mpr ⟨px,ny⟩
  have at_ := RefState.initialNet_of_steps pre ▸ crossing_located A k
  funext i j
  obtain ⟨left,right⟩ := OmegaLampingProducerPorts.crossing_ports A k i j
  have cell := LampingCoincidentEvents.direct_cell named (events at_)
    (RefState.initialNet_of_steps pre ▸ left) (RefState.initialNet_of_steps pre ▸ right)
  have same : (state (k+1)).erase = omega := rfl
  rw [same,LampingCoincidentEvents.filter_lexical,omega_wires] at cell
  have single : LampingProducerPorts.table r p n (state k) i j = some [(leaf i j,arm i)] := by
    rw [cell]
    simp only [List.filter_cons,List.filter_nil,LampingProducerPorts.Port.admits,OmegaLampingProducerPorts.parents_at_leaf]
    cases i <;> cases j <;> rfl
  simp [report,markings,single,mark_wire,crossingRows]

theorem frozen_table (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaFrozenHistory.coordinates r p n = some (k,col,arg)) : report r p n k = frozenRows k col arg := by
  obtain ⟨px,ny⟩ := OmegaFrozenHistory.coordinates_iff.mp hit
  have named : key r p n = some (frozenKey k col arg) := ProducerBindingTransport.key_iff.mpr ⟨px,ny⟩
  have at_ := RefState.initialNet_of_steps pre ▸ frozen_located A k col arg
  funext i j
  obtain ⟨left,right⟩ := OmegaLampingProducerPorts.frozen_ports A k col arg i j
  have cell := LampingCoincidentEvents.direct_cell named (events at_)
    (RefState.initialNet_of_steps pre ▸ left) (RefState.initialNet_of_steps pre ▸ right)
  have same : (state (k+1)).erase = omega := rfl
  rw [same,LampingCoincidentEvents.filter_lexical,omega_wires] at cell
  have row : LampingProducerPorts.table r p n (state k) i j =
      some (if i = j ∧ col = arg then [(leaf i col,arm i)] else []) := by
    rw [cell]; cases i <;> cases j <;> cases col <;> cases arg <;> rfl
  simp only [report,markings,row,frozenRows]
  split <;> simp [mark_wire]

/-- On any exposed member of these two classes the four marked lists are
    fixed by the copy generation and the output slots alone across placements,
    native schedulers, source histories, and either side of a source square. -/
theorem crossing_exact (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaDynamicCoverage.locate r p n = some k) :
    combined omega r p n ps rows ↔ ps = steps (k+1) ∧ rows = crossingRows k := by
  rw [crossing_reports pre hit,crossing_table pre hit]

theorem frozen_exact (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaFrozenHistory.coordinates r p n = some (k,col,arg)) :
    combined omega r p n ps rows ↔ ps = steps (k+1) ∧ rows = frozenRows k col arg := by
  rw [frozen_reports pre hit,frozen_table pre hit]

theorem crossing_choice (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaDynamicCoverage.locate r p n = some k) :
    SourceTableSemantics.Justifies combined omega r p n b ↔ b = false := by
  have pick : BindingChoice.select (crossingRows k) = some false := rfl
  constructor
  · rintro ⟨_,_,read,sel⟩
    obtain ⟨_,rfl⟩ := (crossing_exact pre hit).mp read
    exact Option.some.inj (sel.symm.trans pick)
  · rintro rfl; exact ⟨_,_,(crossing_exact pre hit).mpr ⟨rfl,rfl⟩,pick⟩

theorem frozen_choice (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaFrozenHistory.coordinates r p n = some (k,col,arg)) :
    SourceTableSemantics.Justifies combined omega r p n b ↔ b = true ∧ col = arg := by
  have pick : BindingChoice.select (frozenRows k col arg) = some b ↔ b = true ∧ col = arg := by
    have bit : BindingChoice.select (frozenRows k col arg) = (if col = arg then some true else none) := by
      cases col <;> cases arg <;> rfl
    rw [bit]; cases col <;> cases arg <;> cases b <;> decide
  constructor
  · rintro ⟨_,_,read,sel⟩
    obtain ⟨_,rfl⟩ := (frozen_exact pre hit).mp read
    exact pick.mp sel
  · exact fun yes => ⟨_,_,(frozen_exact pre hit).mpr ⟨rfl,rfl⟩,pick.mpr yes⟩

/-- The two lambda copies have the same source origin. Every Flatency graph
    realizing this finite history accepts the owner from the variable's own
    branch and excludes its sibling, at every positive generation. -/
theorem replay_owner (k : Nat) :
    (∃ g, LampingProducerPorts.Replay (history (k+1)) g) ∧
    ∀ g, LampingProducerPorts.Replay (history (k+1)) g → ∀ i j candidate,
      LampingMarkedPortSpec.Binds (state (k+1)) (LampingProjection.AccessBinds g.net (.inl ()))
        (wire k i j).1 (wire k candidate j).2 ↔ candidate = i := by
  obtain ⟨s,ran,_,existsGraph,law⟩ := LampingMarkedPortSpec.complete_history closed (history (k+1))
    (OmegaLampingProducerPorts.complete _)
  rw [history_paths,from_paths] at ran
  cases Option.some.inj (ran.symm.trans (OmegaDynamicSource.source_history (k+1)))
  refine ⟨existsGraph,fun g replay i j candidate => ?_⟩
  rw [← (law g replay).1]
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run (OmegaDynamicSource.source_history (k+1)))
    (SourceMarkWords.initial_free _)
  have v := SourceMarkWords.address_of_read free (OmegaDynamicSource.bound_marks k i j).1
  have b := SourceMarkWords.address_of_read free (OmegaDynamicSource.bound_marks k candidate j).2
  have lexical : Source.binderAt omega (arm i ++ .body :: arm j) = some (arm candidate) ↔ candidate = i := by
    cases i <;> cases j <;> cases candidate <;> decide
  simp only [LampingMarkedPortSpec.Binds,wire,v,b,Option.some.injEq]
  constructor
  · rintro ⟨_,_,rfl,rfl,h⟩; exact lexical.mp h
  · exact fun same => ⟨_,_,rfl,rfl,lexical.mpr same⟩

end S8S10.PortOrigin.OmegaGenerationReport
