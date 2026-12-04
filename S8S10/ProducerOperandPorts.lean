import S8S10.ProducerShellFrontier
import S8S10.OmegaGenerationReport
import S8S10.ProducerShellRows

namespace S8S10.PortOrigin.ProducerOperandPorts

open Source (Addr)
open Development (Marked Mark)
open CompletePortLamping (Arm PortMap ports lexical)
open LampingProducerPorts (Port movingBinder binderEvent)
open FiniteSourceHistory (initial run)
open Schedule (Steps)
open OmegaLampingProducerPorts (state leaf)
open ReferenceExamples (omega)

/-- Structural dispatch uses only this producer's last action. Its native
    slot and actual auxiliary route are subsequently checked by the port read. -/
def recognizes (positive : Bool) : SocketCausality.Tree → Bool
  | .input _ => false
  | .output a _ _ _ => a == (if positive then actionOf .dupPos .dupNeg false else actionOf .lapp .dupNeg false)

def caller (g : Net Tag) (positive : Bool) (tree : SocketCausality.Tree) : Option Mark :=
  if positive then movingBinder g tree else do
    let .moving q ← DynamicBinderPorts.decode g tree | none
    return q.owner

/-- Replay the predecessor from the supplied script. The caller of this
    one producer must occur in function position at the last contraction. -/
def checkpoint (t : Term) (g : Net Tag) (positive : Bool) (tree : SocketCausality.Tree)
    (xs : List Addr) : Option Marked := do
  let cut ← xs.getLast?
  let pre ← run (initial t) xs.dropLast
  let owner ← caller g positive tree
  let (p,_) ← binderEvent pre owner
  guard (p == cut)
  return pre

def fromNative (t : Term) (g : Net Tag) (positive : Bool) (tree : SocketCausality.Tree)
    (xs : List Addr) (s : Marked) (i : Bool) : Arm := do
  guard (recognizes positive tree)
  let pre ← checkpoint t g positive tree xs
  let port ← if positive then LampingProducerPorts.positive g s tree i
    else LampingProducerPorts.negative g pre s tree i
  return fun v a => port.admits pre s v a

def oldTree (t : Term) (g : Net Tag) :=
  CompleteMeetingKeys.legacy (SourcePlacementRecovery.fromGraph g) t g

def recognized (t : Term) (g : Net Tag) (positive : Bool) (tree : TotalProducerHistory.Tree CompiledSiteNames.Name) : Bool :=
  (oldTree t g tree).any (recognizes positive)

def map : PortMap := fun t g positive tree xs s i =>
  (oldTree t g tree).bind fun native => fromNative t g positive native xs s i

theorem at_vertex {id : Nat} (name : CompleteMeetingKeys.vertex t r id tag = some tree) :
    map t r.initialNet positive tree xs s i =
      (SocketCausality.atNode r id tag).bind (fun native => fromNative t r.initialNet positive native xs s i) := by
  rw [map,SocketCausality.atNode,CompleteMeetingKeys.legacy_eq name]
  rfl

private abbrev producers := OmegaFrozenHistory.producers
private abbrev steps := OmegaGenerationReport.steps
private abbrev functionOwner (k : Nat) := (OmegaDynamicSource.call k).fn.ports.owner

private theorem marked_callers (A : Placement) (k : Nat) (col arg : Bool) :
    caller (compileRoot A omega) true (producers k col arg).pos = some (functionOwner k) ∧
    caller (compileRoot A omega) false (producers k col arg).neg = some (functionOwner k) := by
  obtain ⟨pos,h | h⟩ := OmegaGenerationReport.frozen_located A k col arg
  · have neg : DynamicBinderPorts.decode (compileRoot A omega) (producers k col arg).neg =
        some (.moving (OmegaDynamicSource.call k).fn.ports) := by
      have gen := OmegaDynamicSource.correspondence A k
      have body : DynamicBinderPorts.decode (compileRoot A omega) (OmegaDynamicSource.spread (OmegaDynamicSource.parents k) 3) =
          some (.moving (OmegaDynamicSource.call k).fn.ports) := by
        simp only [OmegaDynamicSource.spread,DynamicBinderPorts.decode,gen.1,gen.2.1]; rfl
      change DynamicBinderPorts.decode _ (DynamicBinderAncestry.lappOut (if arg then 2 else 3)
        (OmegaFrozenHistory.application k) (OmegaDynamicSource.spread (OmegaDynamicSource.parents k) 3)) = _
      simp only [DynamicBinderAncestry.lappOut,DynamicBinderPorts.decode,body]
      cases arg <;> rfl
    cases Option.some.inj (h.symm.trans neg)
  · exact ⟨pos,by simp [caller,h]⟩

private theorem current (A : Placement) (k : Nat) (col arg : Bool) :
    binderEvent (state k) (functionOwner k) = some ([],state (k+1)) := by
  have named := OmegaLampingProducerPorts.frozen_mover A k col arg
  have ev := (OmegaLampingProducerPorts.event_iff named (OmegaDynamicSource.source_history k)).mpr
    ⟨rfl,rfl,rfl⟩
  simpa [LampingProducerPorts.event,named] using ev

private theorem before (A : Placement) (k : Nat) (col arg : Bool) (pos : Bool) :
    checkpoint omega (compileRoot A omega) pos
      (if pos then (producers k col arg).pos else (producers k col arg).neg) (steps (k+1)) = some (state k) := by
  obtain ⟨left,right⟩ := marked_callers A k col arg
  cases pos <;> simp [checkpoint,List.replicate_succ',
    OmegaDynamicSource.source_history k,left,right,current A k col arg,guard]

/-- The two producers independently select a current variable. The crossed
    fork socket and application operand may differ. -/
theorem arms (A : Placement) (k : Nat) (col arg i j : Bool) :
    fromNative omega (compileRoot A omega) true (producers k col arg).pos (steps (k+1)) (state (k+1)) i =
      some (fun v _ => v == leaf i col) ∧
    fromNative omega (compileRoot A omega) false (producers k col arg).neg (steps (k+1)) (state (k+1)) j =
      some (fun v _ => v == leaf j arg) := by
  obtain ⟨left,right⟩ := OmegaLampingProducerPorts.frozen_ports A k col arg i j
  have pos := before A k col arg true
  have neg := before A k col arg false
  change checkpoint _ _ _ (producers k col arg).pos _ = _ at pos
  change checkpoint _ _ _ (producers k col arg).neg _ = _ at neg
  have posShape : recognizes true (producers k col arg).pos = true := rfl
  have negShape : recognizes false (producers k col arg).neg = true := rfl
  simp [fromNative,posShape,negShape,pos,neg,left,right,Port.admits,guard]

private theorem unique_script (A : Placement) (k : Nat) (col arg : Bool)
    (ready : (fromNative omega (compileRoot A omega) true (producers k col arg).pos xs s i).isSome) :
    xs = steps (k+1) := by
  obtain ⟨arm,hit⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨pre,found,_⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨cut,last_,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last_
  obtain ⟨before,ran,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨owner,mover,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨p,u⟩,event,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,good,_⟩ := Option.bind_eq_some_iff.mp rest
  have path : p = cut := by
    unfold guard at good
    split at good <;> first | contradiction | exact beq_iff_eq.mp (by assumption)
  have named := OmegaLampingProducerPorts.frozen_mover A k col arg
  have sourceEvent : LampingProducerPorts.event (compileRoot A omega) before (producers k col arg).pos = some (p,u) := by
    simpa [LampingProducerPorts.event,show movingBinder _ _ = some owner from mover] using event
  have seq : run (initial omega) ys = some before := by simpa using ran
  obtain ⟨rfl,rfl,_⟩ := (OmegaLampingProducerPorts.event_iff named seq).mp sourceEvent
  simp [← path,steps,OmegaGenerationReport.steps,List.replicate_succ']

def Names (A : Placement) (nm : CompleteMeetingKeys.Key) (k : Nat) (col arg : Bool) : Prop :=
  oldTree omega (compileRoot A omega) nm.1 = some (producers k col arg).pos ∧
  oldTree omega (compileRoot A omega) nm.2 = some (producers k col arg).neg

theorem names_of_coordinates (pre : Steps (RefStep o) l (refInit A omega) r)
    (named : CompleteMeetingKeys.key omega r p n = some nm)
    (coords : OmegaFrozenHistory.coordinates r p n = some (k,col,arg)) : Names A nm k col arg := by
  obtain ⟨left,right⟩ := CompleteMeetingKeys.key_iff.mp named
  obtain ⟨px,ny⟩ := OmegaFrozenHistory.coordinates_iff.mp coords
  have pos := (CompleteMeetingKeys.legacy_eq left).symm.trans px
  have neg := (CompleteMeetingKeys.legacy_eq right).symm.trans ny
  unfold Names
  rw [← RefState.initialNet_of_steps pre]
  exact ⟨pos,neg⟩

private theorem exact_table (names : Names A nm k col arg) :
    CompletePortLamping.table (state (k+1)) (lexical (state (k+1)))
      (ports map omega (compileRoot A omega) nm (steps (k+1)) (state (k+1))) =
        OmegaGenerationReport.frozenRows k col arg := by
  rw [ProducerShellRows.fast_eq]
  funext i j
  obtain ⟨left,right⟩ := arms A k col arg i j
  simp only [ProducerShellRows.fastTable,ports,map,names.1,names.2,Option.bind_some,left,right]
  cases i <;> cases j <;> cases col <;> cases arg <;> rfl

abbrev reports := CompletePortLamping.graphReports map
abbrev reader := CompleteKeyReference.reader reports

private theorem closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Scoped,Term.Closed]

theorem frozen_rows (names : Names A nm k col arg) :
    reports omega (compileRoot A omega) nm (steps (k+1)) (OmegaGenerationReport.frozenRows k col arg) :=
  (CompletePortLamping.reports_iff map closed).mpr
    ⟨state (k+1),OmegaDynamicSource.source_history _,exact_table names⟩

/-- A wrong or delayed script can return unresolved cells. Every selecting
    report has the exact generation and the four ordered marked lists. -/
theorem selected_report (names : Names A nm k col arg)
    (report : reports omega (compileRoot A omega) nm xs rows) (pick : BindingChoice.select rows = some d) :
    xs = steps (k+1) ∧ rows = OmegaGenerationReport.frozenRows k col arg ∧ d = true ∧ col = arg := by
  obtain ⟨s,ran,rfl⟩ := (CompletePortLamping.reports_iff map closed).mp report
  obtain ⟨total,_⟩ := (BindingChoice.select_eq_some_iff ..).mp pick
  have one := total false false
  simp only [CompletePortLamping.table,ports,map,names.1,names.2,Option.bind_some] at one
  cases left : fromNative omega (compileRoot A omega) true (producers k col arg).pos xs s false with
  | none => simp [left] at one
  | some arm =>
    obtain rfl := unique_script A k col arg (xs := xs) (s := s) (i := false) (by simp [left])
    obtain rfl := Option.some.inj (ran.symm.trans (OmegaDynamicSource.source_history (k+1)))
    have rows := exact_table names
    rw [rows] at pick
    have actual : BindingChoice.select (OmegaGenerationReport.frozenRows k col arg) =
        (if col = arg then some true else none) := by cases col <;> cases arg <;> rfl
    rw [actual] at pick
    split at pick <;> cases pick
    exact ⟨rfl,rows,rfl,by assumption⟩

theorem frozen_choice (pre : Steps (RefStep o) l (refInit A omega) r)
    (named : CompleteMeetingKeys.key omega r p n = some nm)
    (coords : OmegaFrozenHistory.coordinates r p n = some (k,col,arg)) :
    SourceTableSemantics.Justifies reader omega r p n d ↔ d = true ∧ col = arg := by
  have names := names_of_coordinates pre named coords
  have base := RefState.initialNet_of_steps pre
  constructor
  · rintro ⟨xs,rows,⟨nm',id,seen⟩,pick⟩
    cases Option.some.inj (id.symm.trans named)
    exact (selected_report names (base ▸ seen) pick).2.2
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,⟨nm,named,base.symm ▸ frozen_rows names⟩,by cases col <;> rfl⟩

theorem recognized_operands (named : Names A nm k col arg) :
    recognized omega (compileRoot A omega) true nm.1 = true ∧
      recognized omega (compileRoot A omega) false nm.2 = true := by
  simp only [recognized,named.1,named.2,Option.any_some]
  exact ⟨rfl,rfl⟩

/-- The two live operands produced by the first COMM have distinct complete
    names. Each independently admits precisely ANN on any source script
    furnishing a decision; their valid source checkpoint is one root beta. -/
theorem first_operands (arg : Bool) :
    let state := OmegaPrefixReplay.conservative (if arg then 8 else 9)
    let p := if arg then 25 else 24
    let n := if arg then 18 else 19
    HistoryOracle.LiveFan state p n ∧
    CompleteMeetingKeys.key omega state p n = some (ProducerShellFrontier.operandKey arg) ∧
    ∀ d, SourceTableSemantics.Justifies reader omega state p n d ↔ d = true := by
  dsimp only
  have id := ProducerShellFrontier.operand_names
  have name : CompleteMeetingKeys.key omega (OmegaPrefixReplay.conservative (if arg then 8 else 9))
      (if arg then 25 else 24) (if arg then 18 else 19) = some (ProducerShellFrontier.operandKey arg) := by
    cases arg
    · exact id.2
    · exact id.1
  have coords : OmegaFrozenHistory.coordinates (OmegaPrefixReplay.conservative (if arg then 8 else 9))
      (if arg then 25 else 24) (if arg then 18 else 19) = some (0,arg,arg) := by cases arg <;> decide +kernel
  refine ⟨?_,name,fun d => (frozen_choice (k := 0) (col := arg) (arg := arg)
    (OmegaPrefixReplay.conservative_trace (if arg then 8 else 9)).steps name coords).trans (by simp)⟩
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  cases arg <;> decide +kernel

end S8S10.PortOrigin.ProducerOperandPorts
