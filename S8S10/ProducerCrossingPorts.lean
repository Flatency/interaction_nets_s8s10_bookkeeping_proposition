import S8S10.ProducerOperandPorts

namespace S8S10.PortOrigin.ProducerCrossingPorts

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (initial run step)
open CompletePortLamping (Arm PortMap ports lexical)
open LampingProducerPorts (Port movingBinder binderEvent)
open OmegaDynamicSource (call parents spread arm)
open OmegaLampingProducerPorts (state leaf)
open OmegaGenerationReport (steps crossingRows wire)
open ReferenceExamples (omega)
open ProducerOperandPorts (oldTree checkpoint)

def acceptsNative (g : Net Tag) (positive : Bool) (tree : SocketCausality.Tree) : Bool :=
  match positive, DynamicBinderPorts.decode g tree with
  | true, some (.front _ _) | false, some (.fork _) => true
  | _, _ => false

def accepts (t : Term) (g : Net Tag) (positive : Bool) (tree : TotalProducerHistory.Tree CompiledSiteNames.Name) : Bool :=
  (oldTree t g tree).any (acceptsNative g positive)

/-- A fork can follow the variable copied by the last beta without knowing
    the moving binder of the opposite producer. -/
def beforeFork (t : Term) (xs : List Addr) : Option Marked := do
  let cut ← xs.getLast?
  let pre ← run (initial t) xs.dropLast
  let _ ← step pre cut
  return pre

def fromNative (t : Term) (g : Net Tag) (positive : Bool) (tree : SocketCausality.Tree)
    (xs : List Addr) (s : Marked) (i : Bool) : Arm := do
  guard (acceptsNative g positive tree)
  let pre ← if positive then checkpoint t g true tree xs else beforeFork t xs
  let port ← if positive then LampingProducerPorts.positive g s tree i
    else LampingProducerPorts.negative g pre s tree i
  return fun v b => port.admits pre s v b

def map : PortMap := fun t g positive tree xs s i =>
  (oldTree t g tree).bind fun native => fromNative t g positive native xs s i

theorem at_vertex {id : Nat} (name : CompleteMeetingKeys.vertex t r id tag = some tree) :
    map t r.initialNet positive tree xs s i =
      (SocketCausality.atNode r id tag).bind (fun native => fromNative t r.initialNet positive native xs s i) := by
  rw [map,SocketCausality.atNode,CompleteMeetingKeys.legacy_eq name]
  rfl

def Names (A : Placement) (nm : CompleteMeetingKeys.Key) (k : Nat) : Prop :=
  oldTree omega (compileRoot A omega) nm.1 = some (spread (parents k) 2) ∧
  oldTree omega (compileRoot A omega) nm.2 = some (parents k).inner

theorem names_of_locate (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (named : CompleteMeetingKeys.key omega r p n = some nm) (hit : OmegaDynamicCoverage.locate r p n = some k) :
    Names A nm k := by
  obtain ⟨left,right⟩ := CompleteMeetingKeys.key_iff.mp named
  obtain ⟨_,_,pos,neg⟩ := OmegaDynamicCoverage.locate_iff.mp hit
  unfold Names
  rw [← RefState.initialNet_of_steps pre]
  exact ⟨(CompleteMeetingKeys.legacy_eq left).symm.trans pos,(CompleteMeetingKeys.legacy_eq right).symm.trans neg⟩

private theorem shapes (A : Placement) (k : Nat) :
    acceptsNative (compileRoot A omega) true (spread (parents k) 2) = true ∧
    acceptsNative (compileRoot A omega) false (parents k).inner = true := by
  have gen := OmegaDynamicSource.correspondence A k
  simp [acceptsNative,OmegaDynamicSource.port_front gen,gen.2.2]

theorem accepts_crossing (named : Names A nm k) :
    accepts omega (compileRoot A omega) true nm.1 = true ∧
    accepts omega (compileRoot A omega) false nm.2 = true := by
  simpa only [accepts,named.1,named.2,Option.any_some] using shapes A k

private theorem checkpoint_iff (A : Placement) (k : Nat) :
    checkpoint omega (compileRoot A omega) true (spread (parents k) 2) xs = some s ↔
      xs = steps (k+1) ∧ s = state k := by
  have named := OmegaLampingProducerPorts.crossing_mover A k
  constructor
  · intro hit
    obtain ⟨cut,last_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last_
    obtain ⟨pre,ran,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨owner,mover,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨p,u⟩,event,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,good,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have path : p = cut := by
      unfold guard at good
      split at good <;> first | contradiction | exact beq_iff_eq.mp (by assumption)
    have seen : LampingProducerPorts.event (compileRoot A omega) s (spread (parents k) 2) = some (p,u) := by
      simpa [LampingProducerPorts.event,show movingBinder _ _ = some owner from mover] using event
    have seq : run (initial omega) ys = some s := by simpa using ran
    obtain ⟨rfl,rfl,_⟩ := (OmegaLampingProducerPorts.event_iff named seq).mp seen
    exact ⟨by simp [← path,steps,List.replicate_succ'],Option.some.inj (seq.symm.trans (OmegaDynamicSource.source_history k))⟩
  · rintro ⟨rfl,rfl⟩
    have ev := (OmegaLampingProducerPorts.event_iff named (OmegaDynamicSource.source_history k)).mpr ⟨rfl,rfl,rfl⟩
    have now : binderEvent (state k) (call k).fn.ports.owner = some ([],state (k+1)) := by
      simpa [LampingProducerPorts.event,named] using ev
    simp [checkpoint,ProducerOperandPorts.caller,steps,List.replicate_succ',OmegaDynamicSource.source_history k,named,now,guard]

theorem arms (A : Placement) (k : Nat) (i j : Bool) :
    fromNative omega (compileRoot A omega) true (spread (parents k) 2) (steps (k+1)) (state (k+1)) i =
      some (fun v b => (Port.binder (arm i)).admits (state k) (state (k+1)) v b) ∧
    fromNative omega (compileRoot A omega) false (parents k).inner (steps (k+1)) (state (k+1)) j =
      some (fun v b => (Port.copies (leaf true j)).admits (state k) (state (k+1)) v b) := by
  obtain ⟨left,right⟩ := OmegaLampingProducerPorts.crossing_ports A k i j
  have pos := (checkpoint_iff A k).mpr ⟨rfl,rfl⟩
  have neg : beforeFork omega (steps (k+1)) = some (state k) := by
    simp [beforeFork,steps,List.replicate_succ',OmegaDynamicSource.source_history k,OmegaDynamicSource.beta]
  simp [fromNative,(shapes A k).1,(shapes A k).2,pos,neg,left,right,guard]

private def cell (k : Nat) (left right : Addr → Addr → Bool) (a b : Bool) :=
  (if left (leaf a b) (arm a) && right (leaf a b) (arm a) then some (wire k a b) else none).toList

private theorem four (k : Nat) (left right : Addr → Addr → Bool) :
    ProducerShellRows.fastEntries (state (k+1)) left right =
      cell k left right false false ++ (cell k left right false true ++
      (cell k left right true false ++ (cell k left right true true ++ []))) := by rfl

theorem exact_table (named : Names A nm k) :
    CompletePortLamping.table (state (k+1)) (lexical (state (k+1)))
      (ports map omega (compileRoot A omega) nm (steps (k+1)) (state (k+1))) = crossingRows k := by
  rw [ProducerShellRows.fast_eq]
  funext i j
  obtain ⟨left,right⟩ := arms A k i j
  simp only [ProducerShellRows.fastTable,ports,map,named.1,named.2,Option.bind_eq_bind,Option.bind_some,left,right,four,cell,
    Port.admits,OmegaLampingProducerPorts.parents_at_leaf]
  cases i <;> cases j <;> rfl

abbrev reports := CompletePortLamping.graphReports map
abbrev reader := CompleteKeyReference.reader reports

private theorem closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Scoped,Term.Closed]

theorem crossing_rows (named : Names A nm k) :
    reports omega (compileRoot A omega) nm (steps (k+1)) (crossingRows k) :=
  (CompletePortLamping.reports_iff map closed).mpr
    ⟨state (k+1),OmegaDynamicSource.source_history _,exact_table named⟩

theorem selected_report_iff (named : Names A nm k) :
    reports omega (compileRoot A omega) nm xs rows ∧ BindingChoice.select rows = some d ↔
      xs = steps (k+1) ∧ rows = crossingRows k ∧ d = false := by
  constructor
  · rintro ⟨report,pick⟩
    obtain ⟨s,ran,rfl⟩ := (CompletePortLamping.reports_iff map closed).mp report
    have one := ((BindingChoice.select_eq_some_iff ..).mp pick).1 false false
    simp only [CompletePortLamping.table,ports,map,named.1,named.2,Option.bind_some] at one
    cases eq : checkpoint omega (compileRoot A omega) true (spread (parents k) 2) xs with
    | none => simp [fromNative,(shapes A k).1,eq,guard] at one
    | some pre =>
      obtain ⟨rfl,rfl⟩ := (checkpoint_iff A k).mp eq
      obtain rfl := Option.some.inj (ran.symm.trans (OmegaDynamicSource.source_history (k+1)))
      rw [exact_table named] at pick
      exact ⟨rfl,exact_table named,(Option.some.inj pick).symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨crossing_rows named,rfl⟩

/-- Any native prefix with this complete key has the same selecting scripts,
    the same four ordered marked lists, and the same patch. -/
theorem reader_exact (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (id : CompleteMeetingKeys.key omega r p n = some nm) (named : Names A nm k) :
    reader omega r p n xs rows ∧ BindingChoice.select rows = some d ↔
      xs = steps (k+1) ∧ rows = crossingRows k ∧ d = false := by
  have base := RefState.initialNet_of_steps pre
  constructor
  · rintro ⟨⟨nm',found,report⟩,pick⟩
    cases Option.some.inj (found.symm.trans id)
    exact (selected_report_iff named).mp ⟨base ▸ report,pick⟩
  · intro h
    obtain ⟨seen,pick⟩ := (selected_report_iff named).mpr h
    exact ⟨⟨nm,id,base.symm ▸ seen⟩,pick⟩

theorem crossing_choice (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (id : CompleteMeetingKeys.key omega r p n = some nm) (named : Names A nm k) :
    SourceTableSemantics.Justifies reader omega r p n d ↔ d = false := by
  constructor
  · rintro ⟨xs,rows,h⟩
    exact ((reader_exact pre id named).mp h).2.2
  · rintro rfl
    exact ⟨_,_,(reader_exact pre id named).mpr ⟨rfl,rfl,rfl⟩⟩

end S8S10.PortOrigin.ProducerCrossingPorts
