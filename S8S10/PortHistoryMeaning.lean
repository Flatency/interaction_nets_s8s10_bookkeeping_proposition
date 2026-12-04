import S8S10.GeneralPortReference

namespace S8S10.PortOrigin.PortHistoryMeaning

open PortHistory
open PositiveReportSupport (confirmed)
open SourceReportSchedules (reader Selects)
open PortHistoryDecoder (Reads window current)
open ProducerBindingTransport (Key key)
open FiniteSourceHistory (initial run)
open Development (Marked)

def Available (w : Window) (t : Term) (s : Marked) (i j : Bool) : Prop :=
  SparseGroupedSource.exposed t s (w.tickets.positive.get i) = true ∧
  match w with
  | .body k => SparseGroupedSource.exposed t s (k.negative.get j) = true
  | .operand k => GateOperandSource.appExposed t s (k.negative.get j) = true

def Exposed (h : History t q ps s) (i j : Bool) : Prop :=
  match h with
  | @History.start _ w _ s _ => Available w t s i j
  | @History.cross _ _ _ _ _ u past side w _ => Exposed past i side ∧ Available w t u i j

def Incidence {q : Plan} (h : History t q ps s) (i j : Bool) : Prop :=
  ∃ z, z ∈ (q.last.source t s).wires i j ∧ ∀ c ∈ h.earlier i, c.accepts z

private theorem available (w : Window) :
    ((w.source t s).visible i j).isSome = true ↔ Available w t s i j := by
  cases w <;> simp [Window.source,Available,Window.tickets,SparseGroupedSource.observe,GateOperandSource.observe,
    Bool.and_eq_true]

private theorem both (a b : Table) :
    ((a.extend b s side).visible i j).isSome = true ↔ (a.visible i side).isSome = true ∧ (b.visible i j).isSome = true := by
  cases p : a.visible i side <;> cases n : b.visible i j <;>
    simp [Table.extend,GateChildOrigin.compose,EagerBodySources.combine,EagerBodySources.intersect,p,n]

theorem exposed_iff (h : History t q ps s) :
    ((h.read (sourceRead t)).visible i j).isSome = true ↔ Exposed h i j := by
  induction h generalizing i j with
  | start => exact available _
  | cross h b w leg ih => exact both .. |>.trans (and_congr (ih ..) (available w))

theorem incidence_iff (h : History t q ps s) : Incidence h i j ↔ ∃ z, z ∈ (h.read (sourceRead t)).wires i j :=
  exists_congr fun z => (h.wire_iff i j z).symm

private theorem binding (h : History t q ps s) (has : Exposed h i j) :
    BindingChoice.binding (h.read (sourceRead t)).visible i j ↔ Incidence h i j := by
  obtain ⟨ws,eq⟩ := Option.isSome_iff_exists.mp ((exposed_iff h).mpr has)
  rw [incidence_iff,← PortHistorySelection.visible h eq]
  rw [BindingChoice.binding,eq]
  simpa only [Option.any_some,Bool.not_eq_true'] using (List.isEmpty_eq_false_iff_exists_mem (xs := ws))

private theorem unique (x : PreservesBinding B a) (y : PreservesBinding B b) : a = b := by
  have same := (x false true).trans (y false true).symm
  cases a <;> cases b <;> first | rfl | simp [Patch.supports_ann,Patch.supports_comm] at same

/-- Complete joint exposure, with each route of the candidate native patch
    compared to a binding that survives all historical port constraints. -/
def Fits (h : History t q ps s) (d : Bool) := (∀ i j, Exposed h i j) ∧ PreservesBinding (Incidence h) d

theorem fits_iff (h : History t q ps s) :
    Fits h d ↔ BindingChoice.select (h.read (sourceRead t)).visible = some d := by
  rw [BindingChoice.select_eq_some_iff]
  constructor
  · rintro ⟨ready,routes⟩
    have ok : PreservesBinding (BindingChoice.binding (h.read (sourceRead t)).visible) d :=
      fun i j => (routes i j).trans (binding h (ready i j)).symm
    exact ⟨fun i j => (exposed_iff h).mpr (ready i j),fun c => ⟨fun other => unique other ok,fun eq => eq ▸ ok⟩⟩
  · rintro ⟨available_,only⟩
    have ready (i j : Bool) := (exposed_iff h).mp (available_ i j)
    exact ⟨ready,fun i j => ((only d).mpr rfl i j).trans (binding h (ready i j))⟩

/-- Defined without running a candidate BK or consulting an ANN/COMM
    answer. The decoder reads earlier events from actual producer trees.
    No simultaneous exposure is required of a counterexample to ANN. -/
def Admits (t : Term) (g : Net Tag) (k : Key) (d : Bool) : Prop :=
  ∃ anchor q, Reads window current g k anchor q ∧ (∃ ps s, ∃ h : History t q ps s, Fits h d) ∧
    (d = true → ∀ ps s (h : History t q ps s) i j, Incidence h i j → i = j)

theorem admits_iff : Admits t g k d ↔ Selects (confirmed GeneralPortReference.extra) t g k d := by
  have local_ {q} (dec : PortHistoryDecoder.decode g k = some q) :
      ((∃ ps s, ∃ h : History t q ps s, Fits h d) ∧
       (d = true → ∀ ps s (h : History t q ps s) i j, Incidence h i j → i = j)) ↔
      Selects (confirmed GeneralPortReference.extra) t g k d := by
    have has : (∃ ps s, ∃ h : History t q ps s, Fits h d) ↔ PortHistorySelection.Witness t q d :=
      exists_congr fun _ => exists_congr fun _ => exists_congr fun h => fits_iff h
    have no : (∀ ps s (h : History t q ps s) i j, Incidence h i j → i = j) ↔ ¬ PortHistorySelection.Crossing t q := by
      constructor
      · rintro ok ⟨ps,s,h,i,j,ne,z,member⟩
        exact ne (ok ps s h i j ((incidence_iff h).mpr ⟨z,member⟩))
      · intro excl ps s h i j wire
        apply Classical.byContradiction; intro diff
        exact excl ⟨ps,s,h,i,j,diff,(incidence_iff h).mp wire⟩
    cases d with
    | false => simpa only [Bool.false_eq_true,false_implies,and_true] using has.trans (PortHistorySelection.comm_iff dec).symm
    | true => simpa only [true_implies] using (and_congr has no).trans (PortHistorySelection.ann_iff dec).symm
  constructor
  · rintro ⟨anchor,q,parse,obs⟩
    exact (local_ (PortHistoryDecoder.decodeWith_iff.mpr ⟨anchor,parse⟩)).mp obs
  · intro chosen
    have copied := chosen
    obtain ⟨_,_,⟨⟨q,_,dec,_⟩,_⟩,_⟩ := copied
    obtain ⟨anchor,parse⟩ := PortHistoryDecoder.decodeWith_iff.mp dec
    exact ⟨anchor,q,parse,(local_ dec).mpr chosen⟩

theorem at_native_pair (named : key r p n = some k) :
    SourceTableSemantics.Justifies (reader (confirmed GeneralPortReference.extra)) t r p n d ↔ Admits t r.initialNet k d :=
  (SharedInputGraphSpec.named _ named).trans admits_iff.symm

end S8S10.PortOrigin.PortHistoryMeaning
