import S8S10.OmegaGenerationReport
import S8S10.CompleteKeyHorizons
import S8S10.OmegaPrefixReplay

namespace S8S10.PortOrigin.OmegaAuditedOrigins

open ReferenceExamples (omega)
open OmegaDynamicSource (parents spread)
open OmegaGenerationReport (steps crossingRows frozenRows)
open CompleteMeetingKeys (Key key oldKey)
open SourcePlacementRecovery (fromGraph)
open SourceTableSemantics (Justifies Fires)
open Schedule (Steps Trace)

abbrev g := compileRoot allLAPP omega
abbrev seed := refInit allLAPP omega
abbrev stop := OmegaPrefixReplay.conservative 24
abbrev frames := stop.past.reverse
abbrev contacts := TraceSourceJoin.contacts [] frames
abbrev combined := LampingResidualCutReader.combined

private theorem closed : omega.Closed := by
  simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

/-- The second coordinate is a pair of actual matching application columns.
    Neither constructor takes the action at the current fan. -/
inductive Shape where
  | crossing (generation : Nat)
  | operand (generation : Nat) (column : Bool)
  deriving Repr, DecidableEq

def Shape.producers : Shape → ProducerBindingTransport.Key
  | .crossing k => (spread (parents k) 2,(parents k).inner)
  | .operand k c => ((OmegaFrozenHistory.producers k c c).pos,(OmegaFrozenHistory.producers k c c).neg)

def Shape.script : Shape → List Source.Addr
  | .crossing k | .operand k _ => steps (k+1)

def Shape.rows : Shape → FanJointWitness.Cells
  | .crossing k => crossingRows k
  | .operand k c => frozenRows k c c

/-- Binding support, computed from all four marked cells. -/
def Shape.choice (s : Shape) := BindingChoice.select s.rows

theorem determined (s : Shape) : ∃ d, s.choice = some d ∧ ∀ b, s.choice = some b → b = d := by
  cases s with
  | crossing k => exact ⟨false,rfl,fun b h => (Option.some.inj h).symm⟩
  | operand k c =>
    have yes : (Shape.operand k c).choice = some true := by cases c <;> rfl
    exact ⟨true,yes,fun b h => Option.some.inj (h.symm.trans yes)⟩

/-- Identify a source event from the two complete producer trees. -/
def Names (nm : Key) (s : Shape) := oldKey (fromGraph g) omega g nm = some s.producers

/-- Any native history, however long and with any past choices, gives the
    same source script and complete marked binding table at this name. -/
theorem exact_report (pre : Steps (RefStep o) j seed r) (live : HistoryOracle.LiveFan r p n)
    (id : key omega r p n = some nm) (shape : Names nm s) :
    combined omega r p n xs w ↔ xs = s.script ∧ w = s.rows := by
  have old := CompleteMeetingKeys.old_key_eq id
  rw [SourcePlacementRecovery.placement,RefState.initialNet_of_steps pre] at old
  have both := ProducerBindingTransport.key_iff.mp (old.trans shape)
  cases s with
  | crossing k =>
    exact OmegaGenerationReport.crossing_exact pre
      (OmegaDynamicCoverage.locate_iff.mpr ⟨RefState.source_of_steps closed pre,live,both⟩)
  | operand k c =>
    exact OmegaGenerationReport.frozen_exact pre (OmegaFrozenHistory.coordinates_iff.mpr both)

theorem exact_choice (pre : Steps (RefStep o) j seed r) (live : HistoryOracle.LiveFan r p n)
    (id : key omega r p n = some nm) (shape : Names nm s) :
    Justifies combined omega r p n b ↔ s.choice = some b := by
  constructor
  · rintro ⟨xs,w,rd,pick⟩
    obtain ⟨_,rfl⟩ := (exact_report pre live id shape).mp rd
    exact pick
  · exact fun h => ⟨_,_,(exact_report pre live id shape).mpr ⟨rfl,rfl⟩,h⟩

def nine : List Shape :=
  [.crossing 0,.operand 0 true,.operand 0 false,.crossing 1,.operand 1 true,.operand 1 false,
   .crossing 2,.operand 2 true,.operand 2 false]

/-- Independent of the bit recorded in the frame. Only producer trees
    and actual RHS ports determine the generation and operand. -/
def recognize (c : SourceHistoryJoin.Contact) : Option Shape := do
  let k ← ProducerBindingTransport.key c.state c.positive c.negative
  nine.find? (fun s => k == s.producers)

set_option maxRecDepth 100000
set_option maxHeartbeats 0 in
theorem nine_contacts : contacts.map recognize = nine.map some := by decide +kernel

theorem recognized {c : SourceHistoryJoin.Contact} (at_ : c ∈ contacts) (read : recognize c = some s) :
    ∃ nm, key omega c.state c.positive c.negative = some nm ∧ Names nm s := by
  obtain ⟨k,hk,found⟩ := Option.bind_eq_some_iff.mp read
  have passed := List.find?_some found
  have eq : k = s.producers := beq_iff_eq.mp (show (k == s.producers) = true from passed)
  obtain ⟨j,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil (OmegaPrefixReplay.conservative_trace 24) c at_
  obtain ⟨p,n⟩ := ProducerBindingTransport.key_iff.mp hk
  letI (a : SourceHistoryJoin.Contact) : Decidable (HistoryOracle.LiveFan a.state a.positive a.negative) := by
    unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
    infer_instance
  have live : HistoryOracle.LiveFan c.state c.positive c.negative := by
    have ok : contacts.all (fun a => decide (HistoryOracle.LiveFan a.state a.positive a.negative)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp ok c at_)
  obtain ⟨nm,id⟩ := CompleteMeetingKeys.total closed pre live
  have old := CompleteMeetingKeys.old_key_eq id
  rw [SourcePlacementRecovery.placement,RefState.initialNet_of_steps pre,hk] at old
  exact ⟨_,id,old.symm.trans (congrArg some eq)⟩

/-- Every one of the nine canonical contacts has a real complete name.
    At every occurrence of that name the only possible source observation
    is given by this one finite script and this exact variable/binder table. -/
theorem all_schedules (shape : s ∈ nine) :
    ∃ nm, (∃ c ∈ contacts, key omega c.state c.positive c.negative = some nm ∧ recognize c = some s) ∧
      ∀ {o j r p n}, Steps (RefStep o) j seed r → HistoryOracle.LiveFan r p n →
        key omega r p n = some nm →
        (∀ xs w, combined omega r p n xs w ↔ xs = s.script ∧ w = s.rows) ∧
        (∀ b, Justifies combined omega r p n b ↔ s.choice = some b) := by
  have mem : some s ∈ contacts.map recognize := nine_contacts ▸ List.mem_map_of_mem (f := some) shape
  obtain ⟨c,hc,h⟩ := List.mem_map.mp mem
  obtain ⟨nm,id,named⟩ := recognized hc h
  exact ⟨nm,⟨c,hc,id,h⟩,fun pre live other =>
    ⟨fun _ _ => exact_report pre live other named,fun _ => exact_choice pre live other named⟩⟩

end S8S10.PortOrigin.OmegaAuditedOrigins
