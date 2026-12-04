import S8S10.FirstCommSeed
import S8S10.ContractWellFormed
import S8S10.RepeatedEarlyMeetings

namespace S8S10.PortOrigin.SecondMeetingBinding

open HistoryOracle.RepeatedBinderRuns (afterComm)
open RepeatedEveryPrefix (sourceInput)
open RepeatedGridPorts (traceUse)
open RepeatedSource (siteF)

/-- Two ends of the copied x-use wires, and the principal pair of the
    earlier spread of the original I. -/
inductive Site where
  | grid (use : Bool)
  | outerIdentity
  deriving DecidableEq, Repr

def Site.pos : Site → Bool → Nat
  | .grid use, _ => 40 + use.toNat
  | .outerIdentity, alt => if alt then 28 else 32

def Site.neg : Site → Bool → Nat
  | .grid use, _ => if use then 36 else 37
  | .outerIdentity, alt => if alt then 29 else 33

/-- Recover both endpoints by the producing interactions and their sockets.
    For I both anchors originate at one LAM spread. -/
def Site.Origin (s : Site) (past : List Frame) (p n : Nat) : Prop :=
  match s with
  | .grid use => traceUse .fork p past = some use ∧ traceUse .application n past = some use
  | .outerIdentity => RepeatedRecognition.birthKey past p n = some RepeatedIdentityPorts.key

def requestAt (r : RefState) (id : Nat) :=
  ((Lineage.history sourceInput r.past).lookup id).bind Lineage.Label.request

private def markAt (r : RefState) (id : Nat) (slot : Bool) :=
  (requestAt r id).map (·.branch slot)

structure Tracked (s : Site) (r : RefState) (p n : Nat) : Prop where
  active : ActiveAt nativeSignature r.net p n .dupPos .dupNeg
  origin : s.Origin r.past p n
  positive : requestAt r p = some RepeatedGridPorts.outerRequest
  negative : requestAt r n = some RepeatedGridPorts.outerRequest

private instance (r : RefState) (p n : Nat) : Decidable (ActiveAt nativeSignature r.net p n .dupPos .dupNeg) := by
  unfold ActiveAt Net.HasWire
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem immediate (alt : Bool) (s : Site) : Tracked s (afterComm alt) (s.pos alt) (s.neg alt) := by
  cases alt <;> cases s with
  | grid b =>
    cases b <;> constructor <;> first | (unfold Site.Origin; decide +kernel) | decide +kernel
  | outerIdentity =>
    constructor <;> first | (unfold Site.Origin; decide +kernel) | decide +kernel

private theorem origin_survives (s : Site) (old : s.Origin r.past p n) (a : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (fire : RefFire o r f u) (away : DisjointPair f.positiveId f.negativeId p n) : s.Origin u.past p n := by
  have pre : f.before = r.net := by cases fire; rfl
  have post : u.past = f :: r.past := by cases fire; rfl
  rw [post]
  cases s with
  | grid j =>
    have pk : RepeatedGridPorts.End.kept .fork f p = true := by
      simp [RepeatedGridPorts.End.kept,pre,RepeatedGridPorts.End.tag,a.2.1,away.1,away.2.1]
    have nk : RepeatedGridPorts.End.kept .application f n = true := by
      simp [RepeatedGridPorts.End.kept,pre,RepeatedGridPorts.End.tag,a.2.2.1,away.2.2.1,away.2.2.2]
    simpa only [Site.Origin,traceUse,pk,nk,if_true] using old
  | outerIdentity =>
    have survived : RepeatedRecognition.survived f p n := ⟨pre ▸ a.2.1,pre ▸ a.2.2.1,away⟩
    have earlier : ¬ RepeatedRecognition.atBirth f p n := fun new =>
      f.before.fresh_disjoint survived.1 2 (RepeatedRecognition.atBirth_layout.mp new).2.2.1
    simpa only [Site.Origin,RepeatedRecognition.birthKey,earlier,survived,if_false,if_true] using old

theorem Tracked.after_disjoint (h : Tracked s r p n) (fire : RefFire o r f u)
    (apart : DisjointPair f.positiveId f.negativeId p n) : Tracked s u p n := by
  refine ⟨?_,origin_survives s h.origin h.active fire apart,?_,?_⟩
  · cases fire with | fire active rhs => exact h.active.after_disjoint apart
  · simpa only [requestAt,Lineage.history_after_other fire h.active.2.1 apart.1 apart.2.1] using h.positive
  · simpa only [requestAt,Lineage.history_after_other fire h.active.2.2.1 apart.2.2.1 apart.2.2.2] using h.negative

private theorem keep (fire : RefFire o r f u) (off : f.action.pairing.isNone)
    (wf : r.net.WellFormed nativeSignature boundary) (h : Tracked s r p n) : Tracked s u p n := by
  apply h.after_disjoint fire
  cases fire with
  | fire active rhs =>
    rcases ActiveAt.eq_or_disjoint wf active h.active with ⟨_,_,rfl,rfl⟩ | no
    · contradiction
    · exact no

private theorem along (path : Schedule.Trace (RefFire o) fs r u) (off : SoleFanAncestry.separate fs = true)
    (wf : r.net.WellFormed nativeSignature boundary) (h : Tracked s r p n) : Tracked s u p n := by
  induction path with
  | nil => exact h
  | cons fire _ ih =>
    obtain ⟨single,rest⟩ := Bool.and_eq_true_iff.mp off
    exact ih rest (fire.wellFormed wf) (keep fire single wf h)

theorem tracked (alt : Bool) (s : Site) (path : Schedule.Trace (RefFire o) fs (afterComm alt) u)
    (off : SoleFanAncestry.separate fs = true) : Tracked s u (s.pos alt) (s.neg alt) := by
  have pre := HistoryOracle.replay_verified (HistoryOracle.RepeatedBinderRuns.ninth_comm alt).2.2 (fun _ _ _ => false)
  exact along path off (reference_wellFormed pre RepeatedTrace.wellFormed.1) (immediate alt s)

def Site.Wire : Site → Type
  | .grid _ => RepeatedBinderHistory.Wire
  | .outerIdentity => RepeatedIdentityHistory.Wire

def Site.Seen (s : Site) (moves : List Source.Addr) : Prop :=
  match s with
  | .grid _ => RepeatedBinderHistory.Exposes moves
  | .outerIdentity => RepeatedIdentityHistory.Exposes moves

theorem Site.defaultSeen (s : Site) : s.Seen RepeatedBinderHistory.defaultMoves := by
  cases s with
  | grid => exact RepeatedBinderHistory.defaultSeen
  | outerIdentity => exact RepeatedIdentityHistory.defaultSeen

def Site.wires : (s : Site) → List Source.Addr → Development.Mark → Development.Mark → Option (List s.Wire)
  | .grid use, moves => RepeatedGridHistory.wires moves use
  | .outerIdentity, moves => RepeatedIdentityHistory.wires moves

def Site.expected : (s : Site) → Bool → s.Wire
  | .grid use, b => RepeatedBinderHistory.expected b use
  | .outerIdentity, b => RepeatedIdentityHistory.expected b

/-- Pull actual auxiliary marks, then look up their variable-to-lambda
    wires in the finite marked source history appropriate to this producer. -/
def Site.probe (s : Site) (moves : List Source.Addr) (r : RefState) (p n : Nat) (i j : Bool) :=
  (markAt r p i).bind fun a => (markAt r n j).bind fun b => s.wires moves a b

theorem four_cells (h : Tracked s r p n) (seen : s.Seen moves) (i j : Bool) :
    s.probe moves r p n i j = some (if i == j then [s.expected i] else []) := by
  simp only [Site.probe,markAt,h.positive,h.negative,Option.map_some,Option.bind_some]
  cases s with
  | grid use =>
    have cells := RepeatedGridHistory.source_wires seen use i j
    cases i <;> cases j <;> exact cells
  | outerIdentity =>
    have cells := RepeatedIdentityHistory.source_wires seen i j
    cases i <;> cases j <;> exact cells

/-- Holds for every delay before the next fan/fan interaction and every
    finite source history exposing the requisite copies. -/
theorem requires_ann (alt : Bool) (s : Site) (path : Schedule.Trace (RefFire o) fs (afterComm alt) u)
    (off : SoleFanAncestry.separate fs = true) (seen : s.Seen moves) (choice : Bool) :
    PreservesBinding (BindingChoice.binding (s.probe moves u (s.pos alt) (s.neg alt))) choice ↔ choice = true :=
  (RepeatedEarlyMeetings.diagonal (w := fun i _ => s.expected i) (four_cells (tracked alt s path off) seen)).2 choice

theorem select_ann (alt : Bool) (s : Site) (path : Schedule.Trace (RefFire o) fs (afterComm alt) u)
    (off : SoleFanAncestry.separate fs = true) (seen : s.Seen moves) :
    BindingChoice.select (s.probe moves u (s.pos alt) (s.neg alt)) = some true :=
  (BindingChoice.select_eq_some_iff ..).mpr
    (RepeatedEarlyMeetings.diagonal (w := fun i _ => s.expected i) (four_cells (tracked alt s path off) seen))

end S8S10.PortOrigin.SecondMeetingBinding
