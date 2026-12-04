import S8S10.SocketCausality
import S8S10.NativeResidualRequests
import S8S10.ProducerBindingTransport

namespace S8S10.PortOrigin.ResidualProducerHistory

open SocketCausality (Tree extract atNode)
open ResidualRequests (Descriptor history advance requestAt)
open SourceForkRequests (Request lookup)

/-- Evaluate a residual request on its producing events and output slots.
    The two inputs to a past COMM are kept in their native polarity order. -/
def read (g : Net Tag) (base : Nat → Option Request) : Tree → Option Descriptor
  | .input name => do
      let (i,_) ← SocketCausality.resolve g name
      return .initial (← base i)
  | .output action slot pos neg =>
    match action.pairing with
    | some true => none
    | some false => do
      let outer ← read g base pos
      let inner ← read g base neg
      ResidualRequests.born outer inner slot
    | none =>
      if action.positive = .dupPos then (read g base pos).map Descriptor.asFront
      else if action.negative = .dupNeg then (read g base neg).map Descriptor.asFront
      else none

theorem of_extract (named : extract g fs i tag = some tree) :
    history base fs i = read g base tree := by
  induction fs generalizing i tag tree with
  | nil =>
    obtain ⟨_,rfl,_,found⟩ := SocketCausality.base_input named
    simp [history,read,found,Option.map_eq_bind,Function.comp_def]
  | cons f fs ih =>
    by_cases old : i < f.before.nextId
    · obtain ⟨away,atOld⟩ := SocketCausality.old_input old named
      simpa [history,advance,old,away] using ih atOld
    · obtain ⟨_,_,_,_,_,left,right,rfl⟩ := SocketCausality.born old named
      simp only [history,advance,if_neg old,read,ih left,ih right]
      cases f.action.pairing with
      | none => rfl
      | some bit => cases bit <;> rfl

theorem at_named (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (named : atNode r i tag = some tree) :
    requestAt r i = read (compileRoot A t) (lookup A t) tree := by
  rw [NativeResidualRequests.requestAt_history ct pre]
  simpa only [RefState.initialNet_of_steps pre] using of_extract (base := lookup A t) named

/-- Compare the structural answers of each of two existing reference machines
    across schedules. The two machines may disagree with each other. -/
theorem answers_same (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (other : Schedule.Steps (RefStep q) l (refInit A t) u)
    (live : HistoryOracle.LiveFan r p n) (live' : HistoryOracle.LiveFan u a b)
    (same : ProducerBindingTransport.Same r p n u a b) :
    ResidualRequests.compareRequests r p n = ResidualRequests.compareRequests u a b ∧
    FrontCopyFanHistory.compareRequests r p n = FrontCopyFanHistory.compareRequests u a b := by
  obtain ⟨pair,first,second⟩ := same
  obtain ⟨x,y⟩ := ProducerBindingTransport.key_iff.mp first
  obtain ⟨z,w⟩ := ProducerBindingTransport.key_iff.mp second
  constructor
  · simp only [ResidualRequests.compareRequests,ResidualRequests.keyAt,at_named ct pre x,at_named ct pre y,
      at_named ct other z,at_named ct other w]
  · simp only [FrontCopyFanHistory.compare_eq ct pre live,FrontCopyFanHistory.compare_eq ct other live',
      FrontCopyReplay.oracle,SocketCausality.records x,SocketCausality.records y,SocketCausality.records z,
      SocketCausality.records w,FrontCopySeed.seed_of_steps ct pre,FrontCopySeed.seed_of_steps ct other,
      RefState.initialNet_of_steps pre,RefState.initialNet_of_steps other]

end S8S10.PortOrigin.ResidualProducerHistory
