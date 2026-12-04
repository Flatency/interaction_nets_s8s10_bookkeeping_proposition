import S8S10.PortHistoryDecoder
import S8S10.PortHistorySelection

namespace S8S10.PortOrigin.GeneralPortSnapshots

open PortHistory (Plan Table History sourceRead)
open FiniteSourceHistory (initial run)
open Development (Marked)
open Source (Addr)
open GroupedSelfLive (src)
open BindingChoice (select)

def clear (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) := (PortHistoryDecoder.decode g k).all fun q =>
  SparseForkSeparation.separated t q.last.tickets false true && SparseForkSeparation.separated t q.last.tickets true false

theorem no_cross (test : clear t g k = true) :
    ¬ PositiveReportSupport.OffDiagonal (PortHistorySelection.raw PortHistoryDecoder.decode) t g k := by
  cases hit : PortHistoryDecoder.decode g k with
  | none => rintro ⟨_,_,⟨_,_,dec,_⟩,_⟩; simp [hit] at dec
  | some q =>
    simp only [clear,hit,Option.all_some,Bool.and_eq_true] at test
    apply PortHistorySelection.no_cross hit
    intro i j ne
    cases i <;> cases j <;> first | contradiction | exact test.1 | exact test.2

/-- Read every window of a plan at a single reachable checkpoint. No gate,
    depth or COMM branch is prescribed by the observer. -/
def atState (t : Term) (s : Marked) : Plan → Table
  | .start w => w.source t s
  | .cross q side w => (atState t s q).extend (w.source t s) s side

theorem legal (q : Plan) (ran : run (initial t) ps = some s) :
    ∃ xs, ∃ h : History t q xs s, h.read (sourceRead t) = atState t s q := by
  induction q with
  | start w => exact ⟨ps,.start w ran,rfl⟩
  | cross q b w ih =>
    obtain ⟨xs,h,eq⟩ := ih
    refine ⟨xs++[],History.cross h b w (ds := []) rfl,?_⟩
    simp [History.read,atState,eq,sourceRead]

def witness (q : Plan) (b : Bool) :=
  (select (atState src GateOperandSource.snapshot q).visible == some b) ||
  (select (atState src GroupedResidualSource.snapshot q).visible == some b)

theorem sound (ok : witness q b = true) : PortHistorySelection.Witness src q b := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · obtain ⟨xs,hist,eq⟩ := legal q SparseGroupedSource.ran
    exact ⟨xs,_,hist,eq.symm ▸ beq_iff_eq.mp h⟩
  · obtain ⟨xs,hist,eq⟩ := legal q GroupedResidualSource.ran
    exact ⟨xs,_,hist,eq.symm ▸ beq_iff_eq.mp h⟩

end S8S10.PortOrigin.GeneralPortSnapshots
