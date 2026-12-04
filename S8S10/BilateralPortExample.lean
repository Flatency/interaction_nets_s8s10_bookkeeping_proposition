import S8S10.BilateralPortAncestry
import S8S10.GateBaseCuts
import S8S10.OmegaPrefixReplay

namespace S8S10.PortOrigin.BilateralPortExample

open ReferenceExamples (omega)
open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Fires Justifies)
open ProducerBindingTransport (key Key)
open SocketCausality (Tree)
open BilateralPortGeometry (out)
open GeneralPortReference (meaning extra)
open TraceSourceJoin (contacts)
open PositiveReportSupport (confirmed)

set_option maxRecDepth 100000
set_option maxHeartbeats 1200000

abbrev seed := refInit allLAPP omega
abbrev g := compileRoot allLAPP omega
abbrev stop := OmegaPrefixReplay.conservative 11
abbrev frames := stop.past.reverse
def name := (key stop 26 23).get (by decide +kernel)
private theorem closed : omega.Closed := by simp [ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

theorem named : key stop 26 23 = some name := (Option.some_get _).symm
theorem live : HistoryOracle.LiveFan stop 26 23 := by decide +kernel

/-- The splitter copied into row zero produces the new binder front.
    The other principal is the splitter in row one of the very same COMM. -/
def siblings (k : Key) : Bool := match k with
  | (.output lam 2 _ (.output x 0 p n), .output y 1 p' n') =>
    lam == actionOf .lam .dupNeg false && x == BilateralPortGeometry.comm && y == x && p == p' && n == n'
  | _ => false

theorem sibling_shape : ∃ obj p n, name =
    (.output (actionOf .lam .dupNeg false) 2 obj (out p n 0),out p n 1) := by
  have ok : siblings name = true := by decide +kernel
  unfold siblings at ok
  split at ok <;> try contradiction
  rename_i lam obj x p n y p' n' shape
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := ok
  exact ⟨_,_,_,shape⟩

private abbrev origin (id : Nat) := BilateralPortAncestry.origin (SourceForkRequests.lookup allLAPP omega) stop.past id

/-- The total live-fan fold, which does not need the two named passive
    syntax trees, independently recovers the same pair of sibling rows. -/
theorem origins : ∃ p n,
    origin 26 = some (.spread (actionOf .lam .dupNeg false) 2 (.grid true false p n)) ∧
    origin 23 = some (.grid true true p n) := by
  let extractParents : Option BilateralPortAncestry.Origin → Option (BilateralPortAncestry.Origin × BilateralPortAncestry.Origin) :=
    fun | some (.grid true true x y) => some (x,y) | _ => none
  let pair := (extractParents (origin 23)).get (by decide +kernel)
  exact ⟨pair.1,pair.2,by decide +kernel⟩

/-- The failure is independent of source script, including all partial
    reports. The combined reader is handled separately below. -/
theorem no_new_report (xs w) : ¬ extra omega g name xs w := by
  obtain ⟨obj,p,n,eq⟩ := sibling_shape
  rw [eq]
  exact PortHistorySelection.no_decode (BilateralPortGeometry.current_no_plan
    (i := true) (BilateralPortGeometry.row_iff.mpr ⟨rfl,rfl⟩))

private def checked (c : SourceHistoryJoin.Contact) :=
  (key c.state c.positive c.negative).any fun k =>
    (PortHistoryDecoder.decode g k).isNone &&
    (if c.answer then GateBaseCuts.diagonal omega g k else GateBaseCuts.born omega g k)

/-- All earlier fan choices have independent witnesses under the same
    combined reader. No arbitrary earlier COMM is used to reach the row. -/
theorem reached : Schedule.Trace (Fires (reader meaning) omega) frames seed stop ∧
    frames.length = 11 ∧ frames.filterMap (·.action.pairing) = [false,true,true] := by
  refine ⟨SourceTableSemantics.realize (OmegaPrefixReplay.conservative_trace 11) ?_,by decide +kernel⟩
  intro c mem
  have all_ : (contacts [] frames).all checked = true := by decide +kernel
  obtain ⟨k,id_,ok⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp all_ c mem)
  obtain ⟨off,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil (OmegaPrefixReplay.conservative_trace 11) c mem
  rw [SharedInputGraphSpec.named _ id_,RefState.initialNet_of_steps pre,GeneralPortReference.silent (Option.isNone_iff_eq_none.mp off)]
  cases b : c.answer
  · exact GateBaseCuts.comm closed (by simpa [b] using pass)
  · exact GateBaseCuts.ann closed (by simpa [b] using pass)

/-- One previous root beta enables the birth observation at the next
    root beta. At the resulting source window the older reader selects
    COMM. Confirmation in the full union therefore selects COMM uniquely. -/
theorem decision :
    BinderPortExposure.Exposed omega g name [[],[]] ∧
    ∀ b, Justifies (reader meaning) omega stop 26 23 b ↔ b = false := by
  have shown := (BinderAndSubtreeReports.check_iff closed (pre := [[]]) (cut := [])).mp
    (by decide +kernel : BinderAndSubtreeReports.check omega g name [[]] [] = true)
  have sock : BinderAndSubtreeReports.socket omega g name = some false := by decide +kernel
  have hit := (BinderAndSubtreeReports.choices closed).mpr (.inl ⟨⟨_,shown⟩,sock⟩)
  obtain ⟨xs,w,rd,pick⟩ := (BinderSubtreeReference.known_iff closed (by decide +kernel)).mpr hit
  have accepted : Selects meaning omega g name false :=
    PositiveReportSupport.comm_iff.mpr ⟨xs,w,.inl (.inl (.inl (.inl (.inl (.inl (.inl rd)))))),pick⟩
  refine ⟨shown,fun b => ?_⟩
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps (OmegaPrefixReplay.conservative_trace 11).steps]
  exact ⟨fun h => PositiveReportSupport.consistent _ h accepted,fun h => h ▸ accepted⟩

/-- At an earlier point the very same input has executed no fan choice.
    Its first negative principal is an input splitter. Hence the new
    branch alone fails coverage even on its own admitted prefixes. -/
theorem first_gap :
    ¬ SourceTableReference.Covered (reader extra) allLAPP omega ∧
    ¬ SourceTableReference.Covered (reader (confirmed extra)) allLAPP omega := by
  let first := OmegaPrefixReplay.conservative 7
  let idx := (key first 14 7).get (by decide +kernel)
  have native := OmegaPrefixReplay.conservative_trace 7
  have rawPath (R : SourceTableSemantics.Reader) : Schedule.Trace (Fires R omega) first.past.reverse seed first := by
    apply SourceTableSemantics.realize native
    intro c mem
    exact (List.not_mem_nil (show c ∈ [] from mem)).elim
  have pair : HistoryOracle.LiveFan first 14 7 := by decide +kernel
  have named' : key first 14 7 = some idx := (Option.some_get _).symm
  have absent : PortHistoryDecoder.decode g idx = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
  have no (b : Bool) : ¬ Selects extra omega g idx b :=
    fun ⟨xs,w,hit,_⟩ => PortHistorySelection.no_decode absent hit
  constructor
  · intro covered
    obtain ⟨b,hit⟩ := covered (rawPath _) pair
    rw [SharedInputGraphSpec.named _ named',RefState.initialNet_of_steps native.steps] at hit
    exact no b hit
  · intro covered
    obtain ⟨b,hit⟩ := covered (rawPath _) pair
    rw [SharedInputGraphSpec.named _ named',RefState.initialNet_of_steps native.steps] at hit
    exact no b (PositiveReportSupport.forget hit)

end S8S10.PortOrigin.BilateralPortExample

