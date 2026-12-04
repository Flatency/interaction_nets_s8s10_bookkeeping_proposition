import S8S10.RepeatedStampedBindings
import S8S10.NewbornRecordObstruction

namespace S8S10.PortOrigin.RepeatedBinaryPin

open Schedule (Trace)
open RepeatedTrace (initial)
open RepeatedSource (source)
open FrontCopyFanHistory (compareRequests)
open GroupedRequestMachine (Record)
open LocalProducerPin (PlainWrites pin rhsOf)
open RepeatedLocalFanKey (here sample)

abbrev Row (α : Type) := Nat × Tag × α

def pack (x : Row (Option Bool)) : Row Bool := (x.1,x.2.1,x.2.2.getD false)

/-- Only the positive output at slot 3 of COMM writes true. All other new
    nodes write false. Existing nodes keep their own bit. -/
def Writes (before : List (Row Bool)) (f : Frame) (after_ : List (Row Bool)) : Prop :=
  ∃ rhs, rhsOf f.action = some rhs ∧ after_ =
    before.filter (fun a => a.1 != f.positiveId && a.1 != f.negativeId) ++
      rhs.nodes.map fun (slot,t) => (f.before.nextId + slot,t,(pin f.action slot).getD false)

private theorem lift_step (step : PlainWrites x f y) : Writes (x.map pack) f (y.map pack) := by
  obtain ⟨rhs,rule,rfl⟩ := step
  refine ⟨rhs,rule,?_⟩
  simp [List.map_append,List.map_map,List.filter_map,pack,Function.comp_def]

private theorem lift (t : Trace PlainWrites fs x y) : Trace Writes fs (x.map pack) (y.map pack) := by
  induction t with
  | nil => exact .nil
  | cons one _ ih => exact .cons (lift_step one) ih

private theorem deterministic (x : Trace Writes fs s u) (y : Trace Writes fs s v) : u = v := by
  induction x generalizing v with
  | nil => cases y; rfl
  | cons one _ ih =>
    cases y with
    | cons other tail =>
      obtain ⟨a,first,rfl⟩ := one
      obtain ⟨b,second,rfl⟩ := other
      cases Option.some.inj (first.symm.trans second)
      exact ih tail

abbrev blank := initial.net.nodes.map fun (id,tag) => (id,tag,false)

abbrev Key := Record × Record × Bool

def compact (v : RepeatedLocalFanKey.Key) : Key := (v.positive,v.negative,v.output.getD false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem separates : ∀ i j : Fin 6, compact (sample i) = compact (sample j) → i = j := by
  decide +kernel

theorem executes (path : Trace (RefFire compareRequests) fs initial r) :
    Trace Writes fs blank ((LocalProducerPin.plainRows r).map pack) := by
  simpa [LocalProducerPin.plainRows,initial,refInit,LocalProducerPin.plain,List.map_map,Function.comp_def,pack] using
    lift (LocalProducerPin.plain_trace path)

/-- Any valid local run gives the same bit at the positive principal.
    The two BK records and this bit are available without a node ID in the key. -/
theorem stored (path : Trace (RefFire compareRequests) fs initial r) (live : HistoryOracle.LiveFan r p n)
    (run : Trace Writes fs blank store) : (p,Tag.dupPos,b) ∈ store ↔ b = (here r p n).output.getD false := by
  rw [deterministic run (executes path),← LocalProducerPin.repeated path.steps live]
  constructor
  · intro mem
    obtain ⟨x,mem,h⟩ := List.mem_map.mp mem
    obtain ⟨⟨id,t⟩,_,rfl⟩ := List.mem_map.mp mem
    cases h
    rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨(p,.dupPos),live.2.1,rfl⟩,rfl⟩

/-- Read the stored bit at this reachable pair. Exactly one of the six
    source sites has its two records and this bit, for every scheduling
    prefix and every local replay. The table lists no pairing answers. -/
theorem identify (path : Trace (RefFire compareRequests) fs initial r) (live : HistoryOracle.LiveFan r p n)
    (run : Trace Writes fs blank store) :
    ∃ b i, (p,Tag.dupPos,b) ∈ store ∧ ∀ j : Fin 6,
      compact (sample j) = (FrontCopyReplay.records r p .dupPos,FrontCopyReplay.records r n .dupNeg,b) ↔ j = i := by
  obtain ⟨i,hit,_⟩ := RepeatedLocalFanKey.total path.steps live
  refine ⟨_,i,(stored path live run).mpr rfl,?_⟩
  intro j
  change compact (sample j) = compact (here r p n) ↔ _
  rw [hit]
  exact ⟨separates j i,fun e => e ▸ rfl⟩

/-- Equal two-record/one-bit keys transport *every* successful source table
    between schedules of this input, including all marked variables and binders. -/
theorem read_iff (ok : SourceTableSemantics.Compatible R)
    (left : Trace (RefFire compareRequests) fs initial r) (live : HistoryOracle.LiveFan r p n)
    (right : Trace (RefFire compareRequests) hs initial u) (next : HistoryOracle.LiveFan u a d)
    (first : Trace Writes fs blank one) (second : Trace Writes hs blank two)
    (pin : (p,Tag.dupPos,b) ∈ one) (otherPin : (a,Tag.dupPos,b) ∈ two)
    (positive : FrontCopyReplay.records r p .dupPos = FrontCopyReplay.records u a .dupPos)
    (negative : FrontCopyReplay.records r n .dupNeg = FrontCopyReplay.records u d .dupNeg) :
    R source r p n xs rows ↔ R source u a d xs rows := by
  have tag := ((stored left live first).mp pin).symm.trans ((stored right next second).mp otherPin)
  have same : compact (here r p n) = compact (here u a d) := Prod.ext positive (Prod.ext negative tag)
  obtain ⟨i,li,_⟩ := RepeatedLocalFanKey.total left.steps live
  obtain ⟨j,rj,_⟩ := RepeatedLocalFanKey.total right.steps next
  rw [li,rj] at same
  cases separates i j same
  exact RepeatedLocalFanKey.read_iff ok left.steps live right.steps next (li.trans rj.symm)

/-- Compare only the two physical records and the locally stored bit.
    The six entries contain keys from the input, with no ANN/COMM field. -/
def lookup (key : Key) : Option (Fin 6) :=
  (List.finRange 6).find? fun i => compact (sample i) == key

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem lookup_self : ∀ i, lookup (compact (sample i)) = some i := by decide +kernel

theorem lookup_source (path : Trace (RefFire compareRequests) fs initial r) (live : HistoryOracle.LiveFan r p n)
    (run : Trace Writes fs blank store) (pin : (p,Tag.dupPos,b) ∈ store) :
    ∃ i, lookup (FrontCopyReplay.records r p .dupPos,FrontCopyReplay.records r n .dupNeg,b) = some i ∧
      ∀ {R}, SourceTableSemantics.Compatible R → ∀ xs rows,
        R source r p n xs rows ↔ R source (RepeatedAllScheduleContacts.donor i).state
          (RepeatedAllScheduleContacts.donor i).positive (RepeatedAllScheduleContacts.donor i).negative xs rows := by
  obtain ⟨i,key,_⟩ := RepeatedLocalFanKey.total path.steps live
  have bits := (stored path live run).mp pin
  let triple : Key := (FrontCopyReplay.records r p .dupPos,FrontCopyReplay.records r n .dupNeg,b)
  have same : compact (sample i) = triple := by
    rw [← key]
    exact Prod.ext rfl (Prod.ext rfl bits.symm)
  refine ⟨i,(congrArg lookup same).symm.trans (lookup_self i),?_⟩
  intro R ok xs rows
  obtain ⟨_,seen⟩ := RepeatedAllScheduleContacts.donor_reached i
  exact RepeatedLocalFanKey.read_iff ok path.steps live seen (RepeatedAllScheduleContacts.donor_live i) key

/-- For choosing the patch alone the two original FrontCopy records
    suffice on *every* reachable meeting of this term. A finite lexical
    witness and the uniqueness of this decision are conclusions. -/
theorem decision_without_bit (path : Trace (RefFire compareRequests) fs initial r)
    (live : HistoryOracle.LiveFan r p n) :
    let answer := (GroupedRequestOrigins.decision .dupPos .dupNeg
      (FrontCopyReplay.records r p .dupPos) (FrontCopyReplay.records r n .dupNeg)).getD false
    ∃ xs table, xs.length ≤ 1 ∧ ExtendedSourceMachine.Read source r p n xs table ∧
      BindingChoice.select table = some answer ∧
      ∀ d, PreservesBinding (BindingChoice.binding table) d ↔ d = answer := by
  obtain ⟨xs,table,bound,read,sel⟩ := (SourceReadMachine.bounded_iff (A := RepeatedTrace.placement)
    RepeatedCoverageFrontier.closed path.steps).mp (RepeatedIdentityCoverage.covered path.steps live)
  have eq := FrontCopyFanHistory.compare_eq RepeatedCoverageFrontier.closed path.steps live
  have actual := sel.trans (congrArg some eq)
  exact ⟨xs,table,bound,Or.inl (Or.inl read),actual,((BindingChoice.select_eq_some_iff ..).mp actual).2⟩

end S8S10.PortOrigin.RepeatedBinaryPin
