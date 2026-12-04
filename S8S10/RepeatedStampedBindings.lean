import S8S10.LocalProducerPin
import S8S10.RepeatedNewbornResidualScan

namespace S8S10.PortOrigin.RepeatedStampedBindings

open Schedule (Trace)
open LocalProducerPin (PlainWrites plain plainRows)
open RepeatedTrace (initial)
open RepeatedSource (source)
open FrontCopyFanHistory (compareRequests)
open RepeatedNextOriginTable (rows Origin)
open RepeatedNewbornResidualScan (scan visible)
open FiniteSourceHistory (run)
open DelayedIdentityCells (Wrapping project)

private theorem step_unique (left : PlainWrites s f x) (right : PlainWrites s f y) : x = y := by
  obtain ⟨a,ha,rfl⟩ := left
  obtain ⟨b,hb,rfl⟩ := right
  cases Option.some.inj (ha.symm.trans hb)
  rfl

theorem deterministic (left : Trace PlainWrites fs s x) (right : Trace PlainWrites fs s y) : x = y := by
  induction left generalizing y with
  | nil => cases right; rfl
  | cons one _ ih =>
    cases right with
    | cons other rest => exact ih (step_unique one other ▸ rest)

private theorem comm_of_side {fs : List Frame} (side : plain fs p tag = some bit) :
    ∃ f ∈ fs, f.action.pairing = some false := by
  induction fs with
  | nil => cases side
  | cons f fs ih =>
    unfold plain at side
    split at side
    · split at side
      · cases side
      · obtain ⟨a,mem,eq⟩ := ih side
        exact ⟨a,List.mem_cons_of_mem _ mem,eq⟩
    · unfold LocalProducerPin.pin at side
      split at side
      next eq => exact ⟨f,List.mem_cons_self,eq ▸ rfl⟩
      next => cases side

abbrev blank := initial.net.nodes.map fun (id,tag) => (id,tag,(none : Option Bool))

/-- The actual stored stamp, after *any* local replay of these frames, is
    the producer-side observation. Neither direction assumes the labels agree. -/
theorem stamped (path : Trace (RefFire compareRequests) fs initial r) (live : HistoryOracle.LiveFan r p n)
    (localRun : Trace PlainWrites fs blank store) :
    (p,Tag.dupPos,side) ∈ store ↔ side = (RepeatedLocalFanKey.here r p n).output := by
  have eq : store = plainRows r := deterministic localRun (LocalProducerPin.plain_trace path)
  rw [eq,← LocalProducerPin.repeated path.steps live]
  constructor
  · intro mem
    obtain ⟨⟨id,tag⟩,_,h⟩ := List.mem_map.mp mem
    cases h
    rfl
  · rintro rfl
    exact List.mem_map.mpr ⟨(p,.dupPos),live.2.1,rfl⟩

/-- The direction stored at the positive slot identifies the newborn source
    use. A source window supplies both distinct lambda copies. Discovery
    of the earlier COMM and of all four cells are conclusions. -/
theorem read (path : Trace (RefFire compareRequests) fs initial r) (live : HistoryOracle.LiveFan r p n)
    (localRun : Trace PlainWrites fs blank store) (atPin : (p,Tag.dupPos,some use) ∈ store)
    (sourceHistory : RepeatedBinderHistory.Exposes moves) :
    ∃ earlier ∈ fs, earlier.action.pairing = some false ∧
      ∃ xs edges pre rest s, Origin r p n xs edges ∧ ExtendedSourceMachine.Read source r p n xs (rows edges) ∧
        moves = pre ++ rest ∧ run (FiniteSourceHistory.initial source) pre = some s ∧ visible s = true ∧
        (∀ {t ys k}, Wrapping source pre t ys k →
          (scan t ys k use).map (project k) = some (rows edges)) ∧
        (edges false).2 ≠ (edges true).2 ∧ BindingChoice.select (rows edges) = some true := by
  have pin := ((stamped path live localRun).mp atPin).symm
  obtain ⟨f,mem,comm⟩ := comm_of_side ((LocalProducerPin.repeated path.steps live).trans pin)
  have past : r.past = fs.reverse := by simpa [initial,refInit] using FixedReference.past_of_trace path
  have prior := List.mem_reverse.mp (past ▸ mem)
  exact ⟨f,prior,comm,RepeatedNewbornResidualScan.at_native_window path ⟨f,prior,comm⟩ live pin sourceHistory⟩

end S8S10.PortOrigin.RepeatedStampedBindings
