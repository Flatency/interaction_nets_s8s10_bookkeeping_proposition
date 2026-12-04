import S8S10.PortHistoryMeaning
import S8S10.PortHistoryProjection

namespace S8S10.PortOrigin.PortHistoryTrace

open PortHistoryMeaning (Admits)
open PositiveReportSupport (confirmed)
open ProducerBindingTransport (key)
open SourceReportSchedules (reader)
open SourceTableSemantics (Fires Justifies)
open Schedule (Trace)
open TraceSourceJoin (contacts)

abbrev source := confirmed GeneralPortReference.extra
abbrev viaGraph := confirmed (PortHistory.reports PortHistory.graphRead PortHistoryDecoder.decode)

/-- The identifiers locate this occurrence in this net only. The condition
    carried across schedules is the producer/output key and the binding
    incidence at its initial graph. -/
def Supported (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  ∃ k, key r p n = some k ∧ Admits t r.initialNet k d

theorem at_site : Justifies (reader source) t r p n d ↔ Supported t r p n d := by
  constructor
  · intro ok
    have named := ok
    obtain ⟨_,_,⟨k,id_,_⟩,_⟩ := named
    exact ⟨k,id_,(PortHistoryMeaning.at_native_pair id_).mp ok⟩
  · rintro ⟨k,id_,h⟩
    exact (PortHistoryMeaning.at_native_pair id_).mpr h

theorem same_site (left : key r p n = some k) (right : key u a b = some k)
    (initial : r.initialNet = u.initialNet) :
    Supported t r p n d ↔ Supported t u a b d := by
  simp [Supported,left,right,initial]

theorem graph_read (ct : t.Closed) : reader viaGraph t = reader source t := by
  funext r p n xs w
  simp only [reader,viaGraph,source,GeneralPortReference.extra,
    ConfirmedLampingSpec.confirmed_congr (fun _ _ => PortHistory.reports_eq ct)]

theorem graph_fires (ct : t.Closed) : Fires (reader viaGraph) t = Fires (reader source) t := by
  funext r f u
  simp only [Fires,Justifies,graph_read ct]

/-- For any finite native run, including one scheduled with an incorrect
    oracle, the source accepts exactly those runs whose earlier fan choices
    all have port-incidence witnesses. Nothing is required of non-fan steps
    beyond their actual native rewrites, and nothing is required of the
    future of the run. -/
theorem trace_iff (native : Trace (RefFire o) fs r z) :
    Trace (Fires (reader source) t) fs r z ↔
      ∀ c ∈ contacts r.past fs, Supported t c.state c.positive c.negative c.answer := by
  exact ⟨fun path c mem => at_site.mp (SourceReportSchedules.explained path c mem),
    fun why => SourceTableSemantics.realize native (fun c mem => at_site.mpr (why c mem))⟩

theorem graph_trace_iff (ct : t.Closed) (native : Trace (RefFire o) fs r z) :
    Trace (Fires (reader viaGraph) t) fs r z ↔
      ∀ c ∈ contacts r.past fs, Supported t c.state c.positive c.negative c.answer := by
  rw [graph_fires ct]
  exact trace_iff native

end S8S10.PortOrigin.PortHistoryTrace
