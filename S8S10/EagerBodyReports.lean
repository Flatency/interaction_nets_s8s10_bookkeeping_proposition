import S8S10.BodyReportExtension
import S8S10.EagerBodyCriterion

namespace S8S10.PortOrigin.EagerBodyReports

open GroupedSelfLive (src closed nf)
open GroupedEagerResidualGap (seed g producer stop)
open GroupedResidualSource (rowTicket colTicket captured snapshot)
open FiniteSourceHistory (initial run)
open EagerBodySources (cells erased eraseScript)
open SourceReportSchedules (Selects reader)
open BodyReportExtension (raw meaning)
open BindingChoice (binding)

set_option maxRecDepth 100000

abbrev table s u := cells s u rowTicket (colTicket false) rowTicket

private theorem pins : EagerBodyPins.examplePins.owner.get = rowTicket ∧
    EagerBodyPins.examplePins.gate.get = colTicket false ∧ EagerBodyPins.examplePins.body.get = rowTicket :=
  ⟨funext EagerBodyPins.owner_at,funext EagerBodyPins.gate_at,funext EagerBodyPins.body_at⟩

theorem raw_iff : raw src g producer xs w ↔ ∃ pre suf s u,
    xs = pre ++ suf ∧ run (initial src) pre = some s ∧ run s suf = some u ∧
    w = table s u ∧ ∀ i j, (w i j).isSome = true := by
  rw [BodyReportExtension.at_new closed EagerBodyPins.at_producer]
  constructor
  · rintro ⟨p,pre,suf,s,u,found,moves,start,tail,eq,tot⟩
    cases Option.some.inj (EagerBodyPins.at_producer.symm.trans found)
    exact ⟨pre,suf,s,u,moves,start,tail,by simpa only [pins.1,pins.2.1,pins.2.2] using eq,tot⟩
  · rintro ⟨pre,suf,s,u,moves,start,tail,eq,tot⟩
    exact ⟨_,pre,suf,s,u,EagerBodyPins.at_producer,moves,start,tail,by simpa only [pins.1,pins.2.1,pins.2.2] using eq,tot⟩

theorem off (h : raw src g producer xs w) (yes : binding w i j) : i = j := by
  obtain ⟨ps,qs,s,u,_,l,r,rfl,_⟩ := raw_iff.mp h
  have end_ : run (initial src) (ps++qs) = some u := by simp [FiniteSourceHistory.run_append,l,r]
  exact Classical.byContradiction fun ne => EagerBodySources.off end_ ne yes

def lateTable (i j : Bool) := some (if i = j then [(captured false i,rowTicket i)] else [])

theorem observed : raw src g producer (GroupedSelfLive.script false ++ eraseScript) lateTable := by
  refine raw_iff.mpr ⟨_,_,snapshot,erased,rfl,GroupedResidualSource.ran,EagerBodySources.erased_ran,?_,fun _ _ => rfl⟩
  funext i j
  simp only [table,EagerBodySources.after_erasure,and_true,lateTable]

theorem confirmed_iff : meaning src g producer xs w ↔ raw src g producer xs w ∧ ∀ i, binding w i i := by
  constructor
  · intro h
    exact ⟨h.1,fun i => h.2 _ _ observed i i (by simp [lateTable,binding])⟩
  · rintro ⟨h,diags⟩
    exact ⟨h,fun _ _ other i j yes => by obtain rfl := off other yes; exact diags i⟩

theorem recorded : meaning src g producer (GroupedSelfLive.script false ++ eraseScript) lateTable :=
  confirmed_iff.mpr ⟨observed,fun i => by simp [lateTable,binding]⟩

theorem choices : EagerBodyCriterion.Choices meaning := by
  have first := (BodyReportExtension.choices closed).mpr (Or.inl GroupedEagerResidualGap.first_choice)
  have ann : Selects meaning src g producer true := ⟨_,_,recorded,by decide +kernel⟩
  exact ⟨fun _ => ⟨fun alt => PositiveReportSupport.consistent raw alt first,fun eq => eq ▸ first⟩,
    fun _ => ⟨fun alt => PositiveReportSupport.consistent raw alt ann,fun eq => eq ▸ ann⟩⟩

theorem certificate : TerminalReportTables.Decisions meaning HiddenCutGap.eager src
    EagerBodyObservation.good.past.reverse EagerBodyObservation.good := EagerBodyCriterion.certificate choices

theorem input_sound : EagerBodyCriterion.InputSound meaning HiddenCutGap.eager src ResidualRequestReadback.observation :=
  EagerBodyCriterion.input_iff.mpr choices

theorem maximal (tr : Schedule.MaximalRun (Schedule.Unlabelled (SourceTableSemantics.Fires (reader meaning) src)) seed out) :
    ∃ z, out = some (24,z) ∧ ∀ v, ResidualRequestReadback.observation.denotes z v ↔ v = nf :=
  EagerBodyCriterion.maximal choices tr

end S8S10.PortOrigin.EagerBodyReports
