import S8S10.InputGraphMeetingSpec
import S8S10.GroupedOmegaHistories
import S8S10.CopiedFanChurch
import S8S10.LampingChurchForks

namespace S8S10.PortOrigin.InputGraphMeetingExamples

open SourceReportSchedules (reader)
open SourceTableSemantics (Justifies)
open ProducerBindingTransport (key Key)
open InputGraphMeetingSpec (computed)
open FanJointWitness (Cells)

namespace Grouped
open GroupedSocketExamples (Site)
private def placement : Site → Placement
  | .threeTop | .threeChild => allLAPP
  | .grid => Source.openPlace
  | _ => DeepForkExample.placement

private theorem compiled (z : Site) : z.initialNet = compileRoot (placement z) z.term := by
  cases z <;> rfl

private theorem closed (z : Site) : z.term.Closed := by
  cases z <;> first | exact ThreeUseLocalDomain.closed | exact DeepForkExample.closed | exact GroupedSocketExamples.closed

/-- Three- and five-use diagonal sites and the rectangular crossing. A
    report from the other decoder cannot add a spurious alternative. -/
theorem choice (z : Site) (named : key r p n = some z.id) (base : r.initialNet = z.initialNet) :
    Justifies (reader computed) z.term r p n bit ↔ bit = GroupedSocketExamples.d z := by
  have one (xs w) : reader computed z.term r p n xs w ↔
      reader (GroupedLambdaSockets.reports GroupedLambdaSockets.At) z.term r p n xs w := by
    simp only [reader,named,Option.some.injEq,exists_eq_left',base,compiled z]
    exact InputGraphMeetingSpec.on_fronts (closed z) ((compiled z) ▸ GroupedSocketExamples.native z)
  unfold Justifies
  simp only [one]
  exact GroupedSocketExamples.site_choice z named base

theorem grid (order : Bool) :
    Justifies (reader computed) GroupedSocketExamples.rectangle (GroupedSocketExamples.meeting order)
      (GroupedSocketExamples.pos order) (GroupedSocketExamples.neg order) d ↔ d = false :=
  choice .grid (GroupedSocketExamples.same_grid order).1 (GroupedSocketExamples.same_grid order).2

theorem nonnormalizing (n : Nat) :
    (∀ nf, ¬ GroupedSocketOmega.source.NormalFormOf nf) ∧
    computed GroupedSocketOmega.source GroupedSocketOmega.start.net GroupedSocketOmega.key
      (GroupedSocketOmega.script n) (GroupedLambdaSockets.cells GroupedSocketOmega.a) :=
  ⟨GroupedSocketOmega.no_nf,(InputGraphMeetingSpec.reports_iff GroupedSocketOmega.closed).mpr
    (Or.inl (GroupedSocketOmega.every_delay n).1)⟩

end Grouped

namespace EagerChurch
open TwoCommReadbackExample (source eager frames closed)
open CopiedFanWindow (Window)
open CopiedFanReports (site)
open FrozenChurchDynamicBinding (middle developed)

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

abbrev g := compileRoot eager source
abbrev contacts := LampingChurchForks.contacts
theorem count : contacts.length = 6 := by decide +kernel
abbrev event := LampingChurchForks.sample
def name (i : Fin 6) := key (event i).state (event i).positive (event i).negative
private theorem hasName : ∀ i, (name i).isSome = true := by decide +kernel
def k (i : Fin 6) := (name i).get (hasName i)
theorem named (i : Fin 6) : name i = some (k i) := (Option.some_get _).symm
theorem same_input : ∀ i, (event i).state.initialNet = g := by decide +kernel

/-- Domain tests use only native producer wiring. The recorded choices in
    the trace do not enter the tests. -/
theorem domains : ∀ i : Fin 6, (GroupedLambdaSockets.fromKey g (k i)).isNone = true ∧
    (site g (k i)).isSome = (i.val == 1) := by decide +kernel

def parent := (site g (k 1)).get (by decide +kernel)
private theorem atParent : site g (k 1) = some parent := (Option.some_get _).symm
def wires := CommResidualPorts.candidates g (k 1).1 (k 1).2
theorem witness : Window source g parent.1 parent.2 [[]] middle := by
  exact ⟨[[]],[],middle,by simp,by decide +kernel,rfl,by decide +kernel⟩

/-- The second source beta removes the eager witness. A valid script may
    still cite its earlier cut. Requiring its last state would lose it. -/
theorem earlier_cut : Window source g parent.1 parent.2 CopiedFanChurch.script middle ∧
    CopiedFanWindow.covers g parent.1 parent.2 (FiniteSourceHistory.initial source) = false ∧
    CopiedFanWindow.covers g parent.1 parent.2 developed = false := by
  exact ⟨⟨[[]],[[.body]],developed,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    by decide +kernel,by decide +kernel⟩
theorem selected : BindingChoice.select wires = some false := by decide +kernel

/-- Quantifies every finite source script on every event of the fixed
    physical trace. A longer script cannot repair an unrecognized key. -/
theorem reports (i : Fin 6) : reader computed source (event i).state (event i).positive (event i).negative xs w ↔
    i.val = 1 ∧ (∃ s, Window source g parent.1 parent.2 xs s) ∧ w = wires := by
  change (∃ m, name i = some m ∧ computed source (event i).state.initialNet m xs w) ↔ _
  simp only [named,Option.some.injEq,exists_eq_left',same_input]
  by_cases eq : i.val = 1
  · obtain rfl : i = (1 : Fin 6) := Fin.ext eq
    simp only [Fin.val_one,true_and]
    exact (InputGraphMeetingSpec.on_residual closed atParent).trans (CopiedFanWindow.reports_iff eager closed atParent)
  · simp only [eq,false_and,iff_false]
    intro rd
    have dom := domains i
    have noGroup := Option.isNone_iff_eq_none.mp dom.1
    have noChild : site g (k i) = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (dom.2.trans (beq_eq_false_iff_ne.mpr eq)))
    rcases (InputGraphMeetingSpec.reports_iff closed).mp rd with ⟨_,_,_,hit,_⟩ | ⟨_,_,_,hit,_⟩
    · rw [noGroup] at hit; contradiction
    · rw [noChild] at hit; contradiction

theorem choice (i : Fin 6) :
    Justifies (reader computed) source (event i).state (event i).positive (event i).negative b ↔
      i.val = 1 ∧ b = false := by
  constructor
  · rintro ⟨_,_,read,pick⟩
    obtain ⟨eq,_,rfl⟩ := (reports i).mp read
    exact ⟨eq,Option.some.inj (pick.symm.trans selected)⟩
  · rintro ⟨eq,rfl⟩
    exact ⟨_,_,(reports i).mpr ⟨eq,⟨_,witness⟩,rfl⟩,selected⟩

end EagerChurch
end S8S10.PortOrigin.InputGraphMeetingExamples
