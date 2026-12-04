import S8S10.ReturnCutExposure
import S8S10.ReturnRequestGroups
import S8S10.ReturnSocketGeometry
import S8S10.ReturnCutWires

namespace S8S10.PortOrigin.ReturnCutCompatibility

open BindingChoice (binding select)
open AffineReturnPorts (sites)
open MultiOwnerBodyReturn (fromKey)
open ReturnPortAgreement (cells Exposed)
open BinderReturnReference (reports)
open SourceReportSchedules (reader Selects)
open ReachableSourceReference (closedInputs)
open ProducerBindingTransport (key)
open SourceDecisionView (Site)
open InputGraphSocketBindings (exposure)

/-- Recover the original ordered addresses on both sides from the actual
    native outputs. Moved and copied producers are allowed by the return decoder. -/
theorem alignment (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) (hit : exposure t g k = some e) :
    f.row.caller.copies = [] ∧ ∀ b, (e.ports.pins.pos.get b).uses = sites f.row b ∧
      (e.ports.pins.neg.get b).uses = sites f.col b := by
  obtain ⟨_,_,q,v,l,r,_,_,row,col⟩ := ReturnSocketGeometry.key_data found
  obtain ⟨_,axes⟩ := ReturnSocketGeometry.overlap input found hit
  refine ⟨ReturnRequestGroups.caller_copies l rfl (axes false).2.2.1 row,fun b => ?_⟩
  exact ⟨((ReturnRequestGroups.reqMarks_sites row b).trans
      (ReturnRequestGroups.request_groups l rfl (axes b).2.2.1)).symm,
    ((ReturnRequestGroups.reqMarks_sites col b).trans
      (ReturnRequestGroups.request_groups r rfl (axes b).2.2.2)).symm⟩

/-- The source beta reported by the common cut itself supplies a valid
    return window, even if no return-side script was supplied. -/
theorem initial_copy (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) (hit : exposure t g k = some e) : InitialBodyReturn.Direct t f e.cut := by
  obtain ⟨caller,axes⟩ := alignment input found hit
  exact ReturnCutExposure.direct (FrozenRequestBinding.focus input found).2.1 (ReturnCutExposure.cuts hit false).1
    (axes false).1 ((ReturnSocketGeometry.overlap input found hit).2 false).1 caller
    (ReturnSocketGeometry.owner_uncopied input found hit)

theorem window (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) (hit : exposure t g k = some e) : MultiOwnerBodyReturn.HasWindow t f := by
  obtain ⟨u,w,_⟩ := InitialBodyReturn.window input found (initial_copy input found hit)
  exact ⟨[],_,u,rfl,⟨w⟩⟩

/-- Decode the support of every actual common-cut table at a return.
    The rule counts a shared variable with its lexical binder even when the
    variable was captured by a lambda outside the argument. -/
theorem support (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) (hit : exposure t g k = some e) (i j : Bool) :
    binding (e.ports.rows t e.next) i j ↔ binding (cells f) i j := by
  obtain ⟨role,axes⟩ := ReturnSocketGeometry.overlap input found hit
  have same := (alignment input found hit).2
  have occ := ReturnCutWires.occupied_iff ct (axes i).1 (axes j).2.1
    (ReturnCutExposure.cuts hit i).1 (ReturnCutExposure.cuts hit j).2
    (InputGraphSocketBindings.fires hit) (ReturnCutExposure.source_body input found)
  rw [(same i).1,(same j).2] at occ
  simpa [binding,LampingBinderCut.Window.rows,role,LampingCommonCut.Ports.rows,cells,
    List.isEmpty_eq_false_iff_exists_mem] using occ

/-- Including failure to select either patch. -/
theorem select_eq (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) (hit : exposure t g k = some e) :
    select (e.ports.rows t e.next) = select (cells f) := by
  have eq := funext fun i => funext fun j => propext (support ct input found hit i j)
  have total (i j : Bool) : (e.ports.rows t e.next i j).isSome = true := by
    simp [LampingBinderCut.Window.rows,(ReturnSocketGeometry.overlap input found hit).1,LampingCommonCut.Ports.rows]
  apply Option.ext
  intro d
  simp only [BindingChoice.select_eq_some_iff,eq,total,cells,Option.isSome_some]

/-- For the complete union, no additional (or conflicting) decision can
    come from a common cut. Existence of the genuine return event remains
    essential. This holds on every source script and allows divergent input. -/
theorem choices (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (found : fromKey t g k = some f) :
    Selects reports t g k d ↔ Exposed t f ∧ select (cells f) = some d := by
  rw [ReturnPortAgreement.at_return ct input found]
  constructor
  · rintro (extra | ok)
    · obtain ⟨e,hit,pick⟩ := Option.bind_eq_some_iff.mp extra
      exact ⟨.inl (window input found hit),(select_eq ct input found hit).symm.trans pick⟩
    · exact ok
  · exact Or.inr

theorem reachable (s : Site (reader reports) closedInputs)
    (named : key s.state s.positive s.negative = some k)
    (found : fromKey s.term s.state.initialNet k = some f) :
    s.allows d ↔ Exposed s.term f ∧ select (cells f) = some d := by
  have input := ReachableSourceReference.source_on_trace (r := refInit s.placement s.term)
    (Readback.graphInput_compile s.placement s.allowed) s.path
  exact (SharedInputGraphSpec.named _ named).trans (choices s.allowed input found)

/-- The same condition for every native prefix exposing the named
    meeting, even one executed by a different oracle. No synchronization
    or common source script is assumed between two such prefixes. -/
theorem at_prefix (ct : t.Closed) (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (named : key r p q = some k) (found : fromKey t (compileRoot A t) k = some f) :
    SourceTableSemantics.Justifies (reader reports) t r p q d ↔ Exposed t f ∧ select (cells f) = some d := by
  rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps pre]
  exact choices ct (Readback.graphInput_compile A ct) found

/-- At return sites only coverage remains. A defined source mask without an
    actual copy, and a real copy with an unsupported mask, both fail coverage. -/
def SiteRequirement (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) : Prop :=
  match fromKey t g k with
  | some f => Exposed t f ∧ (select (cells f)).isSome = true
  | none => ∃ d, ∀ b, BinderSubtreeReference.allows t g k b ↔ b = d

def Sites : Prop := ∀ s : Site (reader reports) closedInputs, ∃ k,
  key s.state s.positive s.negative = some k ∧ SiteRequirement s.term s.state.initialNet k

theorem sites_iff : ReturnPortAgreement.Sites ↔ Sites := by
  have local_ (s : Site (reader reports) closedInputs) {k : ProducerBindingTransport.Key} (named : key s.state s.positive s.negative = some k) :
      (∃ d, ∀ b, ReturnPortAgreement.AtKey s.term s.state.initialNet k b ↔ b = d) ↔
        SiteRequirement s.term s.state.initialNet k := by
    cases found : fromKey s.term s.state.initialNet k with
    | none => simp only [ReturnPortAgreement.AtKey,SiteRequirement,found]
    | some f =>
      simp only [SiteRequirement,found]
      have law (b : Bool) := (ReturnPortAgreement.site_iff (d := b) s named).symm.trans (reachable s named found)
      simp only [law]
      constructor
      · rintro ⟨d,ok⟩
        obtain ⟨ex,hit⟩ := (ok d).mpr rfl
        exact ⟨ex,Option.isSome_iff_exists.mpr ⟨d,hit⟩⟩
      · rintro ⟨ex,ok⟩
        obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp ok
        exact ⟨d,fun b => ⟨fun h => Option.some.inj (h.2.symm.trans hit),fun h => ⟨ex,h ▸ hit⟩⟩⟩
  constructor <;> intro h s <;> obtain ⟨k,id,ok⟩ := h s
  · exact ⟨k,id,(local_ s id).mp ok⟩
  · exact ⟨k,id,(local_ s id).mpr ok⟩

theorem specification_iff (obs : ReferenceObservation) (B : Implementation L M) (I : Interpretation L M)
    (phys : Observer L M) (F : Cost.Bound) :
    (∃ o, ReachableSourceReference.Represents (reader reports) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader reports)) o B I phys F obs) ↔
    Sites ∧ CertifiedBookkeepingSpec.Sound reports obs ∧ TerminalReportTables.HasTerminalCertificates reports ∧
      PhysicalAddressReadback.Structural (SourceReportSchedules.completion reports) B I ∧
      CertifiedBookkeepingSpec.Measured reports B phys F := by
  rw [ReturnPortAgreement.specification_iff,sites_iff]

end S8S10.PortOrigin.ReturnCutCompatibility
