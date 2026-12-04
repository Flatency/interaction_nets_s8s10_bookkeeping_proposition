import S8S10.HiddenCutRepair

namespace S8S10.PortOrigin.HiddenCutFrozen

open HiddenCutGap (source closed result)
open ProducerBindingTransport (key Key)
open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Fires Justifies)
open ResidualCutReference (reports)
open Schedule (Trace Unlabelled MaximalRun)
open Development (Mark)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

/-- Every application is compiled with LAPP; compileRoot installs NFRC− at node zero. -/
abbrev g := compileRoot allLAPP source
abbrev seed := refInit allLAPP source
private def oracle : Oracle := fun _ _ _ => true
def stop := Nat.repeat (ReferenceDriver.tick oracle) 21 seed
abbrev frames := stop.past.reverse
abbrev contacts := TraceSourceJoin.contacts [] frames
abbrev fires := Fires (reader reports) source

def meet (b : Bool) : SourceHistoryJoin.Contact :=
  contacts[if b then 1 else 0]'(by cases b <;> decide +kernel)
def id (b : Bool) : Key := (key (meet b).state (meet b).positive (meet b).negative).get (by cases b <;> decide +kernel)

theorem named (b : Bool) : key (meet b).state (meet b).positive (meet b).negative = some (id b) := (Option.some_get _).symm

theorem meetings : contacts = [meet false,meet true] ∧
    (meet false).positive = 20 ∧ (meet false).negative = 28 ∧
    (meet true).positive = 16 ∧ (meet true).negative = 27 := by
  exact ⟨rfl,by decide +kernel⟩

private def exposure (b : Bool) := (ResidualInitialCut.read g (id b) HiddenCutRepair.before).get (by cases b <;> decide +kernel)

/-- The first contact follows the occurrences of y in F = λx. λy. y x.
    The second follows x with exactly the four marked lists of the eager cut. -/
def table (b i j : Bool) : Option (List (Mark × Mark)) :=
  if b then HiddenCutRepair.table i j else
    if i == j then some [(⟨[.arg,.body,.body,.fn],HiddenCutRepair.trail i⟩,
      ⟨[.arg,.body],HiddenCutRepair.trail i⟩)] else some []

theorem seen (b : Bool) : ResidualCutReports.reports source g (id b) [[.fn],[]] (table b) := by
  refine ⟨[[.fn]],HiddenCutRepair.before,exposure b,by decide +kernel,
    (Option.some_get _).symm,(Option.some_get _).symm,?_,?_⟩
  · cases b <;> decide +kernel
  · funext i j; cases b <;> cases i <;> cases j <;> decide +kernel

theorem initial_misses (b : Bool) : ResidualInitialCut.read g (id b) (FiniteSourceHistory.initial source) = none := by
  apply Option.isNone_iff_eq_none.mp
  cases b <;> decide +kernel

theorem choice (b d : Bool) : Selects reports source g (id b) d ↔ d = true := by
  apply ResidualCutReference.at_residual closed (Readback.graphInput_compile allLAPP closed)
  exact ⟨_,_,seen b,by cases b <;> decide +kernel⟩

theorem at_meeting (b d : Bool) : Justifies (reader reports) source (meet b).state (meet b).positive (meet b).negative d ↔ d = true := by
  rw [SharedInputGraphSpec.named _ (named b),show (meet b).state.initialNet = g by cases b <;> decide +kernel]
  exact choice b d

theorem raw : ∃ o, Trace (RefFire o) frames seed stop := by
  obtain ⟨_,steps⟩ := ReferenceDriver.repeat_prefix oracle 21 seed
  obtain ⟨fs,path,_⟩ := steps.labels
  change Trace (RefFire oracle) fs seed stop at path
  refine ⟨oracle,?_⟩
  rw [show frames = fs by simp [frames,FixedReference.past_of_trace path,seed,refInit]]
  exact path

theorem endpoint : frames.length = 21 ∧ NoActivePair nativeSignature stop.net ∧
    Readback.graphRoot? (graphOf stop.net) = some result := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  apply (ref_terminal_iff oracle stop).mp
  apply ReferenceDriver.next_none.mp
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

theorem decisions : TerminalReportTables.Decisions reports allLAPP source frames stop := by
  refine ⟨raw,endpoint.2.1,?_⟩
  intro c mem
  change c ∈ contacts at mem
  rw [meetings.1] at mem
  obtain ⟨b,rfl⟩ : ∃ b, c = meet b := by
    rcases List.mem_cons.mp mem with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,List.mem_singleton.mp h⟩
  exact ⟨_,named b,(show (meet b).answer = true by cases b <;> decide +kernel) ▸ choice b⟩

theorem counted : Trace fires frames seed stop ∧ frames.length = 21 ∧
    frames.filterMap (·.action.pairing) = [true,true] :=
  ⟨decisions.paths.2,endpoint.1,by decide +kernel⟩

theorem maximal (tr : MaximalRun (Unlabelled fires) seed out) :
    ∃ r, out = some (21,r) ∧ graphOf r.net = graphOf stop.net ∧
      NoActivePair nativeSignature r.net ∧ Readback.graphRoot? (graphOf r.net) = some result ∧
      ∀ v, ResidualRequestReadback.observation.denotes r v ↔ v = result := by
  obtain ⟨r,fin,eq⟩ := decisions.maximal closed tr
  obtain rfl : out = some (21,r) := endpoint.1 ▸ fin
  have native := (SourceAllowedRuns.AgreesFrom.maximal (decisions.agrees closed)).mp tr
  have normal : NoActivePair nativeSignature r.net := by
    cases native with | finite pre halt => exact (ref_terminal_iff _ _).mp halt
  have bare : Readback.graphRoot? (graphOf r.net) = some result := eq ▸ endpoint.2.2
  refine ⟨r,rfl,eq,normal,bare,fun v => ?_⟩
  change RetainedRoot.atRoot (graphOf r.net) _ v ↔ v = result
  simp [RetainedRoot.atRoot,bare,eq_comm]

theorem placement : g.nodes.head? = some (0,.nfrcNeg) ∧ g.wires.head? = some (.pin 0,.port 0 1) ∧
    g.nodes.countP (fun z => z.2 == .lapp) = 4 ∧ g.nodes.all (fun z => z.2 != .app) = true := by decide +kernel

private def arms (b : Bool) := (NativeBinderSocketRead.decode source g (id b)).get (by cases b <;> decide +kernel)

private theorem paths (p : Source.Addr) : LampingProjection.address (p.map LampingProjection.direction) = p := by
  induction p with
  | nil => rfl
  | cons b bs ih => cases b <;> exact congrArg (_ :: ·) ih

/-- The old native prediction is diagonal, but the binder and variable marks
    needed by that particular decoder never coexist in a source snapshot. -/
theorem no_native_exposure (b : Bool) (xs) : ¬ BinderPortExposure.Exposed source g (id b) xs := by
  have birth : BinderSocketSeparation.useBirth source g (id b) = false := by cases b <;> decide +kernel
  simp only [BinderPortExposure.Exposed,birth,Bool.false_eq_true,if_false]
  rintro ⟨a,s,dec,ran,present⟩
  have eq : a = arms b := Option.some.inj (dec.symm.trans (Option.some_get _).symm)
  subst a
  let probe := fun (_ : List Lamping.Lambda.Path) s => !NativeBinderSocketRead.available (arms b) s (VariablePortReference.owner s)
  have back : (xs.map (List.map LampingProjection.direction)).map LampingProjection.address = xs := by
    simp [List.map_map,Function.comp_def,paths]
  have audit : LampingPrefixSearch.audit [] probe 3 [] (FiniteSourceHistory.initial source) = true := by
    cases b <;> decide +kernel
  have check := LampingPrefixSearch.all_runs audit (back.symm ▸ ran : FiniteSourceHistory.run
    (FiniteSourceHistory.initial source) ((xs.map (List.map LampingProjection.direction)).map LampingProjection.address) = some s)
  have ready := (BinderPortExposure.present_iff closed ran).mp present
  simp [probe,ready] at check

theorem old_no_answer (b d : Bool) : ¬ Selects CopiedReturnReference.reports source g (id b) d := by
  rw [SharedInputGraphSpec.selects_add]
  rintro (old|copy)
  · rcases (SharedInputGraphSpec.selects_add ..).mp old with orig | ret
    · have known : BinderSubtreeReference.known source g (id b) = true := by cases b <;> decide +kernel
      rcases (BinderAndSubtreeReports.choices closed).mp ((BinderSubtreeReference.known_iff closed known).mp orig) with
        ⟨⟨xs,exp⟩,_⟩ | sub
      · exact no_native_exposure b xs exp
      · have absent : BinderAndSubtreeReports.subtree source g (id b) = none := by cases b <;> decide +kernel
        simp [absent] at sub
    · have mem := BinderReturnReference.necessary closed ret
      have empty : BinderReturnReference.possible source g (id b) = [] := by cases b <;> decide +kernel
      simp [empty] at mem
  · obtain ⟨_,_,rd,_⟩ := copy
    have has := (CopiedPinSeparation.pins_defined rd false false).1
    have none : (DynamicCopySockets.pin g (id b).1 false).isSome = false := by cases b <;> decide +kernel
    simp [none] at has

end S8S10.PortOrigin.HiddenCutFrozen
