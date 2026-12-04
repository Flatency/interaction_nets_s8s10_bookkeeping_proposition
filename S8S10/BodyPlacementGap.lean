import S8S10.BodyReportRegression
import S8S10.EagerBodyObservation

namespace S8S10.PortOrigin.BodyPlacementGap

open GroupedSelfLive (src closed)
open ProducerBindingTransport (key Key)
open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Fires Justifies)
open BodyReportExtension (raw meaning)
open BindingChoice (select)
open Schedule (Trace)

/-- The direct binder reader predicts a table without a patch. The
    remaining tests rule out every other reader on this producer pair. -/
def unsupported (t : Term) (g : Net Tag) (k : Key) : Bool :=
  (MultiOwnerBodyReturn.fromKey t g k).isNone && (GroupedLambdaSockets.fromKey g k).isNone &&
  (InitialCutDecision.query t g k).isNone && ((BinderPortExposure.predict t g k).any fun w => (select w).isNone) &&
  (DynamicCopySockets.pin g k.1 false).isNone && ResidualCutCalls.silentAt t g k false false &&
  (GroupedResidualPins.decode g k).isNone && (EagerBodyPins.decode g k).isNone

theorem no_raw_choice (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (off : unsupported t g k = true) : ¬ Selects raw t g k d := by
  simp only [unsupported,Bool.and_eq_true,Option.isNone_iff_eq_none] at off
  obtain ⟨⟨⟨⟨⟨⟨⟨ret,group⟩,ini⟩,pred⟩,cp⟩,local_⟩,res⟩,eager⟩ := off
  obtain ⟨tab,predict,unset⟩ := (Option.any_eq_true ..).mp pred
  have unset' : select tab = none := Option.isNone_iff_eq_none.mp unset
  rintro ⟨ps,w,(((early | copied) | cut) | residual) | body,pick⟩
  · have would := (CopiedReturnReference.old_iff ct input).mp (show Selects CopiedReturnReference.base t g k d from
      ⟨ps,w,early,pick⟩)
    simp only [CopiedReturnReference.oldChoice,ret,predict,ini,unset',reduceCtorEq,
      and_false,or_self,false_or] at would
    obtain ⟨_,_,⟨_,_,_,got,_⟩,_⟩ := would
    simp [group] at got
  · exact CopiedReturnCalls.silent (j := false) (Or.inl cp) copied
  · exact ConfirmedCallReports.local_silent ct local_ cut
  · obtain ⟨_,_,got,_⟩ := residual
    simp [res] at got
  · obtain ⟨_,_,_,_,_,got,_⟩ := body
    simp [eager] at got

theorem no_choice (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (off : unsupported t g k = true) : ¬ Selects meaning t g k d :=
  fun h => no_raw_choice ct input off (PositiveReportSupport.forget h)

/-- All applications except the gate itself are eager. -/
def gate : Source.Addr := [.arg,.body,.arg]
def place : Placement := fun p => p != gate
abbrev seed := refInit place src
abbrev g := compileRoot place src
def moves : List PortOrigin.Trace.Move := [⟨2,1,.lam,.app⟩,⟨7,6,.lam,.dupNeg⟩,⟨9,8,.lam,.app⟩,⟨12,11,.lapp,.dupNeg⟩]
def stop := PortOrigin.Trace.runScript seed moves
abbrev frames := stop.past.reverse

/-- Name the two fronts by their original lambda, gate application and
    input forks, independently of allocation or scheduling. -/
def producer : Key :=
  (.output (actionOf .lam .dupNeg false) 2 (.input (.lambda [.arg]))
      (.input (.fork [.fn] (GroupedResidualPins.outerUse true))),
   .output (actionOf .lapp .dupNeg false) 2 (.input (.application gate))
      (.input (.fork [.arg,.body,.fn] (GroupedResidualPins.innerUse true))))

theorem native (o : Oracle) : Trace (RefFire o) frames seed stop := by
  have reached := PortOrigin.Trace.script_reachable o seed moves (by decide +kernel)
  obtain ⟨fs,path,_⟩ := reached.labels
  have back : stop.past = fs.reverse := by simpa only [seed,refInit,List.append_nil] using FixedReference.past_of_trace path
  exact (show frames = fs by simp [frames,back]).symm ▸ path

theorem prefix_ (R : SourceTableSemantics.Reader) : Trace (Fires R src) frames seed stop := by
  apply SourceTableSemantics.realize (native (fun _ _ _ => false))
  intro c mem
  have none_ : TraceSourceJoin.contacts [] frames = [] := rfl
  change c ∈ TraceSourceJoin.contacts [] frames at mem
  simp [none_] at mem

theorem live : HistoryOracle.LiveFan stop 18 22 ∧ key stop 18 22 = some producer := by decide +kernel

theorem first_fan : ∀ i : Fin 4, ((First.moves (PortOrigin.Trace.runScript seed (moves.take i.val)).net).filter
    (fun m => m.a == .dupPos && m.b == .dupNeg)).isEmpty = true := by decide +kernel

def emptyTable : FanJointWitness.Cells := fun _ _ => some []

theorem predicted : BinderPortExposure.predict src g producer = some emptyTable := by
  have test : ((BinderPortExposure.predict src g producer).any fun w =>
      [false,true].all fun i => [false,true].all fun j => w i j == some []) = true := by decide +kernel
  obtain ⟨w,hit,total⟩ := (Option.any_eq_true ..).mp test
  have same : w = emptyTable := by
    funext i j
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp total i (by cases i <;> simp)) j (by cases j <;> simp))
  exact same ▸ hit

theorem blocked : unsupported src g producer = true := by decide +kernel

theorem waiting (d : Bool) : ¬ Justifies (reader meaning) src stop 18 22 d := by
  rw [SharedInputGraphSpec.named _ live.2,RefState.initialNet_of_steps (native (fun _ _ _ => false)).steps]
  exact no_choice closed (Readback.graphInput_compile place closed) blocked

theorem not_covered : ¬ SourceDecisionView.Covered (reader meaning) ReachableSourceReference.closedInputs := by
  intro cov
  let s : SourceDecisionView.Site (reader meaning) ReachableSourceReference.closedInputs :=
    ⟨place,src,closed,frames,stop,18,22,prefix_ _,live.1⟩
  obtain ⟨b,choose⟩ := cov s
  exact waiting b choose

end S8S10.PortOrigin.BodyPlacementGap
