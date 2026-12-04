import S8S10.GateReference
import S8S10.GateFamilyLimits

namespace S8S10.PortOrigin.GateFamilyGap

open GateOperandPlacements (copiedGate copiedInner argumentBody entries)
open GroupedSelfLive (src closed)
open GateOperandSchedules (inner)
open ProducerBindingTransport (key Key)
open SourceReportSchedules (Selects reader)
open SourceTableSemantics (Fires Justifies)
open GateReference (raw meaning)
open SparseGroupedSource (reports observe snapshot script)
open GroupedLambdaSockets (Sockets fromKey)
open GroupedResidualCertificate (entry)
open Schedule (Trace)
open TraceSourceJoin (contacts)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def tickets (b : Bool) : Sockets :=
  let ls (p : Source.Addr) (i : Bool) : List Development.Mark :=
    [⟨p,[GroupedResidualPins.outerUse i,GroupedResidualPins.innerUse b]⟩]
  let axis (p : Source.Addr) := (⟨ls p false,ls p true⟩ : Branches (List Development.Mark))
  ⟨axis [.arg,.body,.arg,.fn],axis GroupedResidualPins.bodyLambda⟩
private def rows (b : Bool) := SparseGroupedSource.observe src snapshot (tickets b)

private def onlyGrouped (g : Net Tag) (k : Key) :=
  (MultiOwnerBodyReturn.fromKey src g k).isNone && (NativeBinderSocketRead.decode src g k).isNone &&
  (InputGraphSocketBindings.exposure src g k).isNone && (DynamicCopySockets.pin g k.1 false).isNone &&
  (LampingBinderCut.window g k).isNone && (GroupedResidualPins.decode g k).isNone && (EagerBodyPins.decode g k).isNone

private def tests (g : Net Tag) := [false,true].all fun b =>
  fromKey g (copiedInner b) == some (tickets b) && onlyGrouped g (copiedInner b)

set_option maxHeartbeats 0 in
private theorem all_checks : (AffinePlacements.markings src).all (fun m =>
    let A := AffinePlacements.place m
    !BodyPlacementAudit.expected A || A argumentBody || tests (compileRoot A src)) = true := by decide +kernel

private theorem at_key (marks : BodyPlacementAudit.expected A = true) (body : A argumentBody = false) (b : Bool) :
    fromKey (compileRoot A src) (copiedInner b) = some (tickets b) ∧ onlyGrouped (compileRoot A src) (copiedInner b) = true := by
  let m := (AffinePlacements.appPaths [] src).filter A
  obtain ⟨mem,base⟩ := AffinePlacements.filtered_marking src A
  have at_ (p) (h : p ∈ AffinePlacements.appPaths [] src) : AffinePlacements.place m p = A p := by
    simp [m,AffinePlacements.place,h]
  have e : BodyPlacementAudit.expected (AffinePlacements.place m) = BodyPlacementAudit.expected A := by
    simp only [BodyPlacementAudit.expected,at_ [.arg,.body] (by decide +kernel),at_ BodyPlacementGap.gate (by decide +kernel)]
  have got := List.all_eq_true.mp all_checks m mem
  change (!BodyPlacementAudit.expected (AffinePlacements.place m) || (AffinePlacements.place m argumentBody) || tests (compileRoot (AffinePlacements.place m) src)) = true at got
  change compileRoot (AffinePlacements.place m) src = _ at base
  simp only [e,marks,Bool.not_true,at_ argumentBody (by decide +kernel),body,Bool.false_or,base] at got
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp got b (by cases b <;> simp))
  exact ⟨beq_iff_eq.mp both.1,both.2⟩

private theorem no_row (b : Bool) (go : FiniteSourceHistory.run (FiniteSourceHistory.initial src) ps = some s) :
    GroupedLambdaSockets.locate src s (tickets b) false = none := by
  let good := fun s => (GroupedLambdaSockets.locate src s (tickets b) false).isNone
  have checked : FiniteSourceHistory.check good 9 (FiniteSourceHistory.initial src) = true := by cases b <;> decide +kernel
  exact Option.isNone_iff_eq_none.mp (FiniteSourceHistory.check_sound checked (FiniteSourceHistory.reach_of_run go))

private theorem no_body (id_ : fromKey g k = some (tickets b)) (only_ : onlyGrouped g k = true) :
    ¬ BodyReportExtension.raw src g k ps w := by
  simp only [onlyGrouped,Bool.and_eq_true,Option.isNone_iff_eq_none] at only_
  obtain ⟨⟨⟨⟨⟨⟨ret,native⟩,tree⟩,pin⟩,win⟩,res⟩,eager⟩ := only_
  rintro ((((early|copy)|local_)|residual)|body)
  · change BinderReturnReference.reports src g k ps w at early
    rw [BinderReturnReference.no_return closed (by simp [MultiOwnerBodyReturn.decode,ret])
      (by simp [IdentityCallerWindow.decode,IdentityCallerWindow.ticket,ret])] at early
    rcases early with (direct | trees) | grouped
    · exact BinderSubtreeReference.absent native direct
    · obtain ⟨_,found,_⟩ := (InputGraphSocketBindings.reports_iff closed).mp trees
      simp [tree] at found
    · obtain ⟨_,_,_,found,_,read,_⟩ := (GroupedSocketLamping.reports_iff closed).mp grouped
      cases Option.some.inj (id_.symm.trans found)
      obtain ⟨_,_,_,_,_,go,loc,_⟩ := read false
      simp [no_row b go] at loc
  · exact CopiedReturnCalls.silent (j := false) (Or.inl pin) copy
  · obtain ⟨_,_,_,_,hit,_⟩ := local_; simp [win] at hit
  · obtain ⟨_,_,hit,_⟩ := residual; simp [res] at hit
  · obtain ⟨_,_,_,_,_,hit,_⟩ := body; simp [eager] at hit

theorem copied_ann (marks : BodyPlacementAudit.expected A = true) (body : A argumentBody = false) (b : Bool) :
    Selects meaning src (compileRoot A src) (copiedInner b) d ↔ d = true := by
  obtain ⟨id_,only_⟩ := at_key marks body b
  have pick : BindingChoice.select (rows b) = some true := by cases b <;> decide +kernel
  have wit : Selects reports src (compileRoot A src) (copiedInner b) true :=
    ⟨script,rows b,⟨tickets b,snapshot,id_,SparseGroupedSource.ran,rfl,((BindingChoice.select_eq_some_iff _ _).mp pick).1⟩,pick⟩
  have sparse := (SparseBindingEvidence.ann_iff id_).mpr ⟨wit,fun i j ne z =>
    SparseForkSeparation.no_wire (by cases b <;> cases i <;> cases j <;> first | contradiction | decide +kernel) z⟩
  have prior : Selects SparseReferenceSchedules.meaning src (compileRoot A src) (copiedInner b) true :=
    ReportUnionTrace.ann_iff.mpr (.inr ⟨sparse,fun ⟨_,_,rd,_⟩ => no_body id_ only_ rd⟩)
  have yes : Selects meaning src (compileRoot A src) (copiedInner b) true :=
    (GateReference.old (GateReference.silent _ (by cases b <;> decide +kernel) _)).mpr
      ((OperandReference.old (by cases b <;> decide +kernel)).mpr prior)
  exact ⟨fun h => PositiveReportSupport.consistent raw h yes,fun e => e ▸ yes⟩

/-- Stop at the indicated chronological contact. Every previous fan must
    have a positive witness. The target needs neither an oracle answer
    from the reader nor a report of its own. -/
private theorem expose {D : SourceReportSchedules.Reports} {t : Term} {g : Net Tag}
    {k : Key} {d : Bool} (native : Trace (RefFire o) fs r z) (base : r.initialNet = g)
    (seq : (contacts r.past fs).map entry = prior ++ (some k,d) :: later)
    (allowed : ∀ e ∈ prior, ∃ u, e.1 = some u ∧ Selects D t g u e.2) :
    ∃ xs v p n, Trace (Fires (reader D) t) xs r v ∧ HistoryOracle.LiveFan v p n ∧ key v p n = some k := by
  induction native generalizing prior with
  | nil => simp [contacts] at seq
  | @cons r f v fs z edge tail ih =>
    have before : f.before = r.net := by cases edge; rfl
    have past : v.past = f :: r.past := by cases edge; rfl
    have nextBase := edge.initialNet_eq.trans base
    cases bit : f.action.pairing with
    | none =>
      have seq' : (contacts v.past fs).map entry = prior ++ (some k,d)::later := by simpa only [contacts,bit,Option.map_none,Option.toList_none,
        List.nil_append,← past] using seq
      obtain ⟨xs,v',p,n,path,live,id_⟩ := ih nextBase seq' allowed
      exact ⟨_,v',p,n,.cons (SourceTableSemantics.of_justified edge (fun _ h => by simp [bit] at h)) path,live,id_⟩
    | some b =>
      let here : SourceHistoryJoin.Contact := ⟨r,f.positiveId,f.negativeId,b⟩
      have at_ : entry here :: (contacts v.past fs).map entry = prior ++ (some k,d)::later := by
        simpa [contacts,bit,before,← past,here] using seq
      cases prior with
      | nil =>
        have head : entry here = (some k,d) := (List.cons.inj at_).1
        exact ⟨[],r,_,_,.nil,SourcePrefixReplay.fan_active edge bit,congrArg Prod.fst head⟩
      | cons e es =>
        obtain ⟨eq,rest⟩ := List.cons.inj at_
        obtain ⟨id_,named,yes⟩ := allowed e List.mem_cons_self
        have selected : Justifies (reader D) t r f.positiveId f.negativeId b := by
          rw [SharedInputGraphSpec.named _ ((congrArg Prod.fst eq).trans named),base]
          exact (show b = e.2 from congrArg Prod.snd eq).symm ▸ yes
        have fire := SourceTableSemantics.of_justified edge (fun c h => Option.some.inj (bit.symm.trans h) ▸ selected)
        obtain ⟨xs,v',p,n,path,live,id'⟩ := ih nextBase rest (fun a mem => allowed a (.tail _ mem))
        exact ⟨_,v',p,n,.cons fire path,live,id'⟩

/-- On these eight placements both copied lambda contacts select ANN. The
    first still missing report on the recorded schedule is the positive
    slot-3 COMM output against the function's copied gate front. -/
theorem gap (marks : BodyPlacementAudit.expected A = true) (body : A argumentBody = false) :
    ∃ fs r p n, Trace (Fires (reader meaning) src) fs (refInit A src) r ∧ HistoryOracle.LiveFan r p n ∧
      key r p n = some (copiedGate true) ∧ ∀ d, ¬ Justifies (reader meaning) src r p n d := by
  obtain ⟨z,_,native,_,_,all_,_⟩ := GateOperandPlacements.witness marks
  rw [body] at all_
  let prior : List (Option Key × Bool) := [(some inner,true),(some (copiedInner true),true),
    (some (copiedInner false),true),(some BodyPlacementGap.producer,false)]
  have actual : (contacts (refInit A src).past z.past.reverse).map entry = prior ++
      (some (copiedGate true),true) :: [(some (copiedGate false),true)] := all_
  have permits (e) (mem : e ∈ prior) : ∃ k, e.1 = some k ∧ Selects meaning src (compileRoot A src) k e.2 := by
    simp only [prior,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact ⟨_,rfl,(GateReference.inner_choice marks).mpr rfl⟩
    · exact ⟨_,rfl,(copied_ann marks body true).mpr rfl⟩
    · exact ⟨_,rfl,(copied_ann marks body false).mpr rfl⟩
    · exact ⟨_,rfl,(GateReference.gate marks).mpr rfl⟩
  obtain ⟨fs,r,p,n,path,live,id_⟩ := expose native rfl actual permits
  refine ⟨fs,r,p,n,path,live,id_,fun d => ?_⟩
  rw [SharedInputGraphSpec.named _ id_,DynamicCopyExtension.initial_on_trace path]
  exact fun ⟨ps,w,report,_⟩ => GateFamilyLimits.copied_missing A true ps w report.1

theorem no_halt (marks : BodyPlacementAudit.expected A = true) (body : A argumentBody = false) :
    ¬ ∃ fs z, NativeHaltCriterion.NativeHalt meaning A src fs z := by
  obtain ⟨_,_,_,_,path,live,_,missing⟩ := gap marks body
  exact NativeHaltCriterion.no_halt_of_missing (PositiveReportSupport.consistent raw) closed path live missing

end S8S10.PortOrigin.GateFamilyGap





