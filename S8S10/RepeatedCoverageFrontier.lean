import S8S10.ForkChainSpec
import S8S10.RepeatedFullRuns
import S8S10.RepeatedGridReplay
import S8S10.ReferenceDriverAdequacy

namespace S8S10.PortOrigin.RepeatedCoverageFrontier

open Schedule (Steps Trace Terminal MaximalRun)
open RepeatedInterleavings (PrefixOrder orders script)
open HistoryOracle.RepeatedFullRuns (Final normalForm)
open FrontCopyFanHistory (compareRequests)

theorem closed : RepeatedSource.source.Closed :=
  (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)

/-- Every fan firing requires a successful combined source query for every
    legal observation provider. The physical request comparison supplies a
    second, independently executable realization of the same native frame. -/
structure Checked (r : RefState) (f : Frame) (u : RefState) : Prop where
  native : RefFire compareRequests r f u
  source : ∀ (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) bit,
    f.action.pairing = some bit → ForkChainSpec.query provide r f.positiveId f.negativeId = some bit

theorem Checked.replay (step : Checked r f u) (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (fallback : Oracle) : RefFire (ForkChainSpec.oracle provide fallback) r f u := by
  obtain ⟨edge, source⟩ := step
  cases edge with
  | @fire i j a b rhs pair rule =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan
      have hit := source provide (compareRequests r i j) rfl
      change ForkChainSpec.query provide r i j = some _ at hit
      have same : ForkChainSpec.oracle provide fallback r i j = compareRequests r i j := by
        simp [ForkChainSpec.oracle,hit]
      simpa only [frameOf,same] using (RefFire.fire (oracle := ForkChainSpec.oracle provide fallback)
        pair (same.symm ▸ rule))
    · exact FixedReference.switch_nonfan (.fire pair rule) (by simp [frameOf, actionOf, fan]) _

private theorem transfer (pre : Steps (RefStep compareRequests) k RepeatedTrace.initial r)
    (verified : HistoryOracle.VerifiedFire r f u) : Checked r f u := by
  have native := OracleTransport.fire (verified.replay compareRequests) compareRequests
    (fun i j _ => (RepeatedGridReplay.agrees .frontCopy HistoryOracle.witness
      (A := RepeatedTrace.placement) (t := RepeatedSource.source) pre i j).symm)
  refine ⟨native, fun provide bit paired => ?_⟩
  have registered := (HistoryOracle.query_iff pre).mp (verified.2 bit paired)
  exact (ForkChainSpec.query_iff provide closed pre).mpr (.inl (.inl (.inl registered)))

private theorem full_trace (pre : Steps (RefStep compareRequests) k RepeatedTrace.initial r)
    (trace : Trace HistoryOracle.VerifiedFire fs r u) : Trace Checked fs r u := by
  induction trace generalizing k with
  | nil => exact .nil
  | cons head _ ih =>
    have one := transfer pre head
    exact .cons one (ih (pre.snoc ⟨_,one.native⟩))

private def address (f : Frame) := (f.positiveId, f.negativeId)

private theorem addresses (path : Trace HistoryOracle.VerifiedReplay.AtAddress sites r s) :
    ∃ fs, Trace HistoryOracle.VerifiedFire fs r s ∧ fs.map address = sites := by
  induction path with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons head _ ih =>
    obtain ⟨f,step,atSite⟩ := head
    obtain ⟨fs,tail,eq⟩ := ih
    exact ⟨f :: fs,.cons step tail,by simp [address,atSite,eq]⟩

/-- Four orders for the initial calls/copies and twenty interleavings of
    their descendants. Each full trace retains the prescribed physical
    addresses for its 23-step prefix and the next two call meetings. -/
theorem complete (order : PrefixOrder) (word : List Bool) (member : word ∈ orders) :
    ∃ fs r, Trace Checked fs RepeatedTrace.initial r ∧ fs.length = 39 ∧
      (fs.map (fun f => (f.positiveId, f.negativeId))).take 25 =
        script order word ++ [HistoryOracle.RepeatedFullRuns.pair order word false,
          HistoryOracle.RepeatedFullRuns.pair order word true] ∧ Final r := by
  obtain ⟨s, l, b, r, introPath, len, ⟨f,hf,fa,_⟩, ⟨g,hg,ga,_⟩, rest, done⟩ :=
    (HistoryOracle.RepeatedFullRuns.all_orders order word member).path
  obtain ⟨xs,first,original⟩ := addresses introPath
  obtain ⟨ys,last,size⟩ := rest.labels
  have run := first.append (.cons hf (.cons hg last))
  have start : Steps (RefStep compareRequests) 0 RepeatedTrace.initial RepeatedTrace.initial := .nil
  have leftLen := congrArg List.length original
  simp only [List.length_map, len] at leftLen
  refine ⟨_, r, full_trace start run, by simp [leftLen,size], ?_, done⟩
  change ((xs ++ f :: g :: ys).map address).take 25 = _
  rw [List.map_append, original]
  simp [List.take_append, len, address, fa, ga]
  apply List.take_of_length_le
  omega

theorem native_trace (path : Trace Checked fs r u) : Trace (RefFire compareRequests) fs r u := by
  induction path with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.native ih

theorem source_trace (path : Trace Checked fs r u)
    (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (fallback : Oracle) :
    Trace (RefFire (ForkChainSpec.oracle provide fallback)) fs r u := by
  induction path with
  | nil => exact .nil
  | cons e _ ih => exact .cons (e.replay provide fallback) ih

abbrev machineStart := start FrontCopyMachine.implementation RepeatedTrace.placement RepeatedSource.source closed

/-- Realize the checked frames as actual FrontCopy firings with their exact
    charges and reconstructed endpoint, starting at the compiled physical net. -/
theorem physical_trace (path : Trace Checked fs RepeatedTrace.initial r) :
    ∃ g, Trace (LiveFire FrontCopyMachine.implementation) (fs.map GroupedReferenceProjection.charge)
      machineStart g ∧ graphOf (FrontCopyReplay.decode r) = g.val := by
  have go {s u xs} (run : Trace Checked xs s u) {k}
      (pre : Steps (RefStep compareRequests) k RepeatedTrace.initial s)
      (g : Live FrontCopyMachine.implementation) (rep : graphOf (FrontCopyReplay.decode s) = g.val) :
      ∃ h, Trace (LiveFire FrontCopyMachine.implementation) (xs.map GroupedReferenceProjection.charge) g h ∧
        graphOf (FrontCopyReplay.decode u) = h.val := by
    induction run generalizing k g with
    | nil => exact ⟨g,.nil,rep⟩
    | cons e _ ih =>
      have native := (FrontCopyFanRefinement.fire_iff closed pre).mp e.native
      have raw := FrontCopyReplay.native_step native (FrontCopyAvailability.enabled_total g _ rep)
      obtain ⟨h,target,edge⟩ := live_admits (B := FrontCopyMachine.implementation) (s := g) (rep ▸ raw)
      obtain ⟨v,tail,last⟩ := ih (pre.snoc ⟨_,e.native⟩) h target.symm
      exact ⟨v,.cons edge tail,last⟩
  exact go path (.nil (s := RepeatedTrace.initial)) machineStart
    (congrArg graphOf (FrontCopyReplay.decode_initial RepeatedTrace.placement closed))

/-- The physical diamond extends terminal readback and exact length to all
    maximal schedules of the repeated input, including those outside the
    finite family carrying explicit source certificates. -/
theorem all_maximal : ∃ h, Steps (RunStep FrontCopyMachine.implementation) 39 machineStart h ∧
    Terminal (RunStep FrontCopyMachine.implementation) h ∧ RetainedRoot.physical h.val normalForm ∧
    (∀ outcome, MaximalRun (RunStep FrontCopyMachine.implementation) machineStart outcome →
      outcome = some (39,h)) ∧
    (∀ cs g, Trace (LiveFire FrontCopyMachine.implementation) cs machineStart g →
      Terminal (RunStep FrontCopyMachine.implementation) g →
      Cost.work (managerCount (FrontCopyMachine.implementation.initial RepeatedTrace.placement RepeatedSource.source)) cs = 39) := by
  obtain ⟨fs,r,run,size,_,final⟩ := complete ⟨false,false⟩ [false,false,false,true,true,true]
    (RepeatedInterleavings.mem_orders _ |>.mpr (by decide))
  have native := (native_trace run).steps
  rw [size] at native
  have halted := (ref_terminal_iff compareRequests r).mpr final.1
  have root := (Readback.graphRoot_spec (graphOf r.net) normalForm).mp final.2.1
  have observed : FrontCopyTerminal.fanObservation.denotes r normalForm := by
    simp [FrontCopyTerminal.fanObservation, RetainedRoot.atRoot, root]
  let sim := FrontCopyFanRefinement.refinement
  have visible : ∀ {g h : Live FrontCopyMachine.implementation} {c},
      LiveFire FrontCopyMachine.implementation g c h → c.commit.isSome := fun e => FrontCopyMachine.commit_visible e
  obtain ⟨h,path,related⟩ := sim.replay_length visible (sim.initial _ _ closed) native
  have terminal := sim.coupled_halt visible related halted
  exact ⟨h,path,terminal,(sim.observe related terminal _).2 observed,
    fun _ => Schedule.maximalOutcome sim.diamond path terminal,
    fun _ _ tr stop => FrontCopyFanRefinement.work_eq_reference closed native halted tr stop⟩

/-- Every halted candidate history on this input, including histories outside
    the enumerated orders, has the same ambient source observation. -/
theorem terminal_read (path : Steps (RefStep compareRequests) k RepeatedTrace.initial r)
    (stop : Terminal (RefStep compareRequests) r) :
    k = 39 ∧ ∀ v, AmbientCopySpec.reference.denotes r v ↔ normalForm = v := by
  obtain ⟨fs,s,checked,size,_,final⟩ := complete ⟨false,false⟩ [false,false,false,true,true,true]
    (RepeatedInterleavings.mem_orders _ |>.mpr (by decide))
  have first := (native_trace checked).steps
  rw [size] at first
  have firstStop := (ref_terminal_iff compareRequests s).mpr final.1
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  have visible : ∀ {g h : Live FrontCopyMachine.implementation} {c},
      LiveFire FrontCopyMachine.implementation g c h → c.commit.isSome := fun e => FrontCopyMachine.commit_visible e
  have init := sim.initial RepeatedTrace.placement RepeatedSource.source closed
  obtain ⟨h,tr,rel⟩ := sim.replay_length visible init first
  obtain ⟨g,tr',rel'⟩ := sim.replay_length visible init path
  have hstop := sim.coupled_halt visible rel firstStop
  have gstop := sim.coupled_halt visible rel' stop
  obtain ⟨rfl, length⟩ := (Schedule.randomDescent sim.diamond tr hstop).1 tr' gstop
  exact ⟨length, fun v => (sim.observe rel' gstop v).symm.trans
    ((sim.observe rel hstop v).trans (AmbientCopySpec.of_ordinary final.2.1))⟩

theorem driver_sound (found : ReferenceDriver.finish? compareRequests k RepeatedTrace.initial = some r) :
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta RepeatedSource.source = Quot.mk Term.Beta v := by
  obtain ⟨⟨_, _, path⟩, stop⟩ := ReferenceDriver.sound found
  exact ⟨normalForm,((terminal_read path stop).2 _).mpr rfl,
    (Term.churchRosser ..).mpr ⟨_,HistoryOracle.RepeatedFullRuns.source_normal.1,.refl _⟩⟩

end S8S10.PortOrigin.RepeatedCoverageFrontier
