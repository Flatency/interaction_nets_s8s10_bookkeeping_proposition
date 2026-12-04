import S8S10.CopiedForkAgreement

namespace S8S10.PortOrigin.CopiedForkLastBranchCollision

open ReplicaCopiedForkWindow (WithCopied)
open LocalFanPatch (lastBranch)
open SourceDecisionView (Inputs Site Collision)
open Schedule (Trace)
open GroupedReferenceProjection (charge)
open LastCopyCollision (Meeting)
open ReplicaEagerFrontier (stop)
open GroupedOperandExample (source closed)

private def old_read (read : SourceBindingAgreement.Read t r p n xs rows) :
    WithCopied t r p n xs rows := .inl (.inl (.inl (.inl (.inl (.inl read)))))

/-- Each site is reached by source-certified firings, both with all LAPP.
    The inputs can be restricted to just these two programs. -/
def programs : Inputs := fun A t => A = allLAPP ∧ (t = LastCopyCollision.source ∨ t = source)

private def annSite : Site WithCopied programs :=
  ⟨allLAPP,LastCopyCollision.source,⟨rfl,.inl rfl⟩,_,Meeting.operand.net,Meeting.operand.p,Meeting.operand.n,
    SourceTableSemantics.mono_trace (P := SourceBindingAgreement.Read) (Q := WithCopied)
      old_read (LastCopyCollision.strict .operand),LastCopyCollision.live .operand⟩

private def commSite : Site WithCopied programs :=
  ⟨allLAPP,source,⟨rfl,.inr rfl⟩,_,stop,40,36,
    SourceTableSemantics.mono_trace (P := ReplicaEagerMachine.Read) (Q := WithCopied)
      Or.inl ReplicaEagerFrontier.before_gap,ReplicaEagerFrontier.live⟩

def record : LastBranchDecision.Request := ⟨[.arg,.body,.arg],false⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem records :
    LocalFanPatch.view lastBranch Meeting.operand.net Meeting.operand.p Meeting.operand.n = (some record,some record) ∧
    LocalFanPatch.view lastBranch stop 40 36 = (some record,some record) := by
  simp only [LocalFanPatch.view,LocalFanPatch.lastBranch_records]
  decide +kernel

def collision : Collision WithCopied programs (LocalFanPatch.view lastBranch) where
  ann := annSite
  comm := commSite
  same := by
    unfold SourceDecisionView.Site.key
    simpa only [annSite,commSite] using records.1.trans records.2.symm
  annWindow := by
    obtain ⟨rows,read,pick⟩ := LastCopyCollision.window .operand
    exact ⟨[[]],rows,old_read read,pick⟩
  commWindow := by
    have src := RefState.source_of_steps closed <| ((SourceTableSemantics.explained_iff
      ReplicaEagerMachine.compatible closed (.nil (s := refInit allLAPP source))).mp ReplicaEagerFrontier.before_gap).1.steps
    obtain ⟨xs,read⟩ := ReplicaCopiedForkWindow.of_report src ReplicaEagerFrontier.live
      ReplicaCopiedForkWindow.observed (fun _ _ => rfl)
    exact ⟨xs,_,Or.inr read,ReplicaCopiedForkWindow.choose⟩

theorem no_decision (choose : Option LastBranchDecision.Request × Option LastBranchDecision.Request → Bool) :
    ¬ SourceDecisionView.Exact WithCopied programs (LocalFanPatch.view lastBranch) choose :=
  collision.no_exact choose

/-- The concrete one-bit machine really executes the twenty-step prefix.
    At its physical successor the selected waiting pair fires ANN. -/
theorem physical_mismatch :
    let K := lastBranch
    let g := graphOf (LocalFanPatch.decode K stop)
    Trace (Fire (LocalFanPatch.machine K)) (stop.past.reverse.map charge)
      (graphOf ((LocalFanPatch.implementation K).initial allLAPP source)) g ∧
    (∃ h, Fire (LocalFanPatch.machine K) g ⟨some (actionOf .dupPos .dupNeg true),0⟩ h) ∧
    SourceTableReference.answer WithCopied stop 40 36 = some false := by
  have native := ((SourceTableSemantics.explained_iff ReplicaEagerMachine.compatible closed
    (.nil (s := refInit allLAPP source))).mp ReplicaEagerFrontier.before_gap).1
  let q : SourcePrefixReplay.Lookup := fun r p n => some (LastBranchDecision.oracle r p n)
  have accepts : SourcePrefixReplay.accepts q [] stop.past.reverse = true := by decide +kernel
  have run : Trace (RefFire (LocalFanPatch.oracle lastBranch)) stop.past.reverse (refInit allLAPP source) stop := by
    rw [LocalFanPatch.lastBranch_oracle]
    exact (SourcePrefixReplay.accepts_iff native).mp accepts LastBranchDecision.oracle
  have wrong : LocalFanPatch.oracle lastBranch stop 40 36 = true :=
    congrArg (LocalFanPatch.decision lastBranch) records.2
  let m : PortOrigin.Trace.Move := ⟨40,36,.dupPos,.dupNeg⟩
  have edge := NativeCoverageTree.next_fire (o := LocalFanPatch.oracle lastBranch) (m := m)
    ((First.mem_moves ..).mpr ReplicaEagerFrontier.live)
  refine ⟨?_,⟨graphOf (LocalFanPatch.decode lastBranch (NativeCoverageTree.next (LocalFanPatch.oracle lastBranch) stop m)),?_⟩,
    (SourceTableReference.reachable_answer CopiedForkAgreement.union_compatible closed native.steps).mpr
    collision.commWindow⟩
  · rw [← LocalFanPatch.init_eq lastBranch closed]
    exact LocalFanPatch.native_trace lastBranch run
  · simpa only [m,charge,frameOf,wrong] using LocalFanPatch.native_step lastBranch edge

end S8S10.PortOrigin.CopiedForkLastBranchCollision
