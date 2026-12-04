import S8S10.SparseGroupedReplay
import S8S10.GateBaseCuts

namespace S8S10.PortOrigin.GeneralPortBaseSafety

open PositiveReportSupport (OffDiagonal)
open ProducerBindingTransport (Key)
open SparseForkSeparation (separated)
open Development (Mark)
open GroupedLambdaSockets (Sockets)
open FiniteSourceHistory (initial run)

def separatedArms (t : Term) (q : Sockets) := separated t q false true && separated t q true false

private theorem grouped_off (test : separatedArms t q = true) (ne : i ≠ j) : separated t q i j = true := by
  have h := Bool.and_eq_true_iff.mp test
  cases i <;> cases j <;> first | contradiction | exact h.1 | exact h.2

/-- A full dynamic binder and the owner of a lambda body enclosing the same
    variable have comparable scope paths. Reject only incomparable paths. -/
def apart (p n : Bool → Mark) := [false,true].all fun i =>
  !(MarkedScopeOrder.path (p i)).isPrefixOf (MarkedScopeOrder.path (n (!i))) &&
  !(MarkedScopeOrder.path (n (!i))).isPrefixOf (MarkedScopeOrder.path (p i))

theorem excludes (legal : run (initial t) xs = some u) (ok : apart p n = true) (ne : i ≠ j) :
    ¬ BindingChoice.binding (GroupedResidualSource.cells u p n) i j := by
  intro hit
  have cmp := GroupedResidualSource.comparable legal hit
  have diff : j = !i := by cases i <;> cases j <;> simp_all
  subst j
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (by cases i <;> simp))
  rcases cmp with l | r
  · simpa [List.isPrefixOf_iff_prefix.mpr l] using both.1
  · simpa [List.isPrefixOf_iff_prefix.mpr r] using both.2

/-- Non-applicable readers contribute no rows. Every surviving scoped
    grouped row is a real sparse wire, and each residual/body row must pass
    a full-mark scope test. These tests depend only on the decoded input. -/
def checked (t : Term) (g : Net Tag) (k : Key) :=
  (MultiOwnerBodyReturn.fromKey t g k).isNone && (NativeBinderSocketRead.decode t g k).isNone &&
  (InputGraphSocketBindings.exposure t g k).isNone && (DynamicCopySockets.pin g k.1 false).isNone &&
  (LampingBinderCut.window g k).isNone && (GroupedLambdaSockets.fromKey g k).all (separatedArms t) &&
  (GroupedResidualPins.decode g k).all (fun q => apart q.positive.get q.negative.get) &&
  (EagerBodyPins.decode g k).all (fun q => apart q.owner.get q.body.get)

theorem no_old_cross (ct : t.Closed) (test : checked t g k = true) : ¬ OffDiagonal SparseReferenceSchedules.raw t g k := by
  simp only [checked,Bool.and_eq_true,Option.isNone_iff_eq_none] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨ret,native⟩,tree⟩,pin⟩,win⟩,groups⟩,res⟩,eg⟩ := test
  rintro ⟨ps,w,((((early|copied)|local_)|later)|body)|sp,i,j,ne,yes⟩
  · change BinderReturnReference.reports t g k ps w at early
    rw [BinderReturnReference.no_return ct (by simp [MultiOwnerBodyReturn.decode,ret])
      (by simp [IdentityCallerWindow.decode,IdentityCallerWindow.ticket,ret])] at early
    rcases early with (direct|graph)|grouped
    · exact BinderSubtreeReference.absent native direct
    · obtain ⟨_,found,_⟩ := (InputGraphSocketBindings.reports_iff ct).mp graph
      simp [tree] at found
    · obtain ⟨q,_,_,id_,_,seen,rfl⟩ := (GroupedSocketLamping.reports_iff ct).mp grouped
      obtain ⟨_,_,_,_,_,ran,located,got⟩ := seen i
      obtain ⟨_,wire⟩ := (FirstForkCertificate.cell_iff located got).mp yes
      have sep := grouped_off (by simpa only [id_,Option.all_some] using groups) ne
      exact SparseForkSeparation.no_wire sep _ ⟨_,_,ran,SparseGroupedReplay.scoped_wire ran wire⟩
  · exact CopiedReturnCalls.silent (j := false) (Or.inl pin) copied
  · obtain ⟨_,_,_,_,found,_⟩ := local_; simp [win] at found
  · obtain ⟨q,_,found,ran,rfl,_⟩ := later
    exact excludes ran (by simpa only [found,Option.all_some] using res) ne yes
  · obtain ⟨q,pre,suf,s,u,found,_,head,tail,rfl,_⟩ := body
    have finish : run (initial t) (pre++suf) = some u := by simp [FiniteSourceHistory.run_append,head,tail]
    exact excludes finish (by simpa only [found,Option.all_some] using eg) ne (EagerBodySources.subset yes)
  · cases found : GroupedLambdaSockets.fromKey g k with
    | none => exact SparseBindingEvidence.no_decode found sp
    | some q =>
      obtain ⟨r,c,neq,z,wire⟩ := (SparseBindingEvidence.off_iff found).mp ⟨ps,w,sp,i,j,ne,yes⟩
      exact SparseForkSeparation.no_wire (grouped_off (by simpa only [found,Option.all_some] using groups) neq) z wire

end S8S10.PortOrigin.GeneralPortBaseSafety
