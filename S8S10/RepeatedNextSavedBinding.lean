import S8S10.RepeatedNextLexicalRead

namespace S8S10.PortOrigin.RepeatedNextSavedBinding

open Schedule (Trace)
open RepeatedSource (source)
open RepeatedNextPhysicalInterval (Phys locate pairing)
open RepeatedNextPhysicalRead (Continues)
open RepeatedNextOriginTable (Origin rows newbornWire)
open RepeatedNewbornResidualScan (visible candidates)
open ExtendedSourceMachine (Fires Read)
open GroupedReferenceProjection (charge)

/-- Scan a prefix of this source development while the two copied lambdas
    are visible. The source script may continue after they disappear. -/
def Saved (moves : List Source.Addr) (use : Bool) (table : FanJointWitness.Cells) : Prop :=
  ∃ pre rest s, moves = pre ++ rest ∧
    FiniteSourceHistory.run (FiniteSourceHistory.initial source) pre = some s ∧
    visible s = true ∧ IdentityOperandCells.read s (candidates s use) = table

theorem saved_iff (exposes : RepeatedBinderHistory.Exposes moves) :
    Saved moves use table ↔ table = rows (newbornWire use) := by
  constructor
  · rintro ⟨_,_,_,_,ran,seen,rfl⟩
    exact RepeatedNewbornResidualScan.reachable_cells ran seen use
  · rintro rfl
    obtain ⟨pre,rest,s,split,ran,seen,_⟩ := RepeatedNewbornResidualScan.historical_table exposes
    exact ⟨pre,rest,s,split,ran,seen,RepeatedNewbornResidualScan.reachable_cells ran seen use⟩

/-- The two sibling outputs have the same binders on each row but different
    variable occurrences. Complete saved tables identify the generating use
    across two independently chosen source developments. -/
theorem same_output (one : Saved xs left a) (two : Saved ys right b) :
    SourceBindingAgreement.binderTable a = SourceBindingAgreement.binderTable b ∧
      (a = b ↔ left = right) := by
  obtain ⟨_,_,_,_,ran,seen,rfl⟩ := one
  obtain ⟨_,_,_,_,ran',seen',rfl⟩ := two
  rw [RepeatedNewbornResidualScan.reachable_cells ran seen left,
    RepeatedNewbornResidualScan.reachable_cells ran' seen' right]
  constructor
  · funext i j
    by_cases h : i = j <;> simp [SourceBindingAgreement.binderTable,rows,h,newbornWire,
      IdentitySiblingCorrespondence.binders]
  · constructor
    · intro h
      have entry := congrFun (congrFun h false) false
      cases left <;> cases right <;> first | rfl | exact absurd entry (by decide)
    · rintro rfl
      rfl

/-- The log determines the time of the next fan firing. Its actual principals
    determine the source evidence. For a newborn, any exposing source script
    has exactly the observed four-cell table. The reference successor is fixed
    before choosing the next physical prefix (including the empty prefix). -/
theorem crossing (path : Trace Phys cs RepeatedNextPhysicalInterval.start target) (cut : locate cs = some (a,b)) :
    ∃ q h fs r f u xs wire,
      Trace Phys (a.before ++ a.event :: b.before) RepeatedNextPhysicalInterval.start q ∧ Phys q b.event h ∧
      Trace Phys b.after_ h target ∧ Trace (Fires source) fs RepeatedTrace.initial r ∧
      fs.map charge = a.before ++ a.event :: b.before ∧ graphOf (FrontCopyReplay.decode r) = q ∧
      Fires source r f u ∧ b.event = charge f ∧ graphOf (FrontCopyReplay.decode u) = h ∧
      Origin r f.positiveId f.negativeId xs wire ∧ Read source r f.positiveId f.negativeId xs (rows wire) ∧
      (wire false).2 ≠ (wire true).2 ∧
      (∀ use, (SocketCausality.atNode r f.positiveId .dupPos).bind RepeatedNewbornPin.outputUse = some use →
        ∀ moves, RepeatedBinderHistory.Exposes moves → ∀ table, Saved moves use table ↔ table = rows wire) ∧
      (∀ d, PreservesBinding (BindingChoice.binding (rows wire)) d ↔ d = true) ∧
      pairing b.event = some true ∧ Continues u h := by
  obtain ⟨q,h,fs,r,f,u,xs,wire,before,step,post,history,fees,here,edge,cost,there,
    origin,read,apart,pin,only,ann,tail⟩ := RepeatedNextPhysicalRead.certified path cut
  refine ⟨q,h,fs,r,f,u,xs,wire,before,step,post,history,fees,here,edge,cost,there,
    origin,read,apart,?_,only,ann,tail⟩
  intro use found moves seen table
  rw [funext (pin use found)]
  exact saved_iff seen

end S8S10.PortOrigin.RepeatedNextSavedBinding
