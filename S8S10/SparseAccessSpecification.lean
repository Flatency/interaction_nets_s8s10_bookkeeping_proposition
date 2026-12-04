import S8S10.AddressWireTransport
import S8S10.SparseBindingEvidence
import S8S10.BodyReferencePresentation

namespace S8S10.PortOrigin.SparseAccessSpecification

open Development (Mark Marked)
open Source (Addr binderAt)
open GroupedLambdaSockets (Shell Sockets fromKey)
open SparseGroupedSource (wires observe candidates exposed reports)
open SparseBindingEvidence (positive single allRows)
open LampingCheckpointWires (inputWire seed after)
open AddressWireTransport (atAddress)
open FiniteSourceHistory (run initial)
open SourceReportSchedules (Reports reader)
open PositiveReportSupport (confirmed)
open DescendantWindowSpec (add)

/-- Supply the wire predicate separately from ticket enumeration.
    The reader preserves the order of the leaves and all multiplicities. -/
noncomputable def readWires (access : Addr → Addr → Prop) (t : Term) (s : Marked) (k : Sockets) (i j : Bool) :
    List SparseGroupedSource.Wire := by
  classical
  exact (candidates t s (k.positive.get i)).flatMap fun p =>
    (candidates t s (k.negative.get j)).flatMap fun n =>
      (LambdaSocketRows.leaves (n.1 ++ [.body]) n.2.2).filterMap fun (v,x) =>
        if access v p.1 then some (x,p.2.1) else none

theorem wires_eq (law : ∀ v a, access v a ↔ binderAt s.erase v = some a) :
    readWires access t s k i j = wires t s k i j := by
  classical
  unfold readWires wires
  have head (p : Shell) : (fun n : Shell => (LambdaSocketRows.leaves (n.1 ++ [.body]) n.2.2).filterMap (fun (v,x) => if access v p.1 then some (x,p.2.1) else none)) = SparseGroupedSource.between s p := by
    funext n; simp only [SparseGroupedSource.between,law,beq_iff_eq]
  simp only [head]

abbrev inputAccess (t : Term) (ps : List Addr) (s : Marked) :=
  atAddress s (after (inputWire t) (initial t) ps)

noncomputable def fullView (access : Addr → Addr → Prop) (t : Term) (s : Marked) (k : Sockets) : FanJointWitness.Cells :=
  fun i j => if exposed t s (k.positive.get i) && exposed t s (k.negative.get j)
    then some (readWires access t s k i j) else none

theorem view_eq (law : ∀ v a, access v a ↔ binderAt s.erase v = some a) :
    fullView access t s k = SparseGroupedSource.observe t s k := by
  funext i j; simp only [fullView,SparseGroupedSource.observe,wires_eq law]

def graphFull : Reports := fun t net id ps w =>
  ∃ k s, fromKey net id = some k ∧ run (initial t) ps = some s ∧
    w = fullView (inputAccess t ps s) t s k ∧ ∀ i j, (w i j).isSome = true

def graphPositive : Reports := fun t net id ps w =>
  ∃ k s i j, fromKey net id = some k ∧ run (initial t) ps = some s ∧
    (readWires (inputAccess t ps s) t s k i j).isEmpty = false ∧
    w = single i j (readWires (inputAccess t ps s) t s k i j)

theorem full_iff (ct : t.Closed) : graphFull t net k ps w ↔ reports t net k ps w := by
  unfold graphFull reports
  apply exists_congr; intro tickets; apply exists_congr; intro s
  apply and_congr_right; intro _; apply and_congr_right; intro ran
  rw [view_eq (fun v a => AddressWireTransport.input ct ran)]

theorem positive_iff (ct : t.Closed) : graphPositive t net k ps w ↔ positive t net k ps w := by
  unfold graphPositive positive
  apply exists_congr; intro tickets; apply exists_congr; intro s; apply exists_congr; intro i; apply exists_congr; intro j
  apply and_congr_right; intro _; apply and_congr_right; intro ran
  rw [wires_eq (fun v a => AddressWireTransport.input ct ran)]

abbrev graphRaw := add BodyReferencePresentation.graphRaw (add graphFull graphPositive)
abbrev sourceRaw := add BodyReportExtension.raw allRows

theorem raw_eq (ct : t.Closed) : graphRaw t net k ps w ↔ sourceRaw t net k ps w :=
  or_congr (BodyReferencePresentation.graph_raw ct) (or_congr (full_iff ct) (positive_iff ct))

theorem confirmed_eq (ct : t.Closed) : confirmed graphRaw t net k ps w ↔ confirmed sourceRaw t net k ps w :=
  ConfirmedLampingSpec.confirmed_congr (fun _ _ => raw_eq ct)

theorem same_readers (ct : t.Closed) : reader (confirmed graphRaw) t = reader (confirmed sourceRaw) t := by
  funext r p n ps w; simp only [reader,confirmed_eq ct]

theorem reference (obs : ReferenceObservation) :
    NativeHaltCriterion.Operational (confirmed graphRaw) obs ↔ NativeHaltCriterion.Operational (confirmed sourceRaw) obs := by
  rw [← NativeHaltCriterion.reference_iff,← NativeHaltCriterion.reference_iff]
  exact ⟨fun ⟨o,h⟩ => ⟨o,ConfirmedLampingSpec.reference_transfer (fun c => same_readers c) h⟩,
    fun ⟨o,h⟩ => ⟨o,ConfirmedLampingSpec.reference_transfer (fun c => (same_readers c).symm) h⟩⟩

theorem implementation (o : Oracle) (obs : ReferenceObservation) (B : Implementation L M)
    (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (ReachableSourceReference.Represents (reader (confirmed graphRaw)) ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader (confirmed graphRaw))) o B I phys F obs) ↔
    (ReachableSourceReference.Represents (reader (confirmed sourceRaw)) ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader (confirmed sourceRaw))) o B I phys F obs) :=
  ⟨LampingCheckpointWires.transfer_closed (fun c => same_readers c),
    LampingCheckpointWires.transfer_closed (fun c => (same_readers c).symm)⟩

open LampingProjection (AccessBinds encode)
open Lamping.AG (GraphTrace ActualNet Boundary)
open Lamping.Lambda.Labelled (initLabels)

theorem projected (ct : t.Closed) {g : ActualNet (Boundary (initLabels (encode t)).erase)}
    (pre : GraphTrace (ActualNet.initial _) g schemas) :
    ∃ ps s, run (initial t) ps = some s ∧ ∀ {h ss}, GraphTrace g h ss → LampingAdministrativeBindings.Administrative ss →
    ∀ {ds u}, run s ds = some u → ∀ k,
      let a := atAddress u (after (seed s (AccessBinds h.net (.inl ()))) s ds)
      fullView a t u k = SparseGroupedSource.observe t u k ∧ ∀ i j, readWires a t u k i j = wires t u k i j := by
  obtain ⟨ps,s,ran,stable⟩ := AddressWireTransport.projected ct pre
  refine ⟨ps,s,ran,?_⟩
  intro h ss tail aux ds u rest k
  exact ⟨view_eq (stable tail aux rest),fun _ _ => wires_eq (stable tail aux rest)⟩

end S8S10.PortOrigin.SparseAccessSpecification
