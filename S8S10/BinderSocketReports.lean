import S8S10.NativeBinderSocketRead

namespace S8S10.PortOrigin.BinderSocketReports

open Source (Addr)
open SourceReportSchedules (Reports reader)
open FanJointWitness (Cells)
open ProducerBindingTransport (Key)
open FiniteSourceHistory (initial run)
open DescendantWindowSpec (add)

inductive Method where
  | sockets | cut | interval | child
  deriving DecidableEq

def decoder : Bool → FamilyWitnessReference.Decoder
  | false => FrozenSocketOrigins.pins
  | true => IntervalSocketResiduals.decode

/-- Four independently checkable sources of evidence. Reading a native
    binder socket requires actual lexical binding in a legal snapshot.
    Windows allow a negative splitter to span more than one substitution. -/
def source : Reports := add NativeBinderSocketRead.source (add (InputGraphCopyWindows.source (decoder false))
  (add (InputGraphCopyWindows.source (decoder true)) CopiedFanWindow.reports))

def computed : Reports := add NativeBinderSocketRead.computed (add (InputGraphCopyWindows.computed (decoder false))
  (add (InputGraphCopyWindows.computed (decoder true)) CopiedFanInputRead.fromInput))

theorem reports_iff (ct : t.Closed) : computed t g k xs w ↔ source t g k xs w := by
  simp only [computed,source,add,NativeBinderSocketRead.reports_iff ct,InputGraphCopyWindows.reports_iff ct,
    CopiedFanInputRead.graph_iff ct]

def inspectCut (d : FamilyWitnessReference.Decoder) (t : Term) (g : Net Tag) (k : Key) (pre : List Addr) (cut : Addr) := do
  let p ← d t g k
  if SourceSocketPins.check t p pre cut then return p.cells else none

private theorem cut_ok (h : inspectCut d t g k pre cut = some w) :
    InputGraphCopyWindows.source d t g k (pre ++ [cut]) w := by
  obtain ⟨p,hit,found⟩ := Option.bind_eq_some_iff.mp h
  split at found <;> try contradiction
  cases Option.some.inj found
  exact ⟨_,hit,SourceSocketPins.witnessed (by assumption)⟩

def test (t : Term) (g : Net Tag) (k : Key) (pre : List Addr) (cut : Addr) : Method → Option Cells
  | .cut => inspectCut (decoder false) t g k pre cut
  | .interval => inspectCut (decoder true) t g k pre cut
  | .sockets => do
    let a ← NativeBinderSocketRead.decode t g k
    let s ← run (initial t) (pre ++ [cut])
    NativeBinderSocketRead.observe a s (VariablePortReference.owner s)
  | .child => do
    let (p,b) ← CopiedFanReports.site g k
    let s ← run (initial t) (pre ++ [cut])
    if CopiedFanWindow.covers g p b s then return CommForkReport.table g k s else none

theorem sound (h : test t g k pre cut way = some w) : source t g k (pre ++ [cut]) w := by
  cases way with
  | cut => exact Or.inr (Or.inl (cut_ok h))
  | interval => exact Or.inr (Or.inr (Or.inl (cut_ok h)))
  | sockets =>
    obtain ⟨a,hit,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,ran,obs⟩ := Option.bind_eq_some_iff.mp rest
    exact Or.inl ⟨_,_,hit,ran,obs⟩
  | child =>
    obtain ⟨⟨p,b⟩,hit,more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,ran,obs⟩ := Option.bind_eq_some_iff.mp more
    split at obs <;> try contradiction
    exact Or.inr (Or.inr (Or.inr ⟨p,b,s,hit,⟨_,[],s,by simp,ran,rfl,by assumption⟩,(Option.some.inj obs).symm⟩))

/-- The certificate search can be restricted arbitrarily. The relation
    used in the specification still ranges over all finite source scripts. -/
def search (t : Term) (g : Net Tag) (k : Key) (tries : List (List Addr × Addr × Method)) :=
  tries.findSome? fun (pre,cut,way) => (test t g k pre cut way).map (pre ++ [cut],·)

theorem certifies (found : search t g k tries = some (xs,w)) : source t g k xs w := by
  obtain ⟨⟨pre,cut,way⟩,_,hit⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨q,checked,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact sound checked

def equal (a b : Cells) := [false,true].all fun i => [false,true].all fun j => a i j == b i j

theorem equal_iff : equal a b = true ↔ a = b := by
  constructor
  · intro ok
    funext i j
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ok i (by cases i <;> simp)) j (by cases j <;> simp))
  · rintro rfl; simp [equal]

theorem acceptance_iff (other : Reports) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    let D := add computed other
    let S := add source other
    (∃ o, ReachableSourceReference.Represents (reader D) ReachableSourceReference.closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader D)) o B I phys F obs) ↔
      ReportReferenceCriteria.Checks S obs ∧ PhysicalAddressReadback.Structural (SourceReportSchedules.completion S) B I ∧
      ReportBookkeepingProblem.Measured S B phys F := by
  dsimp only
  apply Iff.trans _ (ReportBookkeepingProblem.specification_iff _ obs B I phys F)
  apply exists_congr
  intro o
  have eq {t : Term} (ct : t.Closed) : reader (add computed other) t = reader (add source other) t := by
    funext r p n xs w
    simp only [reader,add,reports_iff ct]
  exact ⟨LampingCheckpointWires.transfer_closed (fun ct => eq ct),LampingCheckpointWires.transfer_closed (fun ct => (eq ct).symm)⟩

end S8S10.PortOrigin.BinderSocketReports
