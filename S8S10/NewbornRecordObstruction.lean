import S8S10.RepeatedNextPhysicalChoices
import S8S10.RepeatedLocalFanKey

namespace S8S10.PortOrigin.NewbornRecordObstruction

open SecondMeetingBinding (Site)
open RepeatedNewbornObservation (sourceSite source_cells)
open RepeatedNextOriginTable (rows newbornWire)
open FirstCommSeed (raw)

/-- Read the two actual resident node labels at one of the waiting pairs
    in the same physical graph after the first COMM. -/
def inputs (use : Bool) :=
  let site := Site.grid use
  ((raw false).nodes.lookup (site.pos false),(raw false).nodes.lookup (site.neg false))

def lexical (use : Bool) : FanJointWitness.Cells :=
  (sourceSite use).cell (FiniteSourceHistory.initial RepeatedSource.source)

set_option maxRecDepth 100000 in
theorem identical : inputs false = inputs true := by decide +kernel

theorem source_rows (use : Bool) : lexical use = rows (newbornWire use) := by
  funext i j
  rw [lexical,source_cells]
  cases use <;> cases i <;> cases j <;> rfl

theorem distinct : lexical false ≠ lexical true := by
  intro equal
  have same := congrFun (congrFun equal false) false
  rw [source_rows,source_rows] at same
  change some [newbornWire false false] = some [newbornWire true false] at same
  simp only [Option.some.injEq,List.cons.injEq,and_true] at same
  exact RepeatedLocalFanKey.newborn_collision.2.2.2.2 (congrArg Prod.fst same.symm)

/-- Any extra local information sufficient to recover the *whole* source
    table must take at least two distinct values on these two redexes. -/
theorem must_distinguish {Extra : Type} (extra : Bool → Extra)
    (read : (Option GroupedRequestMachine.Node × Option GroupedRequestMachine.Node) → Extra → FanJointWitness.Cells)
    (works : ∀ use, read (inputs use) (extra use) = lexical use) : extra false ≠ extra true := by
  intro equal
  apply distinct
  rw [← works false,← works true,identical,equal]

theorem no_record_reader : ¬ ∃ read : (Option GroupedRequestMachine.Node × Option GroupedRequestMachine.Node) → FanJointWitness.Cells,
    ∀ use, read (inputs use) = lexical use := by
  rintro ⟨read,works⟩
  exact must_distinguish (fun _ => ()) (fun pair _ => read pair) works rfl

/-- Both tables still authorize the same actual operation. The obstruction
    concerns recovery of source bindings, including static variable marks. -/
theorem both_ann (use : Bool) : BindingChoice.select (lexical use) = some true :=
  FrozenFanContact.choice (d := sourceSite use) (s := FiniteSourceHistory.initial RepeatedSource.source)
    (fun i j => by rw [source_cells]; rfl)

end S8S10.PortOrigin.NewbornRecordObstruction
