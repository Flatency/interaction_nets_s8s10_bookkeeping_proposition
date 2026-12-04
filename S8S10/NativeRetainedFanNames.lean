import S8S10.NativeRetainedFanDecodeCore
import S8S10.NativeRetainedFanNamesCore
import S8S10.LampingReadbackLevels

namespace S8S10.PortOrigin.NativeRetainedFanNames

open LampingReadbackConstruction (ForkKey fork)
open CompiledSiteNames (Name)
open TotalProducerHistory (Tree)

/-- A native-net representative of the exact retained keys supplied to
    canonical root-component discovery. The original wire list is reused. -/
def raw (r : RefState) : Net (Tag × Option ForkKey) :=
  ⟨r.net.nodes.map (fun (i,a) => (i,a,labelKey r i a)),r.net.wires⟩

theorem component_eq (r : RefState) :
    LampingReadbackConstruction.componentOf (LampingPublicCriterion.retained r) =
      LampingReadbackConstruction.rooted (graphOf (raw r)) := by
  apply congrArg LampingReadbackConstruction.rooted
  change graphOf ((TotalProducerPolicy.decorate r.net (record r)).mapLabels _) = graphOf (raw r)
  apply congrArg graphOf
  simp only [TotalProducerPolicy.decorate,Net.mapLabels,raw,List.map_map,Function.comp_def]
  rfl

theorem raw_tags (r : RefState) : (raw r).mapLabels Prod.fst = r.net := by
  cases rawNet : r.net with
  | mk ns ws => simp [raw,rawNet,Net.mapLabels,List.map_map,Function.comp_def]

theorem named (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : (i,tag) ∈ r.net.nodes) (fan : SoleFanAncestry.Fan tag) : (labelKey r i tag).isSome := by
  obtain ⟨_,_,_,_,_,_,read⟩ := resident closed pre live fan
  rcases fan with rfl | rfl <;> simp [labelKey,LampingReadbackConstruction.nativeFan,read]

/-- Every fan in this representative carries an actual key, including any
    fan outside the output component. -/
theorem raw_names (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : (i,tag,name) ∈ (raw r).nodes) (fan : SoleFanAncestry.Fan tag) : name.isSome := by
  obtain ⟨⟨id,actual⟩,atNode,same⟩ := List.mem_map.mp live
  cases same
  exact named closed pre atNode fan

end S8S10.PortOrigin.NativeRetainedFanNames
