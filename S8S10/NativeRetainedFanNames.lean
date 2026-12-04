import S8S10.LampingReadbackLevels

namespace S8S10.PortOrigin.NativeRetainedFanNames

open LampingReadbackConstruction (ForkKey fork)
open CompiledSiteNames (Name)
open TotalProducerHistory (Tree)

/-- The record actually attached by the public terminal projection. -/
def record (r : RefState) (i : Nat) (a : Tag) : Option (Tree Name) :=
  r.source?.bind fun source => CompleteMeetingKeys.vertex source r i a

def key (r : RefState) (i : Nat) (a : Tag) : Option ForkKey :=
  ((record r i a).bind fork).map Prod.fst

/-- Exactly the key field sent to the component extractor for this node. -/
def labelKey (r : RefState) (i : Nat) (a : Tag) : Option ForkKey :=
  if LampingReadbackConstruction.nativeFan a then key r i a else none

/-- At every reachable prefix the retained record of a resident fan decodes
    to a key whose front bit is the real native residual request's front. -/
theorem resident (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : (i,tag) ∈ r.net.nodes) (fan : SoleFanAncestry.Fan tag) :
    ∃ tree name request, record r i tag = some tree ∧ fork tree = some (name,request.front) ∧
      ResidualRequests.requestAt r i = some request ∧ key r i tag = some name := by
  obtain ⟨tree,name,req,vertex,decoded,real,_⟩ := LampingReadbackConstruction.live_level closed pre live fan
  have saved : record r i tag = some tree := by simpa [record,RefState.source_of_steps closed pre] using vertex
  exact ⟨tree,name,req,saved,decoded,real,by simp only [key,saved,Option.bind_some,decoded,Option.map_some]⟩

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
