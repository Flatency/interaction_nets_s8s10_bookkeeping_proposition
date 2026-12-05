import S8S10.NativeRetainedFanNamesCore
import S8S10.LampingReadbackLevelsCore

namespace S8S10.PortOrigin.NativeRetainedFanNames

open LampingReadbackConstruction (fork)

/-- At every reachable prefix the retained record of a resident fan decodes
    to a key whose front bit is the real native residual request's front. -/
theorem resident (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : (i,tag) ∈ r.net.nodes) (fan : SoleFanAncestry.Fan tag) :
    ∃ tree name request, record r i tag = some tree ∧ fork tree = some (name,request.front) ∧
      ResidualRequests.requestAt r i = some request ∧ key r i tag = some name := by
  obtain ⟨tree,name,req,vertex,decoded,real,_⟩ := LampingReadbackConstruction.live_level closed pre live fan
  have saved : record r i tag = some tree := by simpa [record,RefState.source_of_steps closed pre] using vertex
  exact ⟨tree,name,req,saved,decoded,real,by simp only [key,saved,Option.bind_some,decoded,Option.map_some]⟩

/-- Decode every resident fan at both endpoints of the actual firing.
The witnesses are independent; this does not assert equality of their keys. -/
theorem refFire_decodes (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r) (fire : RefFire o r f u) :
    (∀ {i tag}, (i,tag) ∈ r.net.nodes → SoleFanAncestry.Fan tag →
      ∃ tree name request, record r i tag = some tree ∧ fork tree = some (name,request.front) ∧
        ResidualRequests.requestAt r i = some request ∧ key r i tag = some name) ∧
    (∀ {i tag}, (i,tag) ∈ u.net.nodes → SoleFanAncestry.Fan tag →
      ∃ tree name request, record u i tag = some tree ∧ fork tree = some (name,request.front) ∧
        ResidualRequests.requestAt u i = some request ∧ key u i tag = some name) := by
  constructor
  · intro i tag live fan
    exact resident closed pre live fan
  · intro i tag live fan
    exact resident closed (pre.snoc ⟨f,fire⟩) live fan

end S8S10.PortOrigin.NativeRetainedFanNames
