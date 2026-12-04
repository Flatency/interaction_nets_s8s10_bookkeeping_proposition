import S8S10.CopiedForkSubdivision
import S8S10.FrozenChurchDynamicBinding
import S8S10.FiniteReferenceSites

namespace S8S10.PortOrigin.FrozenChurchSubdivision

open Source (Addr)
open TwoCommReadbackExample (source)
open LampingFrozenAdmission (pending seed)
open FrozenChurchDynamicBinding (middle developed uses variableAt ownerAt)
open CopiedForkSubdivision (read)
open Schedule (Steps)
open Lamping

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def fork : Trace.Move := ⟨64,47,.dupPos,.dupNeg⟩
def child := NativeCoverageTree.next (fun _ _ _ => false) pending fork

theorem reached : ∃ o, Steps (RefStep o) 37 seed child := by
  obtain ⟨_,fs,pre,len⟩ := LampingFrozenAdmission.pending_history
  have one := NativeCoverageTree.next_fire (o := fun _ _ _ => false) (r := pending)
    (m := fork) (by decide +kernel)
  obtain ⟨o,tr⟩ := FiniteReferenceSites.realize
    ((LampingReferenceTraces.forget pre).append (.cons ⟨_,one⟩ .nil))
  exact ⟨o,by simpa only [List.length_append,List.length_cons,List.length_nil,len] using tr.steps⟩

theorem live : HistoryOracle.LiveFan child 107 51 :=
  (First.mem_moves child.net ⟨107,51,.dupPos,.dupNeg⟩).mp (by decide +kernel)

private def column : Bool → Addr
  | false => [.body,.arg,.fn]
  | true => [.body,.arg,.arg,.fn]

private abbrev ports := read child 107 51 middle developed [.body] [.fn]

private def expected (i j : Bool) :=
  (uses i).map fun v => (variableAt v (column j),ownerAt v)

private theorem beta : FiniteSourceHistory.step middle [.body] = some developed := (Option.some_get _).symm

private theorem cells (i j : Bool) : ports i j = some (expected i j) := by
  cases i <;> cases j <;> decide +kernel

/-- The second crossing only splits the previous right column. Membership
    is exact in both directions and no wire belongs to both new arms. -/
theorem subdivision (i : Bool) : ∃ parent left right,
    GroupedDynamicBinding.read pending 64 47 middle [.body] [.fn] i true = some parent ∧
    ports i false = some left ∧ ports i true = some right ∧
    (∀ wire, wire ∈ parent ↔ wire ∈ left ∨ wire ∈ right) ∧
    (∀ wire ∈ left, wire ∉ right) := by
  let actual := (GroupedDynamicBinding.read pending 64 47 middle [.body] [.fn] i true).getD []
  have found : GroupedDynamicBinding.read pending 64 47 middle [.body] [.fn] i true = some actual := by
    cases i <;> decide +kernel
  have tested : actual.all (fun w => (expected i false ++ expected i true).contains w) ∧
      (expected i false ++ expected i true).all actual.contains ∧
      (expected i false).all (fun w => !(expected i true).contains w) := by
    cases i <;> decide +kernel
  obtain ⟨toParts,toParent,disjoint⟩ := tested
  refine ⟨actual,_,_,found,cells ..,cells ..,fun w => ⟨fun h => ?_,fun h => ?_⟩,fun w h => ?_⟩
  · exact List.mem_append.mp (List.contains_iff_mem.mp (List.all_eq_true.mp toParts w h))
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp toParent w (List.mem_append.mpr h))
  · simpa using List.all_eq_true.mp disjoint w h

private theorem occupiedName (i j : Bool) : ∃ ws x y, ports i j = some ws ∧
    GroupedDynamicBinding.Names developed ws x y := by
  let row := (uses i).headD []
  let v := variableAt row (column j)
  let b := ownerAt row
  have present : (v,b) ∈ expected i j := by cases i <;> cases j <;> decide +kernel
  have found : (RepeatedSource.markAt developed v).isSome ∧ (RepeatedSource.markAt developed b).isSome := by
    cases i <;> cases j <;> decide +kernel
  exact ⟨_,_,_,cells i j,v,b,present,(Option.some_get found.1).symm,(Option.some_get found.2).symm⟩

/-- The verdict is forced by a witnessed source event and is compatible
    with every other finite history that supplies any resolved cell. -/
theorem choice (pre : Steps (RefStep o) k seed r)
    (same : ProducerBindingTransport.Same child 107 51 r p n) :
    CopiedForkSubdivision.Allows source r p n d ↔ d = false := by
  obtain ⟨_,start⟩ := reached
  constructor
  · intro ok
    have first : FiniteSourceHistory.step (FiniteSourceHistory.initial source) [] = some middle := (Option.some_get _).symm
    have fit := ok [.body] [.fn] (.cons first (.refl _)) beta
    rw [← CopiedForkSubdivision.read_same start pre same] at fit
    exact LampingPrefixMeaning.unique_of_select (show BindingChoice.select ports = some false by decide +kernel) fit
  · rintro rfl s u cut owner _ fire i j seen
    obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp seen
    obtain ⟨vs,x,y,orig,names⟩ := occupiedName i j
    obtain ⟨v,b,mem,_,_⟩ := (CopiedForkSubdivision.same_names (x := x) (y := y) start pre same orig beta hit fire).mp names
    have ne : ws ≠ [] := fun h => by cases h; cases mem
    simp [Patch.supports_comm,BindingChoice.binding,hit,ne]

theorem index_routes (pre : Steps (RefStep o) k seed r)
    (same : ProducerBindingTransport.Same child 107 51 r p n) (a b : Nat) :
    CopiedForkSubdivision.RoutesAgree source r p n a b ↔ a ≠ b := by
  rw [CopiedForkSubdivision.routes_iff,choice pre same,decide_eq_false_iff_not]

/-- One reachable Flatency graph checks both the original three-use
    branch and every variable/owner pair at the copied child on any
    S8S10 prefix exposing the same producers. -/
theorem shared_graph : ∃ (g : AG.ActualNet (AG.Boundary (LampingProjection.encode source))) (fs : List AG.Schema),
    AG.GraphTrace (AG.ActualNet.initial (LampingProjection.encode source)) g fs ∧
    AG.Matches g.net (.inl ()) (LampingProjection.encode developed.erase) ∧
    (∀ i j v w x, v ∈ uses i → x ∈ uses j →
      ((∃ es, LampingBindingCursor.LexicalLoop g.net (.inl ()) (variableAt v x) (ownerAt w) es) ↔ v = w)) ∧
    ∀ {o k r p n}, Steps (RefStep o) k seed r → ProducerBindingTransport.Same child 107 51 r p n →
      ∀ i j, ∃ ws, read r p n middle developed [.body] [.fn] i j = some ws ∧
        ∀ v b, (v,b) ∈ ws → ∀ rival,
          ((∃ es, LampingBindingCursor.LexicalLoop g.net (.inl ()) v rival es) ↔ rival = b) := by
  obtain ⟨g,fs,reach,matchesTerm,old⟩ := FrozenChurchDynamicBinding.graph
  refine ⟨g,fs,reach,matchesTerm,old,?_⟩
  intro o k r p n pre same i j
  obtain ⟨_,start⟩ := reached
  have hit := cells i j
  rw [← CopiedForkSubdivision.read_same start pre same]
  refine ⟨_,hit,?_⟩
  exact fun _ _ mem _ => CopiedForkSubdivision.read_loop matchesTerm beta hit mem

end S8S10.PortOrigin.FrozenChurchSubdivision
