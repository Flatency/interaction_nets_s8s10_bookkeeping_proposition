import S8S10.GroupedDynamicBinding
import S8S10.LampingFrozenAdmission
import S8S10.LampingCurrentFamily

namespace S8S10.PortOrigin.FrozenChurchDynamicBinding

open Lamping
open TwoCommReadbackExample (source closed)
open LampingFrozenAdmission (pending seed)
open Source (Addr binderAt)
open FiniteSourceHistory (initial step run)
open GroupedDynamicBinding (read Permits)
open LampingProjection (encode)
open Schedule (Steps)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private abbrev cut : Addr := [.body]
private abbrev inner : Addr := [.fn]

def middle := (step (initial source) []).get (by decide +kernel)
def developed := (step middle cut).get (by decide +kernel)

private theorem first_beta : step (initial source) [] = some middle := (Option.some_get _).symm
private theorem next_beta : step middle cut = some developed := (Option.some_get _).symm

def uses : Bool → List Addr
  | false => [[.body,.fn]]
  | true => [[.body,.arg,.fn],[.body,.arg,.arg,.fn]]

def ownerAt (v : Addr) := cut ++ (v ++ inner)
def variableAt (v x : Addr) := ownerAt v ++ .body :: x

private def expected (i j : Bool) := (SourceEventCells.pairs (uses i) (uses j)).map
  (fun (v,x) => (variableAt v x,ownerAt v))

def originalPair := (ProducerBindingTransport.key pending 64 47).get (by decide +kernel)

private theorem named : ProducerBindingTransport.key pending 64 47 = some originalPair :=
  (Option.some_get _).symm

theorem live : HistoryOracle.LiveFan pending 64 47 :=
  (First.mem_moves pending.net ⟨64,47,.dupPos,.dupNeg⟩).mp (by decide +kernel)

/-- Both requests descend from the same original lambda in C3. Their
    owners carry the two different use marks of the parameter of C2. -/
theorem two_owners : let observed := GroupedDynamicBinding.sockets pending.initialNet originalPair
    observed.length = 4 ∧ observed.all (fun p =>
      p.rows.owner == ⟨[.arg],[[.fn,.body,.body,.fn]]⟩ &&
      p.target == ⟨[.arg],[[.fn,.body,.body,.arg,.fn]]⟩ &&
      p.columns.owner == p.target) := by decide +kernel

private theorem cells (i j : Bool) :
    (read pending 64 47 middle cut inner i j).map (fun ws =>
      ws.length == (expected i j).length && (expected i j).all ws.contains) = some true := by
  cases i <;> cases j <;> decide +kernel

/-- A source binding in each off-diagonal cell forces COMM independently
    of the placement of any unrelated interaction in the native prefix. -/
theorem choice (pre : Steps (RefStep o) k seed r) (same : ProducerBindingTransport.Same pending 64 47 r p n) :
    Permits source r p n d ↔ d = false := by
  obtain ⟨_,_,start,_⟩ := LampingFrozenAdmission.pending_history
  rw [← GroupedDynamicBinding.permits_same start.steps pre same]
  constructor
  · intro allowed
    have fit := allowed cut inner (.cons first_beta (.refl _)) next_beta
    have bit : BindingChoice.select (read pending 64 47 middle cut inner) = some false := by decide +kernel
    exact LampingPrefixMeaning.unique_of_select bit fit
  · rintro rfl
    exact GroupedDynamicBinding.permits_comm

theorem combined_choice (pre : Steps (RefStep o) k seed r) (here : HistoryOracle.LiveFan r p n)
    (same : ProducerBindingTransport.Same pending 64 47 r p n) :
    LampingBinderCut.admissible closed r p n d ∧ Permits source r p n d ↔ d = false := by
  refine ⟨fun h => (choice pre same).mp h.2,?_⟩
  rintro rfl
  obtain ⟨_,_,start,_⟩ := LampingFrozenAdmission.pending_history
  have ok := LampingAdmissionAudit.sound (c := ⟨pending,64,47,false⟩) (fuel := 1)
    closed start.steps (by decide +kernel)
  refine ⟨⟨(LampingGroupedForks.permits_same closed start.steps pre live here same).mp ok.1,?_⟩,
    GroupedDynamicBinding.permits_comm⟩
  intro e hit
  exact ok.2 e ((LampingBinderCut.same_exposure start.steps pre same).trans hit)

/-- Return the actual table for any schedule with the same producing
    events. The number of distinct lexical wires is 1, 2, 2, 4. -/
theorem wires (pre : Steps (RefStep o) k seed r) (same : ProducerBindingTransport.Same pending 64 47 r p n)
    (i j : Bool) : ∃ ws, read r p n middle cut inner i j = some ws ∧
      ws.length = (uses i).length * (uses j).length ∧
      ∀ v ∈ uses i, ∀ x ∈ uses j, (variableAt v x,ownerAt v) ∈ ws := by
  obtain ⟨_,_,start,_⟩ := LampingFrozenAdmission.pending_history
  rw [← GroupedDynamicBinding.read_same start.steps pre same]
  obtain ⟨ws,hit,ok⟩ := Option.map_eq_some_iff.mp (cells i j)
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨ws,hit,(beq_iff_eq.mp len).trans ?_,?_⟩
  · cases i <;> cases j <;> decide
  · intro v hv x hx
    apply List.contains_iff_mem.mp
    exact List.all_eq_true.mp all _ (List.mem_map_of_mem (f := fun (a,b) => (variableAt a b,ownerAt a))
      (SourceEventCells.mem_pairs.mpr ⟨hv,hx⟩))

private theorem lexical (hv : v ∈ uses i) (hx : x ∈ uses l) (w : Addr) :
    binderAt developed.erase (variableAt v x) = some (ownerAt w) ↔ v = w := by
  obtain ⟨_,_,pre,_⟩ := LampingFrozenAdmission.pending_history
  obtain ⟨_,hit,_,member⟩ := wires pre.steps ⟨originalPair,named,named⟩ i l
  obtain ⟨_,_,computed⟩ := Option.bind_eq_some_iff.mp hit
  have bound := GroupedDynamicBinding.table_bound computed (member v hv x hx) next_beta
  simp [bound,ownerAt]

/-- Keep the two endpoints of the same physical Lamping beta. Other
    socket observations can reuse this replay without building a second trace. -/
theorem graph_stage : ∃ before after_, LampingProjection.FamilyAccess (encode source)
    (encode middle.erase) (encode developed.erase) [[.body]] before after_ := by
  have one : Lambda.BetaAt (encode source) [] (encode middle.erase) := by
    simpa only [FiniteSourceHistory.initial_erase,List.map_nil] using LampingProjection.beta_at first_beta
  have two : Lambda.BetaAt (encode middle.erase) [.body] (encode developed.erase) := LampingProjection.beta_at next_beta
  let past := Lambda.ParallelHistory.single (Lambda.singleContraction one)
  have family : LampingProjection.familyAt (encode source) past.derivation.paths [.body] = some [[.body]] := by
    change LampingProjection.familyAt (encode source) [[]] [.body] = _
    decide +kernel
  exact LampingProjection.realize_stage ((LampingProjection.index_scoped source 0).mpr closed)
    past (.step (.nil _) (LampingProjection.initial_family one)) (Lambda.singleContraction two)
    (LampingProjection.whole_of_familyAt past ⟨_,two.redex⟩ family _)
/-- Flatency replays both complete singleton families. The second redex
    was created by the first beta. All proposed rival owners are tested on
    that same reachable graph, before normalization. -/
theorem graph : ∃ (g : AG.ActualNet (AG.Boundary (encode source))) (schemas : List AG.Schema),
    AG.GraphTrace (AG.ActualNet.initial (encode source)) g schemas ∧
    AG.Matches g.net (.inl ()) (encode developed.erase) ∧
    ∀ i l v w x, v ∈ uses i → x ∈ uses l →
      ((∃ es, LampingBindingCursor.LexicalLoop g.net (.inl ()) (variableAt v x) (ownerAt w) es) ↔ v = w) := by
  obtain ⟨_,g,stage⟩ := graph_stage
  obtain ⟨schemas,trace⟩ := stage.reachable
  exact ⟨g,schemas,trace,stage.after_matches,fun _ _ _ w _ hv hx =>
    (LampingBindingCursor.binding_iff stage.after_matches).symm.trans (lexical hv hx w)⟩

end S8S10.PortOrigin.FrozenChurchDynamicBinding
