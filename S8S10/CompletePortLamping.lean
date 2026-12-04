import S8S10.AddressWireTransport
import S8S10.CompleteKeyLampingStandard

namespace S8S10.PortOrigin.CompletePortLamping

open Source (Addr binderAt)
open Development (Mark Marked)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run addresses)
open CompleteKeyReference (Reports reader)
open CompleteKeySpecification (Contract)
open CompleteMeetingKeys (Key)
open LampingCheckpointWires (after inputWire seed)
open LampingProjection (AccessBinds encode)
open Lamping.AG (ActualNet Boundary GraphTrace)
open ReachableSourceReference (closedInputs Represents)

/-- A port can constrain the variable, the binder, or both. A missing
    observation is distinct from an observed arm admitting no occurrences. -/
abbrev Arm := Option (Addr → Addr → Bool)

structure Ports where
  positive : Bool → Arm
  negative : Bool → Arm

/-- Each interpretation sees its own producer, the input, the finite
    source script and its marked endpoint. It is indexed by the native
    polarity and auxiliary slot; it is not supplied the opposite producer. -/
abbrev PortMap := Term → Net Tag → Bool → TotalProducerHistory.Tree CompiledSiteNames.Name →
  List Addr → Marked → Bool → Arm

def ports (P : PortMap) (t : Term) (g : Net Tag) (k : Key) (xs : List Addr) (s : Marked) : Ports :=
  ⟨P t g true k.1 xs s, P t g false k.2 xs s⟩

/-- Enumerate current occurrence pairs in source address order. The edge
    test is supplied independently of the two native arm predicates. -/
noncomputable def entries (s : Marked) (edge : Addr → Addr → Prop) (left right : Addr → Addr → Bool) :
    List (Mark × Mark) := by
  classical
  exact (addresses s).flatMap fun v => (addresses s).filterMap fun a =>
    if left v a = true ∧ right v a = true ∧ edge v a then
      do return (← markAt s v, ← markAt s a)
    else none

noncomputable def table (s : Marked) (edge : Addr → Addr → Prop) (p : Ports) : FanJointWitness.Cells :=
  fun i j => do return entries s edge (← p.positive i) (← p.negative j)

/-- Every listed pair carries the marks of the actual tested addresses.
    Conversely each admitted lexical wire appears, even if different
    dynamic copies have the same static source position. -/
theorem mem_entries :
    (x,b) ∈ entries s edge left right ↔ ∃ v a : Addr,
      markAt s v = some x ∧ markAt s a = some b ∧ left v a = true ∧ right v a = true ∧ edge v a := by
  classical
  constructor
  · intro h
    obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp h
    obtain ⟨a,_,hit⟩ := List.mem_filterMap.mp inside
    split at hit
    · rename_i admitted
      obtain ⟨_,hv,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,ha,same⟩ := Option.bind_eq_some_iff.mp rest
      cases same
      exact ⟨v,a,hv,ha,admitted⟩
    · contradiction
  · rintro ⟨v,a,hv,ha,l,r,e⟩
    apply List.mem_flatMap.mpr
    refine ⟨v,SourceMarkWords.address_mem hv,List.mem_filterMap.mpr ⟨a,SourceMarkWords.address_mem ha,?_⟩⟩
    simp [hv,ha,l,r,e]

/-- Rows absent because a port is unresolved remain absent in both readings. -/
private theorem table_congr (same : ∀ v a, e v a ↔ f v a) (s : Marked) (p : Ports) :
    table s e p = table s f p := by
  rw [show e = f from funext fun v => funext fun a => propext (same v a)]

abbrev lexical (s : Marked) (v a : Addr) := binderAt s.erase v = some a

/-- A cell is occupied exactly when its two arms admit an actual binding
    on this graph. No shared physical fan identifier is used in the test. -/
theorem occupied {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
    [Lamping.Graph.FiniteNames W] {g : Lamping.Graph.Net Lamping.AG.signature N B W} {root : B}
    (matching : Lamping.AG.Matches g root (encode s.erase))
    (pl : p.positive i = some left) (pr : p.negative j = some right) :
    BindingChoice.binding (table s (AccessBinds g root) p) i j ↔
      ∃ v a, left v a = true ∧ right v a = true ∧ AccessBinds g root v a := by
  simp only [BindingChoice.binding,table,pl,pr]
  change (!(entries s (AccessBinds g root) left right).isEmpty) = true ↔ _
  rw [Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨⟨x,b⟩,mem⟩
    obtain ⟨v,a,_,_,admitted⟩ := mem_entries.mp mem
    exact ⟨v,a,admitted⟩
  · rintro ⟨v,a,l,r,wire⟩
    have marks := LexicalWireMarks.total s ((LampingProjection.accessBinds_iff _ _ matching).mp wire)
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp marks.1
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp marks.2
    exact ⟨(x,b),mem_entries.mpr ⟨v,a,hx,hb,l,r,wire⟩⟩

abbrev transported (t : Term) (xs : List Addr) (s : Marked) :=
  AddressWireTransport.atAddress s (after (inputWire t) (initial t) xs)

/-- The port map can be partial. A reported table always comes from one
    successful finite source script, independently of the selected rule. -/
def reports (P : PortMap) (edges : Term → List Addr → Marked → Addr → Addr → Prop) : Reports :=
  fun t g k xs w => ∃ s, run (initial t) xs = some s ∧ table s (edges t xs s) (ports P t g k xs s) = w

abbrev sourceReports (P : PortMap) := reports P (fun _ _ => lexical)
abbrev graphReports (P : PortMap) := reports P transported

theorem reports_iff (P : PortMap) (ct : t.Closed) :
    graphReports P t g k xs w ↔ sourceReports P t g k xs w := by
  apply exists_congr
  intro s
  apply and_congr_right
  intro ran
  rw [table_congr (fun v a => AddressWireTransport.input ct ran (v := v) (a := a))]

/-- Query the two particular marked occurrences, including a proposed
    wrong owner. On a legal history the marks locate unique addresses. -/
theorem report_cell (ct : t.Closed) (report : graphReports P t g k xs w)
    (ran : run (initial t) xs = some s) (useMark : markAt s v = some x)
    (ownerMark : markAt s a = some b) (i j : Bool) :
    (∃ ws, w i j = some ws ∧ (x,b) ∈ ws) ↔
      ∃ left right, (ports P t g k xs s).positive i = some left ∧
        (ports P t g k xs s).negative j = some right ∧
        left v a = true ∧ right v a = true ∧ binderAt s.erase v = some a := by
  obtain ⟨u,hr,eq⟩ := (reports_iff P ct).mp report
  cases Option.some.inj (hr.symm.trans ran)
  subst w
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free t)
  have only_here {p q : Addr} {m : Mark} (hp : markAt s p = some m) (hq : markAt s q = some m) : p = q :=
    Option.some.inj ((SourceMarkWords.address_of_read free hp).symm.trans (SourceMarkWords.address_of_read free hq))
  cases pl : (ports P t g k xs s).positive i <;> cases pr : (ports P t g k xs s).negative j <;>
    simp [table,pl,pr]
  rw [mem_entries]
  exact ⟨fun ⟨v',a',hv,ha,good⟩ => (only_here hv useMark) ▸ (only_here ha ownerMark) ▸ good,
    fun good => ⟨v,a,useMark,ownerMark,good⟩⟩

/-- Fix an arbitrary actual upstream prefix first. One marked checkpoint
    works for all its administrative continuations, all ordinary source
    suffixes, and every choice of native ports. -/
theorem checkpoint (ct : t.Closed) {g : ActualNet (Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase)}
    (pre : GraphTrace (ActualNet.initial _) g schemas) :
    ∃ xs s, run (initial t) xs = some s ∧
      ∀ {h ss}, GraphTrace g h ss → LampingAdministrativeBindings.Administrative ss →
      ∀ {ys u}, run s ys = some u → ∀ p : Ports,
        table u (AddressWireTransport.atAddress u (after (seed s (AccessBinds h.net (.inl ()))) s ys)) p =
          table u (lexical u) p := by
  obtain ⟨xs,s,ran,edges⟩ := AddressWireTransport.projected ct pre
  refine ⟨xs,s,ran,?_⟩
  intro h ss tail aux ys u suffix_ p
  exact table_congr (edges tail aux suffix_) _ p

private theorem reachable (P : PortMap) :
    ReachablePortAgreement.Same (reader (graphReports P)) (reader (sourceReports P)) closedInputs := by
  intro site d
  change SourceTableSemantics.Justifies _ _ _ _ _ d ↔ SourceTableSemantics.Justifies _ _ _ _ _ d
  unfold SourceTableSemantics.Justifies reader
  simp only [reports_iff P site.allowed]

/-- The public reference contract has identical truth conditions for both
    presentations, including coverage of finite prefixes on divergent terms. -/
theorem reference_iff (P : PortMap) (obs : ReferenceObservation) :
    Contract (graphReports P) obs ↔ Contract (sourceReports P) obs := by
  rw [← CompleteKeySpecification.specification,← CompleteKeySpecification.specification]
  exact exists_congr fun _ => ReachablePortAgreement.reference (reachable P)

/-- The observer, the actual local rules, the structural interpretation,
    the reference oracle and the cost bound are the same on both sides. -/
theorem implementation_iff (P : PortMap) (o : Oracle) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M) (F : Cost.Bound) :
    (Represents (reader (graphReports P)) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader (graphReports P))) o B I phys F obs) ↔
    (Represents (reader (sourceReports P)) closedInputs o ∧
      MeetsSpec (SourceTableReference.paired (reader (sourceReports P))) o B I phys F obs) :=
  ReachablePortAgreement.implementation (reachable P)

end S8S10.PortOrigin.CompletePortLamping
