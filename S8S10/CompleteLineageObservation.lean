import S8S10.TotalProducerPolicy
import S8S10.CompleteKeySpecification
import S8S10.FiniteNativeReplay
import S8S10.LineageSquare
import S8S10.RootRequestAgreement

namespace S8S10.PortOrigin.CompleteLineageObservation

open TotalProducerHistory (Tree Seed extract)
open Lineage (Input Label Labels history newborn)
open Schedule (Steps)

private def arguments (p n : Option Label) : Labels :=
  (p.map (0, ·)).toList ++ (n.map (1, ·)).toList

private theorem first (p n : Option Label) : (arguments p n).lookup 0 = p := by
  cases p <;> cases n <;> rfl

private theorem second (p n : Option Label) : (arguments p n).lookup 1 = n := by
  cases p <;> cases n <;> rfl

/-- Interpret a complete native genealogy by the actual lineage birth rule.
    Missing lineage labels on a parent remain explicit; the local rule can
    still derive a label from the other parent. -/
def evaluate (interpret : α → Option Label) : Tree α → Option Label
  | .input name => interpret name
  | .output act slot pos neg => do
    let patch ← TotalProducerHistory.rhs act
    newborn (arguments (evaluate interpret pos) (evaluate interpret neg)) ⟨⟨[],[]⟩,0,1,act⟩ patch slot

def SeedAgrees (I : Input) (base : Seed α) (interpret : α → Option Label) : Prop :=
  ∀ {i a x}, (i,a) ∈ I.net.nodes → base i a = some x → (Lineage.inputLabels I).lookup i = interpret x

private def Agrees (I : Input) (base : Seed α) (interpret : α → Option Label) (r : RefState) : Prop :=
  ∀ {i a tree}, (i,a) ∈ r.net.nodes → extract base I.net r.past i a = some tree →
    (history I r.past).lookup i = evaluate interpret tree

private theorem start (seed : SeedAgrees I base interpret) : Agrees I base interpret ⟨I.net,[]⟩ := by
  intro id tag tree _ hit
  obtain ⟨_,rfl,mem,original⟩ := TotalProducerHistory.base_input hit
  exact seed mem original

private theorem along (supp : Lineage.Supported I r) (before : Agrees I base interpret r) (fire : RefFire o r f u) :
    Agrees I base interpret u := by
  intro id tag tree member hit
  have hist : u.past = f :: r.past := by cases fire; rfl
  rw [hist] at hit
  by_cases old : id < f.before.nextId
  · obtain ⟨away,earlier⟩ := TotalProducerHistory.old_input old hit
    have was : (id,tag) ∈ r.net.nodes := by
      cases fire with
      | @fire i j a b patch active rule =>
        rcases FanExchangeGraph.contract_member.mp member with ⟨mem,_⟩ | ⟨slot,_,eq⟩
        · exact mem
        · change id < r.net.nextId at old
          omega
    exact (Lineage.history_after_other fire was away.1 away.2).trans (before was earlier)
  · obtain ⟨patch,x,y,rule,slot,left,right,rfl⟩ := TotalProducerHistory.born old hit
    obtain ⟨xs,ys,layout,_⟩ := List.lookup_eq_some_iff.mp slot
    have mem : (id-f.before.nextId,tag) ∈ patch.nodes := by simp [layout]
    have forced := Lineage.Square.birth_lookup fire supp rule mem
    rw [show f.before.nextId + (id - f.before.nextId) = id by omega] at forced
    have parents : (f.positiveId,f.action.positive) ∈ r.net.nodes ∧
        (f.negativeId,f.action.negative) ∈ r.net.nodes := by
      cases fire with | fire active _ => exact ⟨active.2.1,active.2.2.1⟩
    rw [forced,evaluate,rule]
    apply Lineage.Square.newborn_congr
    · exact (before parents.1 left).trans (first ..).symm
    · exact (before parents.2 right).trans (second ..).symm
    · rfl

private theorem labels (seed : SeedAgrees I base interpret) (pre : Steps (RefStep o) k ⟨I.net,[]⟩ r) :
    Lineage.Supported I r ∧ Agrees I base interpret r := by
  have ext {u v k} (path : Steps (RefStep o) k u v) :
      Lineage.Supported I u ∧ Agrees I base interpret u → Lineage.Supported I v ∧ Agrees I base interpret v := by
    induction path with
    | nil => exact id
    | cons edge _ ih =>
      obtain ⟨_,fire⟩ := edge
      exact fun ⟨sup,agr⟩ => ih ⟨Lineage.supported_step sup fire,along sup agr fire⟩
  exact ext pre ⟨Lineage.supported_initial I,start seed⟩

theorem label (seed : SeedAgrees I base interpret) (pre : Steps (RefStep o) k ⟨I.net,[]⟩ r)
    (mem : (i,a) ∈ r.net.nodes) (hit : extract base I.net r.past i a = some tree) :
    (history I r.past).lookup i = evaluate interpret tree := (labels seed pre).2 mem hit

/-- Embed the original equality-comparable request in the key type of the
    existing quotient-level stack reader. Both use addresses and the entire
    binder copy history can be recovered from the key. -/
def requestKey (q : Lineage.Request) : GroupedStackOrder.Key :=
  (.copy (.source q.binder.origin) q.binder.copies (.source q.uses.first),q.uses.second)

theorem requestKey_injective : Function.Injective requestKey := by
  rintro ⟨⟨a,xs⟩,⟨p,q⟩⟩ ⟨⟨b,ys⟩,⟨i,j⟩⟩ eq
  simpa [requestKey,and_assoc] using eq

/-- Only the key of this record is observed. No producer report or binding
    witness is constructed by this conversion. -/
private def keyRecord (label : Option Label) : GroupedRequestMachine.Record := do
  let q ← label.bind Lineage.Label.request
  let (h,p) := requestKey q
  return .fork ⟨h,p,⟨[],[]⟩⟩

private def adapt (interpret : α → Option Label) : TotalProducerPolicy.Node α → GroupedRequestMachine.Node
  | .core t tree => .core t (keyRecord (tree.bind (evaluate interpret)))
  | .manager _ m => nomatch m

def atFuel (interpret : α → Option Label) (g : Graph (TotalProducerPolicy.Node α)) (fuel : Nat) : Option Term :=
  GroupedKeyedObservation.atFuel (Graph.mapLabels (adapt interpret) g) fuel

private theorem erased (g : Net Tag) (base : Seed α) (interpret : α → Option Label) (r : RefState) :
    GroupedRequestMachine.erase ((TotalProducerPolicy.decode g base r).mapLabels (adapt interpret)) = r.net := by
  cases r with | mk net fs =>
    cases net
    simp [TotalProducerPolicy.decode,TotalProducerPolicy.decorate,GroupedRequestMachine.erase,Net.mapLabels,
      List.map_map,Function.comp_def,adapt,GroupedRequestMachine.eraseTag]

/-- Equality at *every* fuel on the actual root reader, including failed
    reads. The initial net and initial history are the same in both readers. -/
theorem factor (total : TotalProducerHistory.Total I.net base) (seed : SeedAgrees I base interpret)
    (pre : Steps (RefStep o) k ⟨I.net,[]⟩ r) (parsed : LineageRootObservation.input? r = some I)
    (ids : (r.net.nodes.map Prod.fst).Nodup) (fuel : Nat) :
    LineageRootObservation.atFuel r fuel = atFuel interpret (graphOf (TotalProducerPolicy.decode I.net base r)) fuel := by
  let raw := (TotalProducerPolicy.decode I.net base r).mapLabels (adapt interpret)
  have nd : (raw.nodes.map Prod.fst).Nodup := by
    simpa [raw,TotalProducerPolicy.decode,TotalProducerPolicy.decorate,Net.mapLabels,List.map_map,Function.comp_def]
      using ids
  obtain ⟨sup,agree⟩ := labels seed pre
  apply RootRequestAgreement.root_atFuel (raw := raw) nd (erased _ _ _ _).symm
    (book := history I r.past) (by simp [LineageRootObservation.requests?,parsed]) requestKey requestKey_injective
  intro n _
  by_cases present : ∃ tag, (n,tag) ∈ r.net.nodes
  · obtain ⟨tag,mem⟩ := present
    obtain ⟨tree,hit⟩ := TotalProducerHistory.total total pre mem
    have annotated := agree mem hit
    let data := keyRecord ((some tree).bind (evaluate interpret))
    have lookup : raw.nodes.lookup n = some (.core tag data) := by
      apply (GroupedKeyedObservation.lookup_spec nd).mpr
      apply List.mem_map.mpr
      refine ⟨(n,.core tag (some tree)),?_,rfl⟩
      exact List.mem_map.mpr ⟨(n,tag),mem,by simp [hit]⟩
    simp only [GroupedStackOrder.keyAt,lookup,LineageRootObservation.keyAt,annotated]
    cases q : (evaluate interpret tree).bind Lineage.Label.request with
    | none => simp [data,keyRecord,q]
    | some req => simp [data,keyRecord,q,GroupedRequestOrigins.Label.request]
  · have missing : raw.nodes.lookup n = none := by
      cases eq : raw.nodes.lookup n with
      | none => rfl
      | some d =>
        obtain ⟨⟨i,node⟩,was,eq'⟩ := List.mem_map.mp ((GroupedKeyedObservation.lookup_spec nd).mp eq)
        obtain ⟨⟨j,tag⟩,orig,h⟩ := List.mem_map.mp was
        cases h
        exact False.elim (present ⟨tag,(Prod.mk.inj eq').1 ▸ orig⟩)
    have noLabel : (history I r.past).lookup n = none := by
      cases eq : (history I r.past).lookup n with
      | none => rfl
      | some lbl =>
        obtain ⟨xs,ys,split,_⟩ := List.lookup_eq_some_iff.mp eq
        exact False.elim (present (sup n lbl (by rw [split]; simp)))
    simp [GroupedStackOrder.keyAt,missing,LineageRootObservation.keyAt,noLabel]

abbrev input (A : Placement) (t : Term) : Input := ⟨t,.port 0 0,compileRoot A t,[]⟩

/-- Recover the original lineage label of the named input cell from the
    compiler index. Root demands, erasers and unrecognized forks are allowed
    to have no lineage label, while their complete tree still exists. -/
def initialLabel (B : Placement) (t : Term) (I : Input) (name : CompiledSiteNames.Name) : Option Label := do
  let (id,_) ← CompiledSiteNames.resolve B t name
  (Lineage.inputLabels I).lookup id

theorem compiled (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (same : compileRoot B t = compileRoot A t) (fuel : Nat) :
    LineageRootObservation.atFuel r fuel = atFuel (initialLabel B t (input A t))
      (graphOf (TotalProducerPolicy.decode (compileRoot A t) (CompiledSiteNames.seed B t) r)) fuel := by
  let I := input A t
  have total : TotalProducerHistory.Total I.net (CompiledSiteNames.seed B t) := by
    intro i tag resident
    exact CompiledSiteNames.seed_total (same.symm ▸ resident)
  have init : SeedAgrees I (CompiledSiteNames.seed B t) (initialLabel B t I) := by
    intro i tag x _ found
    simp [initialLabel,CompiledSiteNames.seed_resolves found]
  exact factor total init pre (LineageRootObservation.input_of_steps ct pre)
    (ReachableNodeIds.of_wellFormed (reference_compiled_wellFormed ct pre)) fuel

/-- Any two finite prefixes of the same compiled closed input, even with
    differing oracles. All finite root computations, hence denotation too,
    coincide once their complete producer decorations give equal graphs. -/
theorem across (ct : t.Closed) (left : Steps (RefStep o) k (refInit A t) r)
    (right : Steps (RefStep o') j (refInit A t) s) (compiled_eq : compileRoot B t = compileRoot A t)
    (same : graphOf (TotalProducerPolicy.decode (compileRoot A t) (CompiledSiteNames.seed B t) r) =
      graphOf (TotalProducerPolicy.decode (compileRoot A t) (CompiledSiteNames.seed B t) s)) :
    (∀ fuel, LineageRootObservation.atFuel r fuel = LineageRootObservation.atFuel s fuel) ∧
    ∀ v, LineageRootObservation.observation.denotes r v ↔ LineageRootObservation.observation.denotes s v := by
  have atEvery (fuel) := (compiled ct left compiled_eq fuel).trans (same ▸ (compiled ct right compiled_eq fuel).symm)
  exact ⟨atEvery,fun _ => exists_congr (fun k => by rw [atEvery k])⟩

/-- The source seed used by the public complete-key specification is
    recovered from the actual initial graph. -/
theorem decorated_across (ct : t.Closed) (left : Steps (RefStep o) k (refInit A t) r)
    (right : Steps (RefStep o') j (refInit A t) s)
    (same : CompleteKeySpecification.decorated A t r = CompleteKeySpecification.decorated A t s) :
    (∀ fuel, LineageRootObservation.atFuel r fuel = LineageRootObservation.atFuel s fuel) ∧
    ∀ v, LineageRootObservation.observation.denotes r v ↔ LineageRootObservation.observation.denotes s v := by
  have recovers := SourcePlacementRecovery.compile_recovered ct
    (Steps.nil (R := RefStep (fun _ _ _ => false)) (s := refInit A t))
  exact across ct left right recovers same

theorem reader_across (ct : t.Closed) (left : Schedule.Trace (SourceTableSemantics.Fires R t) fs (refInit A t) r)
    (right : Schedule.Trace (SourceTableSemantics.Fires S t) hs (refInit A t) s)
    (same : CompleteKeySpecification.decorated A t r = CompleteKeySpecification.decorated A t s) :
    (∀ fuel, LineageRootObservation.atFuel r fuel = LineageRootObservation.atFuel s fuel) ∧
    ∀ v, LineageRootObservation.observation.denotes r v ↔ LineageRootObservation.observation.denotes s v := by
  obtain ⟨_,one⟩ := FiniteNativeReplay.fixed left
  obtain ⟨_,two⟩ := FiniteNativeReplay.fixed right
  exact decorated_across ct one.steps two.steps same

end S8S10.PortOrigin.CompleteLineageObservation
