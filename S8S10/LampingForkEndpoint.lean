import S8S10.LampingContactAgreement

namespace S8S10.PortOrigin.LampingForkEndpoint

open Lamping AG AG.Readback
open LampingContactReadings (Table)
open LampingProjection (encode address direction)
open LampingPrefixObservation (Stage stageAt)
open LampingRebasedHistory (resume)
open FiniteSourceHistory (initial run)
open LampingLinearPrefix (short environment)
open SourceMarkSubstitution (lift)
open LampingForkSourceSquare (forkStage forkCells)
open LampingProducerPorts (event binderEvent)

theorem fork_inputs (found : forkStage t moves net s key = some st) :
    ∃ p u fork q z F G, event net s key.1 = some (p,u) ∧ DynamicBinderPorts.decode net key.2 = some (.fork fork) ∧
      binderEvent s fork.owner = some (q,z) ∧
      LampingProjection.familyAt (encode t) moves (p.map direction) = some F ∧
      LampingProjection.familyAt (encode t) moves (q.map direction) = some G ∧
      st = ⟨s,u,z,LampingPrefixObservation.tail (encode s.erase) (p.map direction) (encode u.erase) F G,
        LampingPrefixObservation.tail (encode s.erase) (q.map direction) (encode z.erase) G F⟩ := by
  obtain ⟨⟨p,u⟩,ev,tail⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨tag,decoded,rest⟩ := Option.bind_eq_some_iff.mp tail
  cases tag with
  | fork fork =>
    obtain ⟨⟨q,z⟩,b,afterB⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨f,cf,afterF⟩ := Option.bind_eq_some_iff.mp afterB
    obtain ⟨g,cg,eq⟩ := Option.bind_eq_some_iff.mp afterF
    cases eq
    exact ⟨p,u,fork,q,z,f,g,ev,decoded,b,cf,cg,rfl⟩
  | _ => contradiction

/-- Select the two source beta events independently. The old interpretation
    is not an input, even when the producer-cut reader would return empty cells. -/
def FromHistory (t : Term) (pre post : List Lambda.Path) (g : Net Tag) (key : ProducerBindingTransport.Key)
    (st : Stage) : Prop :=
  ∃ raw s, run (initial t) (pre.map address) = some raw ∧ lift (environment raw) (short raw) = raw ∧
    run (short raw) (post.map address) = some s ∧ forkStage t (pre ++ post) g s key = some st

theorem fork_origin (seen : FromHistory t pre post net key st) :
    ∃ fork, DynamicBinderPorts.decode net key.2 = some (.fork fork) := by
  obtain ⟨_,_,_,_,_,found⟩ := seen
  obtain ⟨_,_,fork,_,_,_,_,_,decoded,_⟩ := fork_inputs found
  exact ⟨fork,decoded⟩

/-- The same producer can be found by the existing source-word audit.
    Only the before-state is reused. The second beta and the joined term may differ. -/
theorem audited_prefix (seen : FromHistory t pre post net key st) :
    ∃ old, resume t pre post net key = some old ∧ forkStage t (pre ++ post) net old.before key = some st := by
  obtain ⟨raw,s,head,restore,tail,found⟩ := seen
  obtain ⟨p,u,_,_,_,F,_,left,decoded,_,cf,_,_⟩ := fork_inputs found
  let xs := LampingPrefixObservation.tail (encode s.erase) (p.map direction) (encode u.erase) F F
  refine ⟨⟨s,u,u,xs,xs⟩,?_,found⟩
  simp [resume,head,restore,guard,tail,stageAt,LampingJoinedPorts.events,left,decoded,cf,xs]

/-- Flatency replays both selected families to a single reachable graph at
    the exact endpoint computed by the fork's two residual histories. -/
theorem reachable (ct : t.Closed) (legal : LampingContactAudit.Legal t (pre ++ post))
    (seen : FromHistory t pre post net key st) :
    ∃ v, st.endpoint = some v ∧ ∃ target : ActualNet (Boundary (encode t)),
      GraphReachable (ActualNet.initial (encode t)) target ∧ Matches target.net (.inl ()) (encode v) := by
  obtain ⟨raw,s,head,restore,tail,found⟩ := seen
  obtain ⟨p,u,_,q,z,F,G,left,_,right,cf,cg,rfl⟩ := fork_inputs found
  obtain ⟨mid,past,whole,paths⟩ := legal
  obtain ⟨_,ran,endpoint⟩ := LampingProjection.replay_history past.derivation.valid
    (congrArg LampingProjection.encode (FiniteSourceHistory.initial_erase t))
  have full : run (initial t) ((pre ++ post).map address) = some (lift (environment raw) s) := by
    rw [List.map_append,FiniteSourceHistory.run_append,head,Option.bind_some]
    exact (congrArg (fun a => run a (post.map address)) restore.symm).trans
      (by rw [SourceMarkSubstitution.run_eq,tail]; rfl)
  rw [paths] at ran
  cases Option.some.inj (full.symm.trans ran)
  rw [SourceMarkSubstitution.erase] at endpoint
  subst mid
  have hp := LampingProjection.beta_at (LampingProducerPorts.event_source left).choose_spec.2.2
  have hq := LampingProjection.beta_at (LampingProducerPorts.binderEvent_source right).2
  obtain ⟨fl,gr,_,atF,atG,w,_,_⟩ := LampingJoinedPorts.current_window
    ((LampingProjection.index_scoped t 0).mpr ct) whole hp hq
  rw [paths] at atF atG
  cases Option.some.inj (atF.symm.trans cf)
  cases Option.some.inj (atG.symm.trans cg)
  obtain ⟨v,atV,eq⟩ := LampingPrefixObservation.window_endpoint (s := s) w
  exact ⟨v,atV,w.graph,w.reachable,eq.symm ▸ w.matching⟩

/-- On every matching graph, a fork cell is precisely a lexical wire whose
    positive port accepts it and whose variable descends from the original
    source use selected by the negative fork arm. -/
theorem all_graphs {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    {graph : Graph.Net signature N B W} {root : B} {st : Stage}
    (atU : st.endpoint = some u) (matching : Matches graph root (encode u)) :
    (∃ ws, forkCells net key st x y = some ws ∧ (v,b) ∈ ws) ↔
      (∃ es, LampingBindingCursor.LexicalLoop graph root v b es) ∧
      ∃ fork pos use, DynamicBinderPorts.decode net key.2 = some (.fork fork) ∧
        LampingProducerPorts.positive net st.left key.1 x = some pos ∧
        LampingProducerPorts.variableAddress st.before (fork.uses.get y) = some use ∧
        LampingJoinedPorts.accepts st.before st.left pos st.leftTail v b = true ∧
        LampingForkSourceSquare.sourceUse st v b = some use := by
  rw [← LampingBindingCursor.binding_iff matching]
  cases decoded : DynamicBinderPorts.decode net key.2 with
  | none => simp [forkCells,decoded]
  | some tag =>
    cases tag with
    | fork fork =>
      cases pos : LampingProducerPorts.positive net st.left key.1 x <;>
        cases use : LampingProducerPorts.variableAddress st.before (fork.uses.get y) <;>
        simp [forkCells,decoded,pos,use,atU,LampingJoinedPorts.mem_boundRows]
    | _ => simp [forkCells,decoded]

namespace Counterexample
open LampingReadingObstructions.EmptyDiagonal (source contact pair closed)
private abbrev g := contact.initialNet

/-- This failure ranges over all permitted finite source cuts and Lamping
    graphs at the named native contact, even though this source diverges. -/
theorem producer_invisible (base : r.initialNet = g) (named : ProducerBindingTransport.key r p n = some pair) :
    ¬ LampingContactAgreement.Observed closed r p n xs i j := by
  intro obs
  obtain ⟨key,pre,post,st,id,_,ran,rfl⟩ := LampingContactAgreement.source_contact obs
  cases Option.some.inj (named.symm.trans id)
  let empty (st : Stage) := decide (∀ x y, ((st.cells g pair x y).getD []) = [])
  have audited : LampingRebasedHistory.audit source g pair 2 empty = true := by decide +kernel
  have valid := of_decide_eq_true (p := ∀ x y, ((st.cells g pair x y).getD []) = [])
    (LampingRebasedHistory.all_splits audited (base ▸ ran))
  obtain ⟨y,ws,cell,nonempty⟩ := LampingContactAgreement.recorded_wire obs false
  rw [base] at cell
  exact nonempty (by simpa [cell] using valid false y)

/-- The negative fork's own beta gives four lexical bindings and joins at
    omega for every exposed source history, independently of physical IDs. -/
theorem own_histories (seen : FromHistory source pre post g pair st) :
    st.endpoint = some ReferenceExamples.omega ∧ forkCells g pair st = LampingForkSourceSquare.cells := by
  obtain ⟨old,ran,fork⟩ := audited_prefix seen
  let test (ps : List Lambda.Path) (old : Stage) :=
    (forkStage source ps g old.before pair).all fun own =>
      own.endpoint == some ReferenceExamples.omega && decide (∀ x y, forkCells g pair own x y = LampingForkSourceSquare.cells x y)
  have audit : LampingRebasedHistory.auditHistory source g pair 2 test = true := by decide +kernel
  have yes := LampingRebasedHistory.all_histories audit ran
  simp only [test,fork,Option.all_some,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  exact ⟨yes.1,funext fun x => funext fun y => yes.2 x y⟩

theorem exists_history : ∃ st, FromHistory source [] [] g pair st := by
  let s := initial source
  let st := (forkStage source [] g s pair).get (by decide +kernel)
  exact ⟨st,s,s,rfl,by decide +kernel,by decide +kernel,(Option.some_get _).symm⟩

theorem graph_for_each_history (legal : LampingContactAudit.Legal source (pre ++ post))
    (seen : FromHistory source pre post g pair st) :
    BindingChoice.select (forkCells g pair st) = some false ∧
    ∃ target : ActualNet (Boundary (encode source)), GraphReachable (ActualNet.initial (encode source)) target ∧
      Matches target.net (.inl ()) (encode ReferenceExamples.omega) ∧ ∀ x y, ∃ es,
      LampingBindingCursor.LexicalLoop target.net (.inl ()) (LampingForkSourceSquare.variableAt x y)
        (LampingForkSourceSquare.binder x) es := by
  obtain ⟨atOmega,rows⟩ := own_histories seen
  obtain ⟨_,atV,target,path,matchΩ⟩ := reachable closed legal seen
  cases Option.some.inj (atV.symm.trans atOmega)
  refine ⟨by rw [rows]; decide +kernel,target,path,matchΩ,fun x y => ?_⟩
  apply (fun h => ((all_graphs (net := g) (key := pair) (x := x) (y := y) atOmega matchΩ).mp h).1)
  rw [rows]
  exact ⟨_,rfl,.head _⟩

theorem own_requires_comm (seen : FromHistory source pre post g pair st)
    (graph : LampingBindingExperiment.State (encode source))
    (read : LampingContactAgreement.readState closed graph ReferenceExamples.omega (forkCells g pair st) = some (i,j)) :
    i ≠ j := by
  rw [(own_histories seen).2] at read
  intro same
  have dia := (LampingContactAgreement.classified_state closed graph read).mp same
  exact Bool.noConfusion (dia false true _ rfl (by decide))

theorem agrees_with_adequacy (adequate : ReferenceAdequate meaning o obs)
    (seen : FromHistory source pre post g pair st) (graph : LampingBindingExperiment.State (encode source))
    (read : LampingContactAgreement.readState closed graph ReferenceExamples.omega (forkCells g pair st) = some (i,j)) :
    decide (i = j) = o contact 12 9 := by
  simp [own_requires_comm seen graph read,LampingReadingObstructions.EmptyDiagonal.adequate_requires_comm adequate]

#guard [ [[.arg,.body],[]], [[],[.fn,.body]] ].all fun ps => Id.run do
  let some st := forkStage source [] g (initial source) pair | return false
  let some u := st.endpoint | return false
  let some graph := LampingBindingExperiment.run source closed ps | return false
  return LampingContactAgreement.readState closed graph u (forkCells g pair st) == some (0,1)

end Counterexample
end S8S10.PortOrigin.LampingForkEndpoint
