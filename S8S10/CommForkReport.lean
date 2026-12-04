import S8S10.CommForkRecognition

namespace S8S10.PortOrigin.CommForkReport

open CommForkRecognition (Site Exposed site check)
open CommResidualPorts (out auxiliary Labels)
open Development (Marked)
open FiniteSourceHistory (initial run step)
open SourceReportSchedules (Reports reader)
open ProducerBindingTransport (Key key)
open Lamping
open LampingProjection (encode AccessBinds)
open LampingCheckpointWires (seed)

abbrev table (g : Net Tag) (k : Key) (s : Marked) := CommResidualPorts.read g k.1 k.2 s

/-- Both views of a residual wire remember the exact pre-interaction list.
    The source-successor check has already filtered possible nonbindings. -/
def Exact (g : Net Tag) (k : Key) (s : Marked) (i j : Bool) (ws : Labels) : Prop :=
  table g k s i j = some ws ∧
  auxiliary g (out k.1 k.2 i.toNat) j = some ws ∧
  auxiliary g (out k.1 k.2 (2+j.toNat)) i = some ws ∧
  ∀ x b, (x,b) ∈ ws → VariablePortReference.owner s x = some b

/-- Recover the source event and both requests from the checked history.
    This proof is independent of any choice at the current contact. -/
theorem model (valid : Exposed g t a) :
    ∃ (s : Marked) (d e : Compiler.CompiledForks.Origin) (q r : GroupedRequestOrigins.Request)
      (id cid : Nat) (o : FrozenSocketOrigins.Origin) (actual payload : Term),
      FirstForkBinding.Event (SourcePlacementRecovery.fromGraph g) t id d q a.cut a.inner actual payload s ∧
      Compiler.CompiledForks.rootLookup (SourcePlacementRecovery.fromGraph g) t cid = some e ∧
      GroupedRequestMachine.rootRequest (SourcePlacementRecovery.fromGraph g) t cid = some r ∧
      e.owner = FirstForkBinding.object a.cut a.inner ∧
      FrozenSocketOrigins.locate g a.key.1 = some o ∧ o.request = some q ∧
      FrozenSocketOrigins.locate g a.key.2 = some (.object (.splitter r)) := by
  obtain ⟨id,res⟩ := valid.callerNode
  obtain ⟨d,q,fork,caller,req,outer⟩ := FirstForkNative.request valid.input res
  obtain ⟨body,actual,payload,red,lam⟩ := valid.syntax_
  have atFn := caller.trans valid.fn
  have fn := (CompiledForkCells.valid_lookup fork).lambda
  rw [atFn,LampingProjection.descend red] at fn
  cases Term.lam.inj (Option.some.inj fn)
  obtain ⟨_,s,_,fire,_⟩ := CompiledForkBeta.initial_fork_copy fork atFn red lam
  have ev : FirstForkBinding.Event _ t id d q a.cut a.inner actual payload s := ⟨fork,req,atFn,red,lam,fire⟩
  obtain ⟨o,r,cid,e,hp,moving,hn,atNeg,rq,owner⟩ := CommForkWalk.decoded valid.input outer valid.path
  have atArg := owner.trans valid.arg
  exact ⟨s,d,e,q,r,id,cid,o,actual,payload,ev,atNeg,rq,atArg,hp,moving,hn⟩

/-- Ordered products come from the two compiler partitions. One successor
    suffices for the crossing and all its newborns regardless of spine length. -/
theorem exposure (valid : Exposed g t a) :
    ∃ s d e, step (initial t) a.cut = some s ∧ BindingChoice.select (table g a.key s) = some false ∧
      ∀ i j, Exact g a.key s i j ((CompilerForkPath.arm d i).flatMap fun v =>
        (CompilerForkPath.arm e j).map (CommResidualBinding.labels d e v)) := by
  obtain ⟨s,d,e,q,r,_,_,_,_,_,ev,atNeg,rq,atArg,hp,moving,hn⟩ := model valid
  refine ⟨s,d,e,ev.fire,CommResidualBinding.choice ev atNeg rq atArg hp moving hn,?_⟩
  intro i j
  rw [← CommResidualBinding.ordered ev.fork ev.req atNeg rq]
  obtain ⟨_,left,right⟩ := CommResidualPorts.wire hp moving hn i j
  exact ⟨CommResidualBinding.total ev atNeg rq atArg hp moving hn i j,left,right,fun _ _ mem =>
    CommResidualBinding.bound ev atNeg rq atArg mem⟩

/-- One reachable Lamping graph for *every* recognized spine at the same
    source cut, including future choices of row, column and rival binder. -/
theorem graph (ct : t.Closed) (fire : step (initial t) cut = some s) :
    ∃ (z : AG.ActualNet (AG.Boundary (encode t))) (steps : List AG.Schema),
      LampingProjection.FirstExposure (encode t) (cut.map LampingProjection.direction) z steps ∧
      AG.GraphTrace (AG.ActualNet.initial (encode t)) z steps ∧
      ∀ a : Site, Exposed g t a → a.cut = cut →
        BindingChoice.select (table g a.key s) = some false ∧
        ∀ i j, ∃ ws, Exact g a.key s i j ws ∧ ∀ x b, (x,b) ∈ ws → ∀ rival,
          (seed s (AccessBinds z.net (.inl ())) x rival ↔ rival = b) := by
  obtain ⟨z,steps,exp,tr,matching⟩ := LampingProjection.realize_first ct fire
  have ran : run (initial t) [cut] = some s := by simp [run,fire]
  have coherent (x b) : seed s (AccessBinds z.net (.inl ())) x b ↔ VariablePortReference.owner s x = some b := by
    simp only [seed,LampingProjection.accessBinds_iff _ _ matching,VariablePortReference.owner_iff ran]
  refine ⟨z,steps,exp,tr,?_⟩
  intro a val same
  obtain ⟨u,_,_,f,sel,each⟩ := exposure val
  cases Option.some.inj ((same ▸ f).symm.trans fire)
  refine ⟨sel,fun i j => ⟨_,each i j,?_⟩⟩
  intro x b mem rival
  rw [coherent,(each i j).2.2.2 x b mem,Option.some.injEq,eq_comm]

end S8S10.PortOrigin.CommForkReport
