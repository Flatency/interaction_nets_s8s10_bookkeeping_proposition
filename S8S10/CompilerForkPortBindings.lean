import S8S10.ProducerForkPorts
import S8S10.ProducerShellNative
import S8S10.LambdaSocketGeometry
import S8S10.LampingBindingCursor

namespace S8S10.PortOrigin.CompilerForkPortBindings

open Source (Addr binderAt subtermAt)
open FiniteSourceHistory (initial)
open SourceForkRequests (Request lookup absolute)
open CompiledSiteNames (Name)
open TotalProducerHistory (Tree)
open ProducerForkPorts (request arm)
open SourcePlacementRecovery (fromGraph)

variable {id : Nat}

/-- The two actual auxiliary wires lead to the two groups in the lexical
    request. This includes interior forks in a compiler binder tree. -/
theorem physical_branches (found : lookup A t id = some q) :
    ∃ d, Compiler.CompiledForks.rootLookup A t id = some d ∧ ∀ side : Bool,
      let child := if side then d.right else d.left
      (compileRoot A t).HasWire (.port id (if side then 2 else 1)) (child.target Prod.snd) ∧
      (if side then q.right else q.left) = absolute d child.uses := by
  obtain ⟨d,atId,valid,_,left,right,_⟩ := SourceForkRequests.lookup_spec found
  refine ⟨d,atId,?_⟩
  intro side
  cases side
  · exact ⟨.inl valid.split.leftWire,left⟩
  · exact ⟨.inl valid.split.rightWire,right⟩

/-- Both compiler and observer can recover the request for every original
    negative fan. The caller supplies only its membership in the input net. -/
theorem input (closed : t.Closed) (live : (id,Tag.dupNeg) ∈ (compileRoot A t).nodes) :
    ∃ (n : Name) (q : Request),
      CompleteMeetingKeys.vertex t (refInit A t) id .dupNeg = some (.input n) ∧
      lookup A t id = some q ∧ request t (compileRoot A t) (.input n) = some q := by
  let g := compileRoot A t
  have pre : Schedule.Steps (RefStep (FixedReference.oracle false)) 0 (refInit A t) (refInit A t) := .nil
  have recovered := SourcePlacementRecovery.compile_recovered (A := A) (r := refInit A t) closed pre
  change compileRoot (fromGraph g) t = g at recovered
  have recoveredLive : (id,Tag.dupNeg) ∈ (compileRoot (fromGraph g) t).nodes := by
    rw [recovered]
    exact live
  obtain ⟨n,seed⟩ := CompiledSiteNames.seed_total recoveredLive
  obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain A t id).mpr live)
  have fork : Compiler.CompiledForks.rootLookup (fromGraph g) t id = Compiler.CompiledForks.rootLookup A t id := by
    simpa only [SourcePlacementRecovery.fork?,RefState.source_of_steps closed pre,Option.bind_some]
      using SourcePlacementRecovery.fork_of_steps closed pre id
  refine ⟨n,q,?_,found,?_⟩
  · change TotalProducerHistory.extract (CompiledSiteNames.seed (fromGraph g) t) g [] id .dupNeg = _
    have mem : (id,Tag.dupNeg) ∈ g.nodes := live
    simp only [TotalProducerHistory.extract,if_pos mem,seed,Option.map_some]
  · change request t g (.input n) = some q
    simp only [request,CompiledSiteNames.seed_resolves seed]
    change lookup (fromGraph g) t id = some q
    simpa only [lookup,fork] using found

private theorem at_input (closed : t.Closed)
    (named : CompleteMeetingKeys.vertex t (refInit A t) id .dupNeg = some tree)
    (read : request t (compileRoot A t) tree = some q) (side : Bool) :
    ProducerForkPorts.map t (compileRoot A t) false tree [] (initial t) side = arm t (initial t) q side := by
  have noShell : ProducerShellPorts.fromTree t (compileRoot A t) false tree = none := by
    cases h : ProducerShellPorts.fromTree t (compileRoot A t) false tree with
    | none => rfl
    | some tickets =>
      obtain ⟨b⟩ := ProducerShellNative.native (positive := false) (o := FixedReference.oracle false) closed
        (r := refInit A t) .nil named h
      have bad := congrArg List.length b.past
      simp [refInit] at bad
      omega
  simp [ProducerForkPorts.map,noShell,read]

private theorem member_owner {side : Bool} (found : lookup A t id = some q)
    (mem : v ∈ (if side then q.right else q.left)) : binderAt t v = some q.owner := by
  apply (SourceForkRequests.truth found).lexical
  cases side
  · exact List.mem_append_left _ mem
  · exact List.mem_append_right _ mem

private theorem initial_wire (bound : binderAt t v = some a) :
    (a ++ [Branch.body]).isPrefixOf v = true ∧
      RepeatedSource.markAt (initial t) v = some ⟨v,[]⟩ := by
  obtain ⟨body,p,path,atLam,atVar⟩ := LexicalSubterm.binder_iff.mp bound
  refine ⟨List.isPrefixOf_iff_prefix.mpr ⟨p,by simpa using path.symm⟩,
    SourceVariableHistory.at_source (a := .var (p.count .body)) ?_⟩
  rw [path,LampingProjection.descend atLam]
  exact atVar

/-- At the empty source history the input binder is present. Each arm is
    resolved, and its accepted lexical wires are exactly its own variables
    with their original binder. The arm itself can ignore the binder argument. -/
theorem arm_bindings (found : lookup A t id = some q) (side : Bool) :
    ∃ accepts, arm t (initial t) q side = some accepts ∧ ∀ v a,
      accepts v a = true ∧ binderAt t v = some a ↔
        v ∈ (if side then q.right else q.left) ∧ a = q.owner := by
  let owners := (LambdaSocketRows.shells (initial t) t ⟨q.owner,[]⟩ []).map Prod.fst
  obtain ⟨d,_,valid,eq,_,_,_⟩ := SourceForkRequests.lookup_spec found
  have lam : subtermAt t q.owner = some (.lam d.body) := eq ▸ valid.lambda
  have present : q.owner ∈ owners := by
    have here := (CompiledForkBeta.initial_subtree t q.owner).trans (congrArg _ lam)
    apply List.mem_map.mpr
    exact ⟨(_,_,_),LambdaSocketGeometry.shell_iff.mpr
      ⟨by simp,here,by simp [LambdaSocketRows.accepts]⟩,rfl⟩
  have ready : owners.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,present⟩
  unfold arm
  change ∃ accepts, (if owners.isEmpty then none else some _) = some accepts ∧ _
  rw [ready]
  refine ⟨_,rfl,?_⟩
  intro v a
  constructor
  · rintro ⟨yes,bound⟩
    have mem : v ∈ (if side then q.right else q.left) := by
      simpa only [(initial_wire bound).2,Option.any_some,List.contains_iff_mem] using (Bool.and_eq_true_iff.mp yes).2
    exact ⟨mem,Option.some.inj (bound.symm.trans (member_owner found mem))⟩
  · rintro ⟨mem,rfl⟩
    have bound := member_owner found mem
    obtain ⟨below,named⟩ := initial_wire bound
    refine ⟨Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨_,present,below⟩,?_⟩,bound⟩
    simpa only [named,Option.any_some,List.contains_iff_mem] using mem

/-- For a real input fork, recover the producer name and the request, and
    identify the complete set of binding edges on each auxiliary. -/
theorem input_bindings (closed : t.Closed) (live : (id,Tag.dupNeg) ∈ (compileRoot A t).nodes) :
    ∃ (n : Name) (q : Request), CompleteMeetingKeys.vertex t (refInit A t) id .dupNeg = some (.input n) ∧
      lookup A t id = some q ∧ ∀ side : Bool, ∃ accepts,
      ProducerForkPorts.map t (compileRoot A t) false (.input n) [] (initial t) side = some accepts ∧
      ∀ v a, accepts v a = true ∧ binderAt t v = some a ↔ v ∈ (if side then q.right else q.left) ∧ a = q.owner := by
  obtain ⟨n,q,named,found,read⟩ := input closed live
  refine ⟨n,q,named,found,?_⟩
  intro side
  rw [at_input closed named read]
  exact arm_bindings found side

/-- In any upstream graph matching this input, the same two auxiliary
    predicates pick the loops to this binder along their respective arms. -/
theorem graph_bindings {N B W : Type} [Lamping.Graph.FiniteNames N]
    [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g : Lamping.Graph.Net Lamping.AG.signature N B W} {root : B}
    (closed : t.Closed) (live : (id,Tag.dupNeg) ∈ (compileRoot A t).nodes)
    (matchesTerm : Lamping.AG.Matches g root (LampingProjection.encode t)) :
    ∃ (n : Name) (q : Request), CompleteMeetingKeys.vertex t (refInit A t) id .dupNeg = some (.input n) ∧
      lookup A t id = some q ∧ (∀ v ∈ q.left, v ∉ q.right) ∧ ∀ side : Bool, ∃ accepts,
      ProducerForkPorts.map t (compileRoot A t) false (.input n) [] (initial t) side = some accepts ∧
      ∀ v a, accepts v a = true ∧ (∃ edges, LampingBindingCursor.LexicalLoop g root v a edges) ↔
        v ∈ (if side then q.right else q.left) ∧ a = q.owner := by
  obtain ⟨n,q,named,found,arms⟩ := input_bindings closed live
  refine ⟨n,q,named,found,(SourceForkRequests.truth found).separate,?_⟩
  intro side
  obtain ⟨accepts,armAt,bindings⟩ := arms side
  exact ⟨accepts,armAt,fun v a => (and_congr_right fun _ => (LampingBindingCursor.binding_iff matchesTerm).symm).trans (bindings v a)⟩

end S8S10.PortOrigin.CompilerForkPortBindings
