import S8S10.FrozenDiscardComponentsIso
import S8S10.DisjointNativeReductionTrace
import S8S10.DiscardedNativeSuffix
import S8S10.SourceNormalAcceptance
import S8S10.IdentitySpineSeeds

namespace S8S10.PortOrigin.DiscardedArgumentReference

open DiscardedSourceHistories (program)
open FrozenHeadBeta (afterBeta rotationEvent betaEvent)
open CompleteKeyReference (reader Reports)
open CompleteKeySpecification (Halt)
open FrozenResidualTransfer (observation)
open Schedule (Trace MaximalRun Unlabelled)
open SourceTableSemantics (Fires)
open IdentityOperandTransport (FanFreeResult)
open LampingReferenceTraces (AnyFire)
open LampingProjection (encode)

theorem closed (cb : b.Closed) (ca : a.Closed) : (program b a).Closed :=
  FrozenDiscardComponents.closedSource cb ca

/-- Two head interactions and the exact cleanup cost of the closed operand. -/
def overhead (a : Term) := 4 + 3 * FrozenGarbage.applications a + 2 * FrozenGarbage.unusedBinders a

/-- The representative can retain a nonempty log. Its whole bare graph,
    including disconnected parts, is that of the body after this prefix. -/
theorem cleanup (cb : b.Closed) (ca : a.Closed) (o : Oracle) :
    ∃ fs r, Trace (RefFire o) fs (refInit allLAPP (program b a)) r ∧
      graphOf r.net = graphOf (compileRoot allLAPP b) ∧
      (∀ f ∈ fs, f.action.pairing = none) ∧ fs.length = overhead a := by
  obtain ⟨dead,live,whole,apart,deadEq,liveEq,deadDecl,liveDecl⟩ := FrozenDiscardComponents.components cb ca
  have head_ := (FrozenHeadBeta.trace o (closed cb ca)).1
  have wf := FixedReference.wellFormed_trace (compileRoot_wellFormed allLAPP _ (closed cb ca)) head_
  obtain ⟨suffix,r,tail,graph,plain,cost⟩ :=
    DisjointNativeReduction.clear o wf whole apart deadDecl liveDecl deadEq ca
  refine ⟨_,r,head_.append tail,graph.trans liveEq,?_,?_⟩
  · intro f mem
    rcases List.mem_append.mp mem with early | later
    · rcases List.mem_cons.mp early with rfl | late
      · rfl
      · obtain rfl := List.mem_singleton.mp late
        rfl
    · exact plain f later
  · rw [List.length_append,cost,FrozenGarbage.source_cost ca]
    change 2 + (2 + 3 * _ + 2 * _) = 4 + 3 * _ + 2 * _
    omega

/-- Every finite raw body prefix has a raw run of the original compiled
    source with the corresponding pointed sites and the exact extra work.
    This applies to prefixes on divergent bodies and to mixed ANN/COMM runs. -/
theorem native (cb : b.Closed) (ca : a.Closed)
    (path : Trace AnyFire fs (refInit allLAPP b) u) :
    ∃ pre suffix z, Trace AnyFire (pre ++ suffix) (refInit allLAPP (program b a)) z ∧
      pre.length = overhead a ∧ suffix.map observation = fs.map observation ∧ graphOf z.net = graphOf u.net := by
  obtain ⟨pre,r,front,eq,_,len⟩ := cleanup cb ca (FixedReference.oracle false)
  have wf := FixedReference.wellFormed_trace (compileRoot_wellFormed _ _ (closed cb ca)) front
  obtain ⟨hs,z,tail,events,last⟩ := DiscardedNativeSuffix.raw path wf eq.symm
  exact ⟨pre,hs,z,(LampingReferenceTraces.forget front).append tail,len,events,last.symm⟩

private theorem admit (tr : Trace (RefFire o) fs r s) (plain : ∀ f ∈ fs, f.action.pairing = none) :
    Trace (Fires R t) fs r s := by
  induction tr with
  | nil => exact .nil
  | cons one _ ih =>
    exact .cons (SourceTableSemantics.of_justified one (fun _ h => by
      rw [plain _ List.mem_cons_self] at h; contradiction))
      (ih (fun f h => plain f (List.mem_cons_of_mem _ h)))

/-- Instantiate the source next-beta obligation under the selected report
    relation. The remaining premise is a four-port origin correspondence
    after cleanup. The proof selects the new native suffix itself. -/
theorem inverse_beta (cb : b.Closed) (ca : a.Closed) (one : Halt D allLAPP b fs u)
    (ports : ∀ {ps r}, Trace (Fires (reader D) (program b a)) ps (refInit allLAPP (program b a)) r →
      graphOf r.net = graphOf (compileRoot allLAPP b) → (∀ f ∈ ps, f.action.pairing = none) →
      ps.length = overhead a → DiscardedNativeSuffix.Ports (reader D) b a r) :
    (program b a).nextBeta = some b ∧ ∃ gs z, Halt D allLAPP (program b a) gs z ∧
      gs.length = overhead a + fs.length ∧ graphOf z.net = graphOf u.net := by
  obtain ⟨pre,r,front,eq,free,len⟩ := cleanup cb ca (FixedReference.oracle false)
  have prefixRun := admit (R := reader D) (t := program b a) front free
  have wf := FixedReference.wellFormed_trace (compileRoot_wellFormed _ _ (closed cb ca)) front
  obtain ⟨gs,z,suff,events,last⟩ := DiscardedNativeSuffix.reported (ports prefixRun eq free len) wf eq.symm one.1
  obtain ⟨_,bodyTrace⟩ := FiniteNativeReplay.fixed one.1
  obtain ⟨_,wrapTrace⟩ := FiniteNativeReplay.fixed suff
  have stopped := DiscardedNativeSuffix.stopped (FixedReference.wellFormed_trace (compileRoot_wellFormed _ _ cb) bodyTrace)
    (FixedReference.wellFormed_trace wf wrapTrace) last one.2
  have cost : gs.length = fs.length := by simpa using congrArg List.length events
  exact ⟨DiscardedSourceHistories.next cb a,_,z,⟨prefixRun.append suff,stopped⟩,by simp [len,cost],last.symm⟩

theorem fan_free (cb : b.Closed) (ca : a.Closed) (body : FanFreeResult (graphOf (compileRoot allLAPP b)) v n) :
    FanFreeResult (graphOf (compileRoot allLAPP (program b a))) v (overhead a + n) := by
  obtain ⟨pre,r,front,eq,free,len⟩ := cleanup cb ca (FixedReference.oracle false)
  exact len ▸ body.prepend (compileRoot_wellFormed _ _ (closed cb ca)) front free eq

/-- Transfer a fan-free body certificate to all public schedules of a closed
    discard. The body may itself contain reducible subterms. -/
theorem all_schedules (D : Reports) (cb : b.Closed) (ca : a.Closed)
    (body : FanFreeResult (graphOf (compileRoot allLAPP b)) v n)
    (sched : MaximalRun (Unlabelled (Fires (reader D) (program b a))) (refInit allLAPP (program b a)) out) :
    ∃ z, out = some (overhead a+n,z) ∧ ReadsRoot z.net v := by
  have cert := fan_free cb ca body
  have wf := compileRoot_wellFormed allLAPP _ (closed cb ca)
  let o := FixedReference.oracle false
  have agree : SourceAllowedRuns.AgreesFrom (refInit allLAPP (program b a))
      (Fires (reader D) (program b a)) (RefFire o) := by
    intro j r prior f s
    obtain ⟨gs,pr,_⟩ := prior.labels
    have quiet := (cert.no_exposed wf pr).2
    constructor
    · rintro ⟨⟨_,edge⟩,_⟩
      exact SourcePrefixReplay.switch_step edge (fun _ h => (quiet _ _ (SourcePrefixReplay.fan_active edge h)).elim)
    · intro edge
      exact SourceTableSemantics.of_justified edge (fun _ h => (quiet _ _ (SourcePrefixReplay.fan_active edge h)).elim)
  obtain ⟨z,_,outEq,_,_,_,rd⟩ := cert.maximal_exact wf ((SourceAllowedRuns.AgreesFrom.maximal agree).mp sched)
  exact ⟨z,outEq,rd⟩

/-- For every already-normal closed body, all source-admitted maximal native
    schedules compute the same exact length and read the actual needed graph
    result, for any report and arbitrary discarded closed operand. -/
theorem normal (D : Reports) (cb : b.Closed) (ca : a.Closed) (nf : b.normal = true) :
    ∃ n ≤ 6 * (compileRoot allLAPP b).nodes.length,
      (∃ fs z, Halt D allLAPP (program b a) fs z ∧ fs.length = overhead a + n) ∧
      ∀ {out}, MaximalRun (Unlabelled (Fires (reader D) (program b a))) (refInit allLAPP (program b a)) out →
        ∃ z, out = some (overhead a + n,z) ∧ ReadsRoot z.net b ∧
          ∃ h, NeededResultSpec.result (closed cb ca) h = encode b := by
  obtain ⟨n,bound,cert⟩ := IdentitySpineSeeds.normal cb nf allLAPP
  have saved := fan_free cb ca cert
  have wf := compileRoot_wellFormed allLAPP _ (closed cb ca)
  obtain ⟨fs,z,tr,halt,free,len,_⟩ := saved.realize (r := refInit allLAPP (program b a)) wf
  refine ⟨n,bound,⟨fs,z,⟨admit tr free,(ref_terminal_iff _ _).mp halt⟩,len⟩,?_⟩
  intro out sched
  obtain ⟨z,outEq,reads⟩ := all_schedules D cb ca cert sched
  have nativeNF := (DiscardedSourceHistories.normalForm cb a b).mpr ⟨.refl _,nf⟩
  exact ⟨z,outEq,reads,(NeededResultSpec.graph_result_iff (closed cb ca)).mp
    ((LampingProjection.lampingResult_iff (closed cb ca)).mpr nativeNF)⟩

end S8S10.PortOrigin.DiscardedArgumentReference
