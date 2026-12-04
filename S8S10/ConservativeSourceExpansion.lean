import S8S10.ConservativeProducerExpansion
import S8S10.SourceTraceDecisions

namespace S8S10.PortOrigin.ConservativeSourceExpansion

open CompiledSiteNames (termIndex)
open CompleteKeyReference (Reports reader)
open CompleteKeyDecisions (Selects)
open CompleteKeySpecification (Halt)
open CompleteKeyTraceCoverage (Checked fan)
open SourceTraceDecisions (Unambiguous)
open ConservativeProducerRoot (graft lifted)
open ConservativeProducerExpansion (mapEvent graph choice log)
open Schedule (Trace)
open IdentityOperandReduction (program)

private theorem index_match (A B : Placement) (t : Term) (path sink) (s : Compiler.Builder)
    (ok : SourcePlacementRecovery.Agrees A B path t) :
    termIndex A path sink s t = termIndex B path sink s t := by
  induction t generalizing path sink s with
  | var => rfl
  | lam b ih => simp only [termIndex,ih _ _ _ ok,SourcePlacementRecovery.emit_eq b _ _ _ ok]
  | app f x hf hx =>
    simp only [termIndex,ok.1,hf _ _ _ ok.2.1,SourcePlacementRecovery.emit_eq f _ _ _ ok.2.1,hx _ _ _ ok.2.2]

/-- The canonical placement recovered by the reference gives exactly the
    compiler's names, even on addresses which are not applications. -/
theorem recovered (A : Placement) (ct : t.Closed) :
    CompleteKeySpecification.seed A t = CompiledSiteNames.seed A t := by
  let B := SourcePlacementRecovery.fromGraph (compileRoot A t)
  have agree := SourcePlacementRecovery.agrees A ct
  have registry : CompiledSiteNames.index B t = CompiledSiteNames.index A t := by
    unfold CompiledSiteNames.index
    rw [index_match _ _ t _ _ _ agree]
  have transport {X Y : Placement} (ok : SourcePlacementRecovery.Agrees X Y [] t) :
      compileRoot X t = compileRoot Y t := by simp only [compileRoot,rootFragment,SourcePlacementRecovery.emit_eq t _ _ _ ok]
  have same : compileRoot B t = compileRoot A t := transport agree
  funext i tag
  change CompiledSiteNames.seed B t i tag = _
  simp only [CompiledSiteNames.seed,CompiledSiteNames.resolve,registry,same]

def graftKey (k : CompleteMeetingKeys.Key) : CompleteMeetingKeys.Key := (graft k.1,graft k.2)

/-- An obligation on source reports, restricted to the actual operand fan
    events. It does not require any native execution of the wrapper. -/
def GraftReports (D : Reports) (t : Term) (fs : List Frame) : Prop :=
  ∀ k d, fan k d ∈ log t [] fs → ∀ b,
    Selects D (program t) (compileRoot allLAPP (program t)) (graftKey k) b ↔ d = b

private theorem preimage {e : ProducerEventDiamond.Event (TotalProducerPolicy.Record CompiledSiteNames.Name) Empty}
    (eq : mapEvent e = fan k d) :
    ∃ j, e = fan j d ∧ k = graftKey j := by
  obtain ⟨p,n,c⟩ := e
  cases p with
  | manager _ m => exact nomatch m
  | core a p =>
    cases n with
    | manager _ m => exact nomatch m
    | core b n =>
      cases p with
      | none => cases eq
      | some x =>
        cases n with
        | none => cases congrArg ProducerEventDiamond.Event.neg eq
        | some y =>
          obtain ⟨xl,yl⟩ := k
          change ProducerEventDiamond.Event.mk (.core a (some (graft x))) (.core b (some (graft y))) c =
            ⟨.core .dupPos (some xl),.core .dupNeg (some yl),_⟩ at eq
          cases eq
          exact ⟨(x,y),rfl,rfl⟩

private def head (t : Term) := [FrozenHeadBeta.rotationEvent (.var 0) t,FrozenHeadBeta.betaEvent (.var 0) t]

private theorem skip_head (t : Term) (k : CompleteMeetingKeys.Key) (d : Bool) :
    fan k d ∉ log (program t) [] (head t) := by
  intro mem
  rcases List.mem_cons.mp mem with h | tl
  · have := congrArg (fun e => e.charge.commit) h
    change some (actionOf .dupPos .dupNeg d) = some (actionOf .lapp .nfrcNeg false) at this
    cases this
  · rcases List.mem_singleton.mp tl with e
    have := congrArg (fun e => e.charge.commit) e
    change some (actionOf .dupPos .dupNeg d) = some (actionOf .lam .app false) at this
    cases this

/-- One instance of conservative inverse beta for the source-report reader.
    Transfer at the finite list of operand events suffices even when the
    relation is partial elsewhere. The two header firings are fan-free. -/
theorem identity (ct : t.Closed) (one : Halt D allLAPP t fs u) (ok : Unambiguous D allLAPP t fs)
    (reports : GraftReports D t fs) :
    ∃ hs v, Halt D allLAPP (program t) hs v ∧ Checked D allLAPP (program t) hs ∧
      hs.length = fs.length+2 ∧ graphOf v.net = graphOf u.net := by
  let pick := CompleteKeyDecisions.choose D t (compileRoot allLAPP t)
  have small : CompleteKeyDecisions.fixed D allLAPP t = choice t pick := by
    change TotalProducerPolicy.oracle _ (CompleteKeySpecification.seed allLAPP t) pick = _
    rw [recovered allLAPP ct]
  have raw := small ▸ (SourceTraceDecisions.policy_free ct one ok).1
  obtain ⟨gs,v,suffix,_,books,len,bare⟩ := ConservativeProducerExpansion.suffix ct raw
  have cw : (program t).Closed := IdentityNormalDriver.source_closed ct
  have prefixRun := (FrozenHeadBeta.trace (choice (program t) (lifted pick)) cw).1
  have full : Trace (RefFire (choice (program t) (lifted pick))) (head t ++ gs) (refInit allLAPP (program t)) v :=
    prefixRun.append suffix
  have checked : Checked D allLAPP (program t) (head t ++ gs) := by
    intro k d mem
    rw [recovered _ cw] at mem
    have combine : log (program t) [] (head t ++ gs) =
        log (program t) [] (head t) ++ log (program t) (FrozenHeadBeta.afterBeta (.var 0) t).past gs :=
      TotalProducerJoin.events_append prefixRun gs
    change fan k d ∈ log (program t) [] (head t ++ gs) at mem
    rw [combine,books,List.mem_append] at mem
    obtain ⟨e,hit,eq⟩ := List.mem_map.mp (mem.resolve_left (skip_head t k d))
    obtain ⟨old,rfl,rfl⟩ := preimage eq
    exact reports old d hit
  have stop : NoActivePair nativeSignature v.net := by
    let o := FixedReference.oracle false
    have w := FixedReference.wellFormed_trace (compileRoot_wellFormed allLAPP t ct) raw
    have w' := FixedReference.wellFormed_trace (compileRoot_wellFormed allLAPP _ cw) full
    have same : FixedReference.state v w' = FixedReference.state u w := Subtype.ext bare
    have h := (FixedReference.terminal_iff w false).mpr ((ref_terminal_iff o u).mpr one.2)
    exact (ref_terminal_iff o v).mp ((FixedReference.terminal_iff w' false).mp (same ▸ h))
  have normal : Trace (RefFire (CompleteKeyTraceCoverage.policy allLAPP (program t) (lifted pick))) (head t ++ gs)
      (refInit allLAPP (program t)) v := by
    unfold CompleteKeyTraceCoverage.policy
    rw [recovered _ cw]
    exact full
  have source := (SourceAllowedRuns.AgreesFrom.traces
    (CompleteKeyTraceCoverage.agreement (A := allLAPP) (pick := lifted pick) cw normal stop checked) .nil).mpr normal
  exact ⟨_,v,⟨source,stop⟩,checked,by simp [head,len],bare⟩

/-- A test stated entirely on finite source histories and the four
    auxiliary ports. The two source scripts and their concrete marks may
    differ. Each cell must retain definedness and the presence of a binding.
    This test makes no reference to the chosen patch or wrapper execution. -/
def PortTransport (D : Reports) (t : Term) (fs : List Frame) : Prop :=
  ∀ k, (∃ d, fan k d ∈ log t [] fs) → ∀ xs w, D t (compileRoot allLAPP t) k xs w →
    ∃ ys z, D (program t) (compileRoot allLAPP (program t)) (graftKey k) ys z ∧
      (∀ i j, (z i j).isSome = (w i j).isSome) ∧
      ∀ i j, BindingChoice.binding z i j ↔ BindingChoice.binding w i j

theorem reports_of_ports (ct : t.Closed) (small : Checked D allLAPP t fs)
    (unique' : SourceTraceDecisions.Consistent D (program t) (compileRoot allLAPP (program t)))
    (ports : PortTransport D t fs) : GraftReports D t fs := by
  intro k d mem b
  have actual : fan k d ∈ TotalProducerPolicy.events (compileRoot allLAPP t) (CompleteKeySpecification.seed allLAPP t) [] fs := by
    rw [recovered allLAPP ct]
    exact mem
  obtain ⟨xs,w,rd,pick⟩ := (small k d actual d).mpr rfl
  obtain ⟨ys,z,rd',defined,rel⟩ := ports k ⟨d,mem⟩ xs w rd
  obtain ⟨known,law⟩ := (BindingChoice.select_eq_some_iff w d).mp pick
  have eq : BindingChoice.binding z = BindingChoice.binding w := funext (fun i => funext (fun j => propext (rel i j)))
  have selected : Selects D (program t) (compileRoot allLAPP (program t)) (graftKey k) d := by
    refine ⟨ys,z,rd',(BindingChoice.select_eq_some_iff ..).mpr ⟨fun i j => (defined i j).trans (known i j),?_⟩⟩
    rwa [eq]
  exact ⟨unique' selected,fun h => h ▸ selected⟩

/-- For a consistent report family, the four-cell test on a single witness
    implies this instance of native backwards closure under source nextBeta. -/
theorem inverse_beta (ct : t.Closed) (one : Halt D allLAPP t fs u)
    (little : SourceTraceDecisions.Consistent D t (compileRoot allLAPP t))
    (big : SourceTraceDecisions.Consistent D (program t) (compileRoot allLAPP (program t)))
    (ports : PortTransport D t fs) :
    (program t).nextBeta = some t ∧ ∃ hs v, Halt D allLAPP (program t) hs v ∧ Checked D allLAPP (program t) hs ∧
      hs.length = fs.length+2 ∧ graphOf v.net = graphOf u.net := by
  have small := SourceTraceDecisions.checks_of_consistent little one.1
  exact ⟨rfl,identity ct one ((SourceTraceDecisions.checks one.1).mp small) (reports_of_ports ct small big ports)⟩

end S8S10.PortOrigin.ConservativeSourceExpansion
