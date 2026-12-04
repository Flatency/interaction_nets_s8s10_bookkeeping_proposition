import S8S10.LampingCommCriterion

namespace S8S10.PortOrigin.LampingNeededExpansion

open Lamping
open AG.Readback (NeededGraphState normalizeNeededGraphState)
open LampingProjection (encode)
open Schedule (Trace)
open SourceTableSemantics (Reader Fires)
open ReachableSourceReference (FrozenHalt)

abbrev State (t : Term) := NeededGraphState (Lambda.Labelled.initLabels (encode t))

private theorem closed_start (ct : t.Closed) : Lambda.Closed (Lambda.Labelled.initLabels (encode t)).erase := by
  simpa only [Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct

def start (ct : t.Closed) (has : Lambda.HasNF (encode t)) : State t :=
  NeededGraphState.initial _ (closed_start ct) (by simpa only [Lambda.Labelled.erase_initLabels] using has)

theorem start_term (ct : t.Closed) (has : Lambda.HasNF (encode t)) : (start ct has).term = encode t :=
  ((start ct has).graph.readback_eq_of_matches _ (start ct has).invariant.readbackDomain
    (AG.encode_closed_matches _ (closed_start ct) 0)).trans (Lambda.Labelled.erase_initLabels _)

/-- Flatency's actual next graph after it exposes and fires the selected family. -/
abbrev advance (ct : t.Closed) (s : State t) {p : Lambda.Path} (hit : Lambda.loRedex s.term = some p) :=
  (s.nextOfLO (Lambda.Labelled.init_is_INIT (encode t)) (closed_start ct) hit).val

inductive Prefix (ct : t.Closed) (has : Lambda.HasNF (encode t)) : State t → Prop
  | initial : Prefix ct has (start ct has)
  | step : Prefix ct has s → (hit : Lambda.loRedex s.term = some p) → Prefix ct has (advance ct s hit)

abbrev Reached (R : Reader) (t : Term) (r : RefState) :=
  ∃ fs, Trace (Fires R t) fs (refInit allLAPP t) r

private theorem extend (pre : Reached R t r) (tail : Trace (Fires R t) fs r s) : Reached R t s :=
  let ⟨_,tr⟩ := pre; ⟨_,tr.append tail⟩

/-- While a single graph round is pending, each preparatory native firing
    consumes credit. At a normal graph the same rule accounts for garbage. -/
def Prepare (R : Reader) (t : Term) (linked : Nat → RefState → Prop) (n : Nat) (r : RefState) : Prop :=
  ∃ f u m, Fires R t r f u ∧ m < n ∧ linked m u

/-- Local tests for the frozen compilation. At a reached pair of states, a
    computed graph round can finish with zero or one admitted native firing.
    Other firings strictly decrease a natural number at this graph.
    A successful final test inspects all native principals. -/
structure Lift (R : Reader) {t : Term} (ct : t.Closed) (has : Lambda.HasNF (encode t))
    (accept : State t → RefState → Prop) where
  linked : State t → Nat → RefState → Prop
  initial : ∃ n, linked (start ct has) n (refInit allLAPP t)
  round : ∀ {s n r p}, Prefix ct has s → Reached R t r → linked s n r →
    (hit : Lambda.loRedex s.term = some p) →
    (∃ m u, (u = r ∨ ∃ f, Fires R t r f u) ∧ linked (advance ct s hit) m u) ∨
      Prepare R t (linked s) n r
  normal : ∀ {s n r}, Prefix ct has s → Reached R t r → linked s n r →
    Lambda.loRedex s.term = none →
    (ReferenceCertificate.stopped r.net = true ∧ accept s r) ∨ Prepare R t (linked s) n r

private theorem prepare_until {linked : Nat → RefState → Prop} {goal : RefState → Prop}
    (test : ∀ {k r}, Reached R t r → linked k r → goal r ∨ Prepare R t linked k r)
    (pre : Reached R t r) (ready : linked n r) : ∃ fs s, Trace (Fires R t) fs r s ∧ goal s := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    rcases test pre ready with yes | ⟨f,u,m,fire,smaller,next⟩
    · exact ⟨[],r,.nil,yes⟩
    · obtain ⟨fs,s,tail,out⟩ := ih m smaller (extend pre (.cons fire .nil)) next
      exact ⟨f :: fs,s,.cons fire tail,out⟩

variable {t : Term} {R : Reader} {ct : t.Closed} {has : Lambda.HasNF (encode t)}
  {accept : State t → RefState → Prop}

/-- Extend an actual native prefix through the rest of the very evaluator
    used for the root specification. Its own recursion supplies all graph
    rounds. The suffix includes every subsequent native cleanup firing. -/
theorem Lift.resume (law : Lift R ct has accept) {s : State t} (onRoute : Prefix ct has s)
    (pre : Reached R t r) (ready : law.linked s n r) :
    ∃ fs z, Trace (Fires R t) fs r z ∧ ReferenceCertificate.stopped z.net = true ∧
      accept (normalizeNeededGraphState (Lambda.Labelled.init_is_INIT (encode t)) (closed_start ct) s).val z := by
  induction s using Lamping.AG.Readback.normalizeNeededGraphState.induct (Lambda.Labelled.init_is_INIT _) (closed_start ct)
      generalizing r n with
  | case1 s no =>
    obtain ⟨fs,z,tr,stop,yes⟩ := prepare_until (fun pr link => law.normal onRoute pr link no) pre ready
    rw [Lamping.AG.Readback.normalizeNeededGraphState.eq_def]
    split
    · exact ⟨fs,z,tr,stop,yes⟩
    · rename_i _ found
      cases no.symm.trans found
  | case2 s p hit next =>
    rename_i ih
    obtain ⟨fs,u,tr,m,v,move,aligned⟩ := prepare_until (fun pr link => law.round onRoute pr link hit) pre ready
    have reach : ∃ gs, Trace (Fires R t) gs u v := by
      rcases move with rfl | ⟨f,edge⟩
      · exact ⟨[],.nil⟩
      · exact ⟨[f],.cons edge .nil⟩
    obtain ⟨gs,more⟩ := reach
    have front := tr.append more
    obtain ⟨hs,z,tail,stop,yes⟩ := ih (.step onRoute hit) (extend pre front) aligned
    rw [Lamping.AG.Readback.normalizeNeededGraphState.eq_def]
    split
    · rename_i no
      cases no.symm.trans hit
    · rename_i q found
      cases Option.some.inj (found.symm.trans hit)
      exact ⟨_,z,front.append tail,stop,yes⟩

theorem Lift.halt (law : Lift R ct has accept) :
    ∃ fs z, Trace (Fires R t) fs (refInit allLAPP t) z ∧ ReferenceCertificate.stopped z.net = true ∧
      accept (AG.Readback.normalizeNeededGraph (encode t) ((LampingProjection.index_scoped t 0).mpr ct) has).val z := by
  obtain ⟨n,ready⟩ := law.initial
  exact law.resume .initial ⟨[],.nil⟩ ready

/-- Apply the local rule only beyond the syntax fragments already settled.
    The independently fixed terminal decoder supplies normalizability of
    the contracted term from its admitted whole-net halt. -/
theorem outside_expansion {D : CompleteKeyReference.Reports} {expose : LampingPublicCriterion.TerminalGraph → V}
    {decode : V → AddressReadback.Query}
    (cert : RetainedAddressCriterion.Certifies D expose decode)
    (tests : ∀ {t u : Term} (ct : t.Closed), ¬ LampingCommCriterion.Covered t → t.nextBeta = some u →
      ∀ has : Lambda.HasNF (encode t), Nonempty (Lift (CompleteKeyReference.reader D) ct has (fun _ _ => True))) :
    LampingCommCriterion.OutsideExpansion (CompleteKeyReference.reader D) := by
  rintro t u ct outside step ⟨fs,z,tr,stopped⟩
  have beta := Term.nextBeta_sound step
  have cu := beta.scoped ct
  have stop := (ReferenceCertificate.stopped_iff (FixedReference.oracle false) z).mp stopped
  let h : VisibleTerminalReference.Halt :=
    ⟨u,allLAPP,fs,z,cu,FiniteNativeReplay.forgetReader tr,(ref_terminal_iff _ _).mp stop⟩
  obtain ⟨v,_,nf⟩ := (AddressLampingPaths.certificate_iff cu).mp (cert h tr)
  have source : t.NormalFormOf v := ⟨.step beta nf.1,nf.2⟩
  obtain ⟨lift⟩ := tests ct outside step ⟨encode v,LampingProjection.encode_reduces source.1,
    (LampingProjection.betaNF_encode v).mpr source.2⟩
  obtain ⟨gs,r,path,clear,_⟩ := lift.halt
  exact ⟨gs,r,path,clear⟩

private theorem endpoint_of_short (h : Lambda.ParallelHistory a b) (short : h.length < 1) : a = b := by
  cases h with
  | nil => rfl
  | cons _ rest =>
    change 1 + rest.length < 1 at short
    omega

/-- If the ordinary LO step reaches a normal form immediately, this actual
    graph round already reads it. Flatency's strict shortening under a
    needed parallel step leaves an LO history of length zero. -/
theorem advance_to_normal {s : State t} (same : s.term = encode u)
    (edge : u.nextBeta = some v) (normal : v.normal = true)
    (hit : Lambda.loRedex s.term = some p) : (advance ct s hit).term = encode v := by
  have needed : Lambda.NeededParallelNext (advance ct s hit).term s.term :=
    (s.nextOfLO (Lambda.Labelled.init_is_INIT _) (closed_start ct) hit).property
  rw [same] at needed
  obtain ⟨_,step,r,selected,necessity⟩ := needed
  obtain ⟨q,first,beta⟩ := LampingFrozenCompleteness.selected edge
  let h := Lambda.ParallelHistory.single (Lambda.singleContraction beta)
  have lo : Lambda.LOHistory h := .cons beta first (.nil _)
  have nf := (LampingProjection.betaNF_encode v).mpr normal
  obtain ⟨_,_,_,residual,row⟩ := Lambda.StepProjection.exists_projection step h
  obtain ⟨observed,_,_,_,_,short⟩ := row.exists_shorter_lo_of_needed_selected lo nf r selected necessity
  exact (endpoint_of_short observed short).trans (residual.no_actual_endpoint (fun r _ => nf r))

namespace Discard

open ErasingIdentityPrefix (I source beta spread after resultId)

private inductive Linked (a : Term) : State (source a) → Nat → RefState → Prop
  | initial : s.term = encode (source a) → Linked a s 1 (refInit allLAPP (source a))
  | rotated : s.term = encode (source a) → Linked a s 0 (FrozenHeadBeta.rotated I a)
  | beta : s.term = encode I → Linked a s ((after a).net.wires.length + 2) (beta a)
  | spread : s.term = encode I → Linked a s ((after a).net.wires.length + 1) (spread a)
  | erase : s.term = encode I → ErasureRegion.OnlyErasing r.net → IdentityErasure.AtRoot r.net (resultId a) →
      Linked a s r.net.wires.length r

private theorem plain (edge : RefFire o r f u) (free : f.action.pairing = none) : Fires R t r f u :=
  SourceTableSemantics.of_justified edge fun _ h => by rw [free] at h; contradiction

private def lift (R : Reader) (ca : a.Closed) (has : Lambda.HasNF (encode (source a))) :
    Lift R (ErasingIdentityPrefix.closed ca) has (fun s r => ReadsRoot r.net I ∧ s.term = encode I) where
  linked := Linked a
  initial := ⟨1,.initial (start_term _ _)⟩
  round := by
    intro s n r p _ _ link hit
    cases link with
    | initial current =>
      have rotate := (FrozenHeadBeta.two_firings (FixedReference.oracle false) (ErasingIdentityPrefix.closed ca)).1
      exact .inr ⟨_,_,0,plain rotate rfl,Nat.zero_lt_one,.rotated current⟩
    | rotated current =>
      have fire := (FrozenHeadBeta.two_firings (FixedReference.oracle false) (ErasingIdentityPrefix.closed ca)).2
      have eq := advance_to_normal (ct := ErasingIdentityPrefix.closed ca) current
        (rfl : (source a).nextBeta = some I) rfl hit
      exact .inl ⟨_,_,.inr ⟨_,plain fire rfl⟩,.beta eq⟩
    | beta eq | spread eq | erase eq _ _ => rw [eq] at hit; cases hit
  normal := by
    intro s n r _ pre link no
    cases link with
    | initial current | rotated current => rw [current] at no; cases no
    | beta eq =>
      have fire := ErasingIdentityPrefix.spreadStep (FixedReference.oracle false) ca
      exact .inr ⟨_,_,_,plain fire rfl,Nat.lt_succ_self _,.spread eq⟩
    | spread eq =>
      have fire := ErasingIdentityPrefix.cancelStep (FixedReference.oracle false) ca
      exact .inr ⟨_,_,_,plain fire rfl,Nat.lt_succ_self _,
        .erase eq (FrozenDiscardIdentity.only_erasing ca) (ErasingIdentityPrefix.root_ports ca)⟩
    | erase eq only root =>
      obtain ⟨_,tr⟩ := pre
      obtain ⟨o,raw⟩ := FiniteNativeReplay.fixed tr
      have wf := FixedReference.wellFormed_trace (compileRoot_wellFormed _ _ (ErasingIdentityPrefix.closed ca)) raw
      cases next : ReferenceDriver.next o r with
      | none => exact .inl ⟨(ReferenceCertificate.stopped_iff ..).mpr (ReferenceDriver.next_none.mp next),root.read wf,eq⟩
      | some u =>
        obtain ⟨f,fire⟩ := ReferenceDriver.next_step next
        have one : Trace (RefFire o) [f] r u := .cons fire .nil
        obtain ⟨kept,erasing,_,free,cost⟩ := IdentityErasure.finite root wf only one
        change u.net.wires.length + 1 = r.net.wires.length at cost
        exact .inr ⟨f,u,_,plain fire (free f List.mem_cons_self),by omega,.erase eq erasing kept⟩

/-- A closed discarded operand can diverge. The native demand rotation and
    beta realize the unique needed graph round. From that literal residual,
    native demand propagation and erasure finish with the same root term. -/
theorem after_beta (R : Reader) (ca : a.Closed) :
    let ct := ErasingIdentityPrefix.closed ca
    ∃ (has : Lambda.HasNF (encode (source a))) (hit : Lambda.loRedex (start ct has).term = some []),
      (advance ct (start ct has) hit).term = encode I ∧
      Trace (Fires R (source a)) [FrozenHeadBeta.rotationEvent I a,FrozenHeadBeta.betaEvent I a]
        (refInit allLAPP (source a)) (beta a) ∧
      ∃ fs z, Trace (Fires R (source a)) fs (beta a) z ∧
        ReferenceCertificate.stopped z.net = true ∧ ReadsRoot z.net I := by
  let ct := ErasingIdentityPrefix.closed ca
  have nf := IdentityErasure.source_normal a
  let has : Lambda.HasNF (encode (source a)) :=
    ⟨encode I,LampingProjection.encode_reduces nf.1,(LampingProjection.betaNF_encode I).mpr rfl⟩
  have hit : Lambda.loRedex (start ct has).term = some [] := by rw [start_term]; rfl
  have eq := advance_to_normal (ct := ct) (start_term ct has) (rfl : (source a).nextBeta = some I) rfl hit
  obtain ⟨rotate,fire⟩ := FrozenHeadBeta.two_firings (FixedReference.oracle false) ct
  have path : Trace (Fires R (source a)) [_,_] (refInit allLAPP (source a)) (beta a) :=
    .cons (plain rotate rfl) (.cons (plain fire rfl) .nil)
  obtain ⟨fs,z,suffix,stop,read,_⟩ := (lift R ca has).resume (.step .initial hit) ⟨_,path⟩ (Linked.beta eq)
  exact ⟨has,hit,eq,path,fs,z,suffix,stop,read⟩

end Discard

/-- A reachable fan contact rules out all of the reader-independent
    syntax fragments, even if a different native schedule is proposed. -/
theorem outside_of_live (ct : t.Closed)
    (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit allLAPP t) r)
    (live : HistoryOracle.LiveFan r i j) : ¬ LampingCommCriterion.Covered t := by
  let empty : Reader := fun _ _ _ _ _ _ => False
  have ok : SourceTableSemantics.Compatible empty :=
    ⟨fun _ _ no _ => no.elim,fun _ _ no _ => no.elim,fun _ _ _ _ _ _ _ no => no.elim⟩
  intro covered
  obtain ⟨fs,z,path,stop⟩ := covered.halt empty
  obtain ⟨_,_,_,_,impossible,_⟩ := SourceTableReference.witness_of_halt ok ct path stop pre live
  exact impossible

namespace Duplicate

open FrozenBetaSimulation.LambdaSpine (duplicatedSelf many result self_reported lexicalSearch)
open ReferenceExamples (dupTerm)
open FrontCopyFanHistory (compareRequests)

abbrev value := result 2 dupTerm
private abbrev body := Term.lam (many 2 (.var 0) (.var 1))
abbrev residual := FrozenHeadBeta.afterBeta body dupTerm
def last := Nat.repeat (ReferenceDriver.tick compareRequests) 23 residual
def suffix := last.past.reverse.drop residual.past.reverse.length
def contacts := TraceSourceJoin.contacts residual.past suffix

theorem closed : duplicatedSelf.Closed := by
  simp [duplicatedSelf,FrozenBetaSimulation.LambdaSpine.wrapper,many,dupTerm,Term.Closed,Term.Scoped]

private theorem front : Trace (RefFire compareRequests)
    [FrozenHeadBeta.rotationEvent body dupTerm,FrozenHeadBeta.betaEvent body dupTerm]
    (refInit allLAPP duplicatedSelf) residual := (FrozenHeadBeta.trace compareRequests closed).1

private theorem reported_front (R : Reader) : Trace (Fires R duplicatedSelf)
    [FrozenHeadBeta.rotationEvent body dupTerm,FrozenHeadBeta.betaEvent body dupTerm]
    (refInit allLAPP duplicatedSelf) residual := by
  apply FrozenExpansionTransfer.report_trace front
  intro f atF
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atF
  rcases atF with rfl | rfl <;> rfl

private theorem tail_run : Trace (RefFire compareRequests) suffix residual last := by
  obtain ⟨_,steps⟩ := ReferenceDriver.repeat_prefix compareRequests 23 residual
  obtain ⟨fs,tr,_⟩ := steps.labels
  have log : last.past = fs.reverse ++ residual.past := FixedReference.past_of_trace tr
  simpa only [suffix,log,List.reverse_append,List.reverse_reverse,List.drop_left] using tr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem audit :
    contacts.map (fun c => (c.state.past.length,c.positive,c.negative,c.answer)) =
      [(14,26,9,false),(15,45,36,true),(16,44,37,true)] ∧
    suffix.length = 23 ∧ ReferenceCertificate.stopped last.net = true ∧
    Readback.graphRoot? (graphOf last.net) = some value := by decide +kernel

/-- For any source reader, these three local reports are necessary and
    sufficient for this particular suffix from the native beta residual. -/
theorem suffix_iff (R : Reader) : Trace (Fires R duplicatedSelf) suffix residual last ↔
    ∀ c ∈ contacts, SourceTableSemantics.Justifies R duplicatedSelf c.state c.positive c.negative c.answer :=
  ⟨SourceReportSchedules.explained,SourceTableSemantics.realize tail_run⟩

theorem outside : ¬ LampingCommCriterion.Covered duplicatedSelf := by
  have first : (14,26,9,false) ∈ contacts.map (fun c => (c.state.past.length,c.positive,c.negative,c.answer)) := by
    rw [audit.1]; exact List.mem_cons_self
  obtain ⟨c,atC,_⟩ := List.mem_map.mp first
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached front.steps tail_run c atC
  exact outside_of_live closed pre (TraceContactCommit.realized tail_run c atC).1

/-- For readers supplying the three tables, inverse closure on this input
    is discharged. All other remaining closed inputs retain their original
    hypotheses. -/
theorem expansion_iff (R : Reader)
    (tables : ∀ c ∈ contacts, SourceTableSemantics.Justifies R duplicatedSelf c.state c.positive c.negative c.answer) :
    LampingCommCriterion.OutsideExpansion R ↔
      ∀ {t u : Term}, t.Closed → ¬ LampingCommCriterion.Covered t → t ≠ duplicatedSelf →
        t.nextBeta = some u → FrozenHalt R u → FrozenHalt R t := by
  constructor
  · exact fun expand _ _ ct outside _ => expand ct outside
  · intro rest t u ct uncovered step next
    by_cases dup : t = duplicatedSelf
    · subst t
      exact ⟨_,last,(reported_front R).append ((suffix_iff R).mpr tables),audit.2.2.1⟩
    · exact rest ct uncovered dup step next

theorem lexical_tables (c) (hc : c ∈ contacts) : ∃ xs rows, xs.length ≤ 1 ∧
    SourceBindingAgreement.Read duplicatedSelf c.state c.positive c.negative xs rows ∧
      BindingChoice.select rows = some c.answer := by
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached front.steps tail_run c hc
  obtain ⟨live,bit⟩ := TraceContactCommit.realized tail_run c hc
  exact (lexicalSearch.exact_iff closed pre).mp (bit ▸ self_reported.2.2.1 pre live)

/-- On this uncovered input one needed family round reaches the upstream
    normal value. After its native beta, a COMM and two ANN firings are
    justified by lexical source tables, each of depth at most one. -/
theorem compiled :
    ∃ (has : Lambda.HasNF (encode duplicatedSelf)) (hit : Lambda.loRedex (start closed has).term = some []),
      (advance closed (start closed has) hit).term = encode value ∧
      Trace (Fires SourceBindingAgreement.Read duplicatedSelf)
        [FrozenHeadBeta.rotationEvent body dupTerm,FrozenHeadBeta.betaEvent body dupTerm]
        (refInit allLAPP duplicatedSelf) residual ∧
      Trace (Fires SourceBindingAgreement.Read duplicatedSelf) suffix residual last ∧
      (∀ c ∈ contacts, ∃ xs rows, xs.length ≤ 1 ∧ SourceBindingAgreement.Read duplicatedSelf
        c.state c.positive c.negative xs rows ∧ BindingChoice.select rows = some c.answer) ∧
      ReferenceCertificate.stopped last.net = true ∧ ReadsRoot last.net value := by
  have nf := self_reported.2.1
  let has : Lambda.HasNF (encode duplicatedSelf) :=
    ⟨_,LampingProjection.encode_reduces nf.1,(LampingProjection.betaNF_encode _).mpr nf.2⟩
  have hit : Lambda.loRedex (start closed has).term = some [] := by rw [start_term]; rfl
  have used := advance_to_normal (ct := closed) (start_term closed has)
    (FrozenBetaSimulation.LambdaSpine.step 2 dupTerm) nf.2 hit
  refine ⟨has,hit,used,reported_front _,(suffix_iff _).mpr ?_,lexical_tables,
    audit.2.2.1,(Readback.graphRoot_spec _ _).mpr audit.2.2.2⟩
  intro c hc
  obtain ⟨xs,rows,_,read,choice⟩ := lexical_tables c hc
  exact ⟨xs,rows,read,choice⟩

end Duplicate

end S8S10.PortOrigin.LampingNeededExpansion
