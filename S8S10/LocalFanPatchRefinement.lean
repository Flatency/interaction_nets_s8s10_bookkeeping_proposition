import S8S10.LocalFanPatchSource

namespace S8S10.PortOrigin.LocalFanPatch

open Schedule (Trace Steps Terminal)
open SourceTableSemantics (Fires)
open GroupedReferenceProjection (charge)

variable (K : Policy R)

/-- Inspect the physical redex, its patch and its charge, using a raw
    representative to name the two principal ports of the reference frame. -/
def interpretation : Interpretation (Option R) Empty where
  represents g bare := Graph.mapLabels eraseNode g = bare
  site r g c h f := ∃ raw a b patch, graphOf raw = g ∧ raw.mapLabels eraseNode = r.net ∧
    r.net = f.before ∧ ActiveAt (cellSignature _ Empty) raw f.positiveId f.negativeId a b ∧
    (machine K).rule a b = some patch ∧ patch.commit = some f.action ∧
    c = ⟨patch.commit,managerCount patch.rhs⟩ ∧
    graphOf (contract (cellSignature _ Empty) raw f.positiveId f.negativeId a b patch.rhs) = h

private theorem at_site (step : RefFire (oracle K) r f u) :
    (interpretation K).site r (graphOf (decode K r)) (charge f) (graphOf (decode K u)) f := by
  obtain ⟨a,b,patch,live,found,paid,target⟩ := occurrence K step
  exact ⟨_,a,b,patch,rfl,erase_decode K r,by cases step; rfl,live,found,paid,
    by simp only [charge,paid,noManagers],congrArg graphOf target⟩

private def Reached (r : RefState) : Prop :=
  ∃ A t k, t.Closed ∧ Steps (RefStep (oracle K)) k (refInit A t) r

private theorem Reached.snoc (pre : Reached K r) (step : RefFire (oracle K) r f u) : Reached K u := by
  obtain ⟨A,t,k,ct,path⟩ := pre
  exact ⟨A,t,k+1,ct,path.snoc ⟨f,step⟩⟩

abbrev Decisions (S : SourceTableSemantics.Reader) :=
  SourceDecisionView.Exact S (fun _ t => t.Closed) (view K) (decision K)

/-- The reference observation may inspect source history. The hardware
    observer receives only the labelled graph, including retained fans. -/
def Reads (S : SourceTableSemantics.Reader) (read : Observer (Option R) Empty) (obs : ReferenceObservation) : Prop :=
  ∀ {A t fs r}, t.Closed → Trace (Fires S t) fs (refInit A t) r → ReferenceCertificate.stopped r.net = true →
    ∀ v, read (graphOf (decode K r)) v ↔ obs.denotes r v

variable {read : Observer (Option R) Empty}

def refinement (exact : Decisions K S) (reads : Reads K S read obs) :
    Refinement (oracle K) (implementation K) read obs where
  enabled := total K
  wiring := Live.has_wellFormed
  related r g := Reached K r ∧ graphOf (decode K r) = g.val
  corresponds r g c h f := (interpretation K).site r g.val c h.val f
  initial A t ct := ⟨⟨A,t,0,ct,.nil⟩,congrArg graphOf (init_eq K ct)⟩
  forward := by
    intro r g c h rel fire
    obtain ⟨⟨A,t,k,ct,path⟩,rep⟩ := rel
    have physical : Fire (machine K) (graphOf (decode K r)) c h.val := rep ▸ fire
    obtain ⟨f,u,step,paid,target⟩ := physical_step K (reference_compiled_wellFormed ct path) physical
    exact .inr ⟨f,u,paid ▸ rfl,rep ▸ paid ▸ target ▸ at_site K step,step,
      ⟨A,t,k+1,ct,path.snoc ⟨f,step⟩⟩,target⟩
  replay := by
    intro r f u g rel step
    obtain ⟨h,target,fire⟩ := live_admits (B := implementation K) (s := g) (rel.2 ▸ native_step K step)
    exact ⟨[],g,charge f,h,.nil,rfl,rel,fire,rfl,rel.2 ▸ target.symm ▸ at_site K step,
      Reached.snoc K rel.1 step,target.symm⟩
  finish := by
    intro r g rel halt
    obtain ⟨A,t,k,ct,path⟩ := rel.1
    refine ⟨[],g,.nil,rfl,rel,?_⟩
    rintro h ⟨c,fire⟩
    exact terminal K (reference_compiled_wellFormed ct path) halt h.val ⟨c,rel.2.symm ▸ fire⟩
  observe := by
    intro r g rel halt v
    obtain ⟨A,t,_,ct,pre⟩ := rel.1
    obtain ⟨fs,path,_⟩ := pre.labels
    have end_ : Terminal (RefStep (oracle K)) r := by
      rintro u ⟨f,step⟩
      obtain ⟨h,_,fire⟩ := live_admits (B := implementation K) (s := g) (rel.2 ▸ native_step K step)
      exact halt h ⟨_,fire⟩
    rw [← rel.2]
    exact reads ct ((SourceDecisionView.exact_iff_traces.mp exact ct fs r).mp path)
      ((ReferenceCertificate.stopped_iff ..).mpr end_) v
  diamond := PhysicalSquare.live_diamond _

/-- Exactness on reachable source sites also proves the public oracle
    answers there. Off-path ambiguity of the source reader is immaterial. -/
theorem source_answer (exact : Decisions K S) (ct : t.Closed)
    (pre : Steps (RefStep (oracle K)) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    SourceTableReference.answer S r p n = some (oracle K r p n) ∧
    (oracle K r p n = true ↔ SourceTableReference.paired S r p n) := by
  obtain ⟨fs,path,_⟩ := pre.labels
  have strict := (SourceDecisionView.exact_iff_traces.mp exact ct fs r).mp path
  let site : SourceDecisionView.Site S (fun _ t => t.Closed) := ⟨A,t,ct,fs,r,p,n,strict,live⟩
  have choices (b) : SourceTableSemantics.Justifies S t r p n b ↔ oracle K r p n = b := exact site b
  have src := RefState.source_of_steps ct pre
  constructor
  · apply (SourceTableReference.answer_iff src).mpr
    refine ⟨(choices _).mpr rfl,fun bad => ?_⟩
    have h := (choices _).mp bad
    cases q : oracle K r p n <;> simp [q] at h
  · simpa only [SourceTableReference.paired,src,Option.some.injEq,exists_eq_left'] using (choices true).symm

theorem public_agreement (exact : Decisions K S) (fallback : Oracle) : OracleTransport.AgreeOnRuns
    (oracle K) (SourcePrefixReplay.completeWith (SourceTableReference.answer S) fallback) := by
  intro A t r k ct pre p n live
  simp only [SourcePrefixReplay.completeWith,(source_answer K exact ct pre live).1,Option.getD_some]

private theorem visible (step : Fire (machine K) g c h) : c.commit.isSome := by
  cases step with
  | @fire _ _ _ a b _ _ chosen =>
    cases a with
    | manager _ m => exact nomatch m
    | core a p => cases b with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp chosen
        cases eq; rfl

/-- Once the local records decide the independently defined source tables
    and the retained graph implements the specified root observation, the
    remaining semantic obligations are precisely UTLC soundness and frozen
    completeness. The budget is tested at the actual reference lengths. -/
theorem meets_iff (exact : Decisions K S) (reads : Reads K S read obs) (fallback : Oracle) :
    MeetsSpec (SourceTableReference.paired S) (SourcePrefixReplay.completeWith (SourceTableReference.answer S) fallback)
      (implementation K) (interpretation K) read F obs ↔
    SourceTableProblem.Sound S obs ∧ SourceTableProblem.FrozenComplete S obs ∧
      ∀ {A t fs r}, t.Closed → Trace (Fires S t) fs (refInit A t) r → ReferenceCertificate.stopped r.net = true →
        fs.length ≤ F (compileRoot A t).nodes.length fs.length := by
  rw [← OracleTransport.AgreeOnRuns.meets_iff (public_agreement K exact fallback)]
  let sim := refinement K exact reads
  constructor
  · rintro ⟨adequate,cost,_⟩
    constructor
    · intro A t fs r ct path stop
      exact adequate.sound ct ((SourceDecisionView.exact_iff_traces.mp exact ct fs r).mpr path).steps
        ((ReferenceCertificate.stopped_iff ..).mp stop)
    constructor
    · intro t v ct nf
      obtain ⟨_,r,pre,halt,readAt⟩ := adequate.frozenComplete ct nf
      obtain ⟨fs,path,_⟩ := pre.labels
      exact ⟨fs,r,(SourceDecisionView.exact_iff_traces.mp exact ct fs r).mp path,
        (ReferenceCertificate.stopped_iff ..).mpr halt,readAt⟩
    · intro A t fs r ct path stop
      have native := ((SourceDecisionView.exact_iff_traces.mp exact ct fs r).mpr path).steps
      have end_ := (ReferenceCertificate.stopped_iff (oracle K) r).mp stop
      obtain ⟨h,physical,rel⟩ := sim.replay_length (fun e => visible K e) (sim.initial A t ct) native
      have ended := sim.coupled_halt (fun e => visible K e) rel end_
      obtain ⟨cs,actual,_⟩ := physical.labels
      have bound := cost A t ct _ r cs h native end_ actual ended
      rwa [source_work_eq K exact ct ct path stop actual ended] at bound
  · rintro ⟨sound,complete,bound⟩
    refine ⟨⟨fun ct pre live => (source_answer K exact ct pre live).2,compileRoot_wellFormed,?_,?_⟩,?_,
      sim,?_,fun _ _ _ _ _ site => site⟩
    · intro A t k r ct pre halt
      obtain ⟨fs,path,_⟩ := pre.labels
      exact sound ct ((SourceDecisionView.exact_iff_traces.mp exact ct fs r).mp path)
        ((ReferenceCertificate.stopped_iff ..).mpr halt)
    · intro t v ct nf
      obtain ⟨fs,r,path,stop,readAt⟩ := complete ct nf
      exact ⟨_,r,((SourceDecisionView.exact_iff_traces.mp exact ct fs r).mpr path).steps,
        (ReferenceCertificate.stopped_iff ..).mp stop,readAt⟩
    · intro A t ct k r cs h pre halt actual ended
      obtain ⟨fs,path,rfl⟩ := pre.labels
      have strict := (SourceDecisionView.exact_iff_traces.mp exact ct fs r).mp path
      have stop := (ReferenceCertificate.stopped_iff ..).mpr halt
      rw [source_work_eq K exact ct ct strict stop actual ended]
      exact bound ct strict stop
    · intro r g rel
      change Graph.mapLabels eraseNode g.val = graphOf r.net
      rw [← rel.2]
      exact congrArg graphOf (erase_decode K r)

end S8S10.PortOrigin.LocalFanPatch
