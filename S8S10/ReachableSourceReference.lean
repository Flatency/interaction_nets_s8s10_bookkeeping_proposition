import S8S10.SourceDecisionView
import S8S10.SourceAllowedRuns
import S8S10.SourceTableProblem
import S8S10.LampingNeededCertificate

namespace S8S10.PortOrigin.ReachableSourceReference

open Schedule (Trace Steps MaximalRun Unlabelled Terminal)
open SourceTableSemantics (Reader Fires Justifies)
open SourceTableReference (answer paired)
open SourceDecisionView (Inputs Site)
open SourcePrefixReplay (completeWith)

abbrev closedInputs : Inputs := fun _ t => t.Closed

/-- For a deterministic paired oracle, uniqueness concerns the decision
    supported at each reached site. Many source histories may support it. -/
def Determined (R : Reader) (P : Inputs) : Prop :=
  ∀ s : Site R P, ∃ d, ∀ b, s.allows b ↔ d = b

/-- Equality of schedules includes their native frames, not just the result
    at the root. Both relations start at the same annotated compilation. -/
def Represents (R : Reader) (P : Inputs) (o : Oracle) : Prop :=
  ∀ {A t}, P A t → ∀ fs r,
    Trace (RefFire o) fs (refInit A t) r ↔ Trace (Fires R t) fs (refInit A t) r

theorem represents_iff : Represents R P o ↔ ∀ s : Site R P, ∀ b, s.allows b ↔ o s.state s.positive s.negative = b :=
  (SourceDecisionView.exact_iff_traces (R := R) (P := P) (v := o) (d := id)).symm

/-- A proof on a known native oracle's prefixes can validate the same
    comparison on the strict reader's own prefixes. -/
theorem represents_of_native (law : ∀ {A t k r p n}, P A t →
    Steps (RefStep o) k (refInit A t) r → HistoryOracle.LiveFan r p n →
      ∀ b, Justifies R t r p n b ↔ o r p n = b) : Represents R P o := by
  intro A t input fs r
  have same : SourceAllowedRuns.AgreesFrom (refInit A t) (Fires R t) (RefFire o) := by
    intro k s pre f u
    constructor
    · rintro ⟨⟨_,edge⟩,ok⟩
      exact SourcePrefixReplay.switch_step edge fun b hit =>
        (law input pre (SourcePrefixReplay.fan_active edge hit) b).mp (ok b hit)
    · intro edge
      exact SourceTableSemantics.of_justified edge fun b hit =>
        (law input pre (SourcePrefixReplay.fan_active edge hit) b).mpr (SourceTableReference.recorded edge hit)
  exact (same.traces .nil).symm

theorem source_on_trace (src : r.source? = some t) (pre : Trace (Fires R t) fs r s) :
    s.source? = some t := by
  induction pre with
  | nil => exact src
  | cons edge _ ih =>
    obtain ⟨_,native⟩ := edge.1
    exact ih ((congrArg (fun g => Readback.graphInput? (graphOf g)) native.initialNet_eq).trans src)

/-- A total oracle can also implement a choice among several permitted
    patches. Only its own schedules must have source evidence in that case. -/
def Admitted (R : Reader) (P : Inputs) (o : Oracle) : Prop :=
  ∀ {A t fs r}, P A t → Trace (RefFire o) fs (refInit A t) r → Trace (Fires R t) fs (refInit A t) r

theorem admitted_iff : Admitted R P o ↔ ∀ {A t k r p n}, P A t → Steps (RefStep o) k (refInit A t) r →
    HistoryOracle.LiveFan r p n → Justifies R t r p n (o r p n) := by
  constructor
  · intro within A t k r p n allowed pre live
    obtain ⟨fs,tr,_⟩ := pre.labels
    let move : Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
    have enabled : move ∈ First.moves r.net := (First.mem_moves ..).mpr live
    have edge := NativeCoverageTree.next_fire (o := o) enabled
    obtain ⟨s,last⟩ := SourceDecisionView.last_edge (within allowed (tr.append (.cons edge .nil)))
    obtain ⟨_,raw⟩ := last.1
    cases (SourceDecisionView.before raw).trans (SourceDecisionView.before edge).symm
    exact last.2 _ rfl
  · intro law A t fs r allowed tr
    apply SourceTableSemantics.realize tr
    intro c mem
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached (.nil (s := refInit A t)) tr c mem
    obtain ⟨live,bit⟩ := TraceContactCommit.realized tr c mem
    exact bit ▸ law allowed pre live

/-- When the reader already has an exact oracle, a second total oracle
    whose choices all have evidence reproduces the full set of schedules.
    Each live native pair could be fired as the very next step. -/
theorem Represents.of_admitted (base : Represents R P q) (within : Admitted R P o) : Represents R P o := by
  apply represents_of_native
  intro A t k r p n allowed pre live b
  obtain ⟨fs,path,_⟩ := pre.labels
  let s : Site R P := ⟨A,t,allowed,fs,r,p,n,within allowed path,live⟩
  have exactAt (d : Bool) : Justifies R t r p n d ↔ q r p n = d := represents_iff.mp base s d
  have same : q r p n = o r p n := (exactAt _).mp (admitted_iff.mp within allowed pre live)
  exact (exactAt b).trans (by rw [same])

/-- One witness selector. When both patches have evidence it selects ANN.
    This tie convention is used only for the existence proof. -/
noncomputable def chooseAllowed (R : Reader) : Oracle :=
  open Classical in fun r p n => decide (paired R r p n)

theorem admitted_of_covered (closed : ∀ {A t}, P A t → t.Closed) (cover : SourceDecisionView.Covered R P) :
    Admitted R P (chooseAllowed R) := by
  classical
  have sound : SourceDecisionView.Sound R P (chooseAllowed R) id := by
    intro s
    have src := source_on_trace (r := refInit s.placement s.term)
      (Readback.graphInput_compile s.placement (closed s.allowed)) s.path
    have lit : paired R s.state s.positive s.negative ↔ s.allows true := by simp [paired,src,SourceDecisionView.Site.allows]
    change s.allows (decide (paired R s.state s.positive s.negative))
    by_cases ann : s.allows true
    · simpa [lit.mpr ann] using ann
    · obtain ⟨d,why⟩ := cover s
      cases d
      · simpa [mt lit.mp ann] using why
      · exact (ann why).elim
  intro A t fs r allowed tr
  exact SourceDecisionView.sound_suffix sound allowed .nil tr

theorem Determined.site_answer (resolved : Determined R P) (s : Site R P) (ct : s.term.Closed) :
    ∃ d, answer R s.state s.positive s.negative = some d ∧ ∀ b, s.allows b ↔ d = b := by
  obtain ⟨d,law⟩ := resolved s
  have src := source_on_trace (r := refInit s.placement s.term) (Readback.graphInput_compile s.placement ct) s.path
  refine ⟨d,(SourceTableReference.answer_iff src).mpr ⟨(law d).mpr rfl,?_⟩,law⟩
  intro why
  have bad := (law (!d)).mp why
  cases d <;> contradiction

theorem Determined.represents (resolved : Determined R P) (closed : ∀ {A t}, P A t → t.Closed) (fallback : Oracle) :
    Represents R P (completeWith (answer R) fallback) := by
  apply represents_iff.mpr
  intro s b
  obtain ⟨d,hit,law⟩ := resolved.site_answer s (closed s.allowed)
  simpa [completeWith,hit] using law b

/-- Exact representation by one total oracle is equivalent to positive
    and unambiguous evidence on strict reachable prefixes. In that case
    every completion of the public partial query is an exact oracle. -/
theorem exists_iff (closed : ∀ {A t}, P A t → t.Closed) :
    (∃ o, Represents R P o) ↔ Determined R P := by
  constructor
  · rintro ⟨o,same⟩ s
    exact ⟨_,represents_iff.mp same s⟩
  · exact fun resolved => ⟨_,resolved.represents closed (fun _ _ _ => false)⟩

theorem Represents.steps (rep : Represents R P o) (admitted : P A t) :
    Steps (RefStep o) k (refInit A t) r ↔ Steps (Unlabelled (Fires R t)) k (refInit A t) r := by
  constructor <;> intro pre <;> obtain ⟨fs,path,rfl⟩ := pre.labels
  · exact ((rep admitted fs r).mp path).steps
  · exact ((rep admitted fs r).mpr path).steps

theorem Represents.maximal (rep : Represents R P o) (admitted : P A t) :
    MaximalRun (RefStep o) (refInit A t) out ↔ MaximalRun (Unlabelled (Fires R t)) (refInit A t) out := by
  apply SourceAllowedRuns.AgreesFrom.maximal
  intro k r reached f s
  obtain ⟨fs,path,_⟩ := reached.labels
  have law {p n} (live : HistoryOracle.LiveFan r p n) (d : Bool) : Justifies R t r p n d ↔ o r p n = d :=
    represents_iff.mp rep ⟨A,t,admitted,fs,r,p,n,path,live⟩ d
  constructor
  · intro edge
    exact SourceTableSemantics.of_justified edge fun d bit =>
      (law (SourcePrefixReplay.fan_active edge bit) d).mpr (SourceTableReference.recorded edge bit)
  · rintro ⟨⟨_,edge⟩,ok⟩
    exact SourcePrefixReplay.switch_step edge fun d bit => (law (SourcePrefixReplay.fan_active edge bit) d).mp (ok d bit)

theorem Represents.answers (rep : Represents R closedInputs o) : Answers (paired R) o := by
  intro r p n A t k ct pre live
  obtain ⟨fs,path,_⟩ := pre.labels
  let s : Site R closedInputs := ⟨A,t,ct,fs,r,p,n,(rep ct fs r).mp path,live⟩
  have law : Justifies R t r p n true ↔ o r p n = true := represents_iff.mp rep s true
  simpa [paired,RefState.source_of_steps ct pre] using law.symm

/-- Root observations range over all annotated compilations and all whole-net
    halts. The existence of a Lamping normal form is part of CoversNeeded. -/
def TerminalRoots (R : Reader) : Prop := ∀ {A t fs r} (ct : t.Closed),
  Trace (Fires R t) fs (refInit A t) r → ReferenceCertificate.stopped r.net = true →
    LampingNeededCertificate.CoversNeeded ct r.net (LampingTerminalPaths.referenceKeys r)

def FrozenHalt (R : Reader) (t : Term) : Prop :=
  ∃ fs r, Trace (Fires R t) fs (refInit allLAPP t) r ∧ ReferenceCertificate.stopped r.net = true

def ExpansionClosed (R : Reader) : Prop := ∀ {t u : Term}, t.Closed → t.nextBeta = some u →
  FrozenHalt R u → FrozenHalt R t

theorem Represents.frozen_halt (rep : Represents R closedInputs o) (ct : t.Closed) :
    LampingFrozenCompleteness.Halts o (refInit allLAPP t) ↔ FrozenHalt R t := by
  constructor
  · rintro ⟨_,r,pre,stop⟩
    obtain ⟨fs,path,_⟩ := pre.labels
    exact ⟨fs,r,(rep ct fs r).mp path,(ReferenceCertificate.stopped_iff ..).mpr stop⟩
  · rintro ⟨fs,r,path,stop⟩
    exact ⟨_,r,((rep ct fs r).mpr path).steps,(ReferenceCertificate.stopped_iff ..).mp stop⟩

theorem Represents.expansion_iff (rep : Represents R closedInputs o) :
    LampingFrozenCompleteness.ExpansionClosed o ↔ ExpansionClosed R := by
  constructor <;> intro expand t u ct beta halted
  · exact (rep.frozen_halt ct).mp (expand ct beta ((rep.frozen_halt ((Term.nextBeta_sound beta).scoped ct)).mpr halted))
  · exact (rep.frozen_halt ct).mpr (expand ct beta ((rep.frozen_halt ((Term.nextBeta_sound beta).scoped ct)).mp halted))

/-- An observation protocol may retain sharing and reference history.
    Only its returned root term is compared with the upstream result. -/
def TerminalResult (R : Reader) (obs : ReferenceObservation) : Prop := ∀ {A t fs r}, t.Closed →
  Trace (Fires R t) fs (refInit A t) r → ReferenceCertificate.stopped r.net = true →
    ∃ v, obs.denotes r v ∧ LampingProjection.LampingResult t v

theorem Admitted.terminal_sound (within : Admitted R closedInputs o) (roots : TerminalResult R obs)
    (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (stop : Terminal (RefStep o) r) :
    ∃ v, obs.denotes r v ∧ t.NormalFormOf v := by
  obtain ⟨_,tr,_⟩ := pre.labels
  obtain ⟨v,read,result⟩ := roots ct (within ct tr) ((ReferenceCertificate.stopped_iff ..).mpr stop)
  exact ⟨v,read,(LampingProjection.lampingResult_iff ct).mp result⟩

/-- For a selector that takes one allowed branch, frozen completeness
    must be tested on the schedules of that very selector. -/
theorem Admitted.adequate_iff (within : Admitted R closedInputs o) (roots : TerminalResult R obs) (meaning : Paired) :
    ReferenceAdequate meaning o obs ↔ Answers meaning o ∧ LampingFrozenCompleteness.ExpansionClosed o :=
  LampingFrozenCompleteness.adequate_of_sound_iff meaning o obs (fun ct pre halt => within.terminal_sound roots ct pre halt)

theorem Represents.observer_iff (rep : Represents R closedInputs o) (obs : ReferenceObservation) :
    ReferenceAdequate (paired R) o obs ↔ TerminalResult R obs ∧ ExpansionClosed R := by
  constructor
  · intro base
    obtain ⟨_,roots,_⟩ := (LampingProjection.referenceAdequate_iff_lamping _ _ _).mp base
    have expands : LampingFrozenCompleteness.ExpansionClosed o :=
      ((LampingFrozenCompleteness.adequate_of_sound_iff _ _ _ base.sound).mp base).2
    exact ⟨fun ct tr stop => roots ct ((rep ct _ _).mpr tr).steps ((ReferenceCertificate.stopped_iff ..).mp stop),
      rep.expansion_iff.mp expands⟩
  · rintro ⟨roots,expand⟩
    apply (LampingFrozenCompleteness.adequate_of_sound_iff _ _ _ ?_).mpr ⟨rep.answers,rep.expansion_iff.mpr expand⟩
    intro A t n r ct pre stop
    obtain ⟨fs,tr,_⟩ := pre.labels
    obtain ⟨v,read,result⟩ := roots ct ((rep ct _ _).mp tr) ((ReferenceCertificate.stopped_iff ..).mpr stop)
    exact ⟨v,read,(LampingProjection.lampingResult_iff ct).mp result⟩

theorem Represents.adequate_iff (rep : Represents R closedInputs o) :
    ReferenceAdequate (paired R) o LineageRootObservation.observation ↔ TerminalRoots R ∧ ExpansionClosed R := by
  rw [LampingNeededCertificate.reference_iff]
  constructor
  · rintro ⟨_,roots,expand⟩
    exact ⟨fun ct tr stop => roots ct ((rep ct _ _).mpr tr).steps ((ReferenceCertificate.stopped_iff ..).mp stop),
      rep.expansion_iff.mp expand⟩
  · rintro ⟨roots,expand⟩
    refine ⟨rep.answers,?_⟩
    constructor
    · intro A t k r ct pre stop
      obtain ⟨fs,tr,_⟩ := pre.labels
      exact roots ct ((rep ct _ _).mp tr) ((ReferenceCertificate.stopped_iff ..).mpr stop)
    · exact rep.expansion_iff.mpr expand

/-- A public observer may retain sharing and history. Its representation
    is immaterial to this criterion as long as its observations are functional. -/
theorem exists_adequate_for_iff (R : Reader) (obs : ReferenceObservation) :
    (∃ o, Represents R closedInputs o ∧ ReferenceAdequate (paired R) o obs) ↔
    Determined R closedInputs ∧ TerminalResult R obs ∧ ExpansionClosed R := by
  constructor
  · rintro ⟨o,rep,adeq⟩
    exact ⟨(exists_iff (fun ct => ct)).mp ⟨o,rep⟩,(rep.observer_iff obs).mp adeq⟩
  · rintro ⟨resolved,eval⟩
    obtain ⟨o,rep⟩ := (exists_iff (fun ct => ct)).mpr resolved
    exact ⟨o,rep,(rep.observer_iff obs).mpr eval⟩

/-- Existence of the reference for the keyed root observer is expressed
    solely in terms of the source reader, native wiring and upstream Lamping
    observations. There is no candidate BK, oracle or normalizability premise
    on the right. -/
theorem exists_adequate_iff (R : Reader) :
    (∃ o, Represents R closedInputs o ∧ ReferenceAdequate (paired R) o LineageRootObservation.observation) ↔
    Determined R closedInputs ∧ TerminalRoots R ∧ ExpansionClosed R := by
  constructor
  · rintro ⟨o,rep,adeq⟩
    exact ⟨(exists_iff (fun ct => ct)).mp ⟨o,rep⟩,rep.adequate_iff.mp adeq⟩
  · rintro ⟨resolved,eval⟩
    obtain ⟨o,rep⟩ := (exists_iff (fun ct => ct)).mpr resolved
    exact ⟨o,rep,rep.adequate_iff.mpr eval⟩

theorem Represents.work_iff (rep : Represents R closedInputs o) :
    CostBound o B F ↔ SourceTableProblem.Work R B F := by
  constructor
  · intro cost A t fs r cs h ct tr stop actual halted
    exact cost A t ct _ _ _ _ ((rep ct _ _).mpr tr).steps ((ReferenceCertificate.stopped_iff ..).mp stop) actual halted
  · intro cost A t ct k r cs h pre stop actual halted
    obtain ⟨fs,tr,rfl⟩ := pre.labels
    exact cost ct ((rep ct _ _).mp tr) ((ReferenceCertificate.stopped_iff ..).mpr stop) actual halted

theorem Represents.meets_observer_iff {B : Implementation L M} {read : Observer L M}
    (rep : Represents R closedInputs o) (obs : ReferenceObservation) :
    MeetsSpec (paired R) o B I read F obs ↔
      TerminalResult R obs ∧ ExpansionClosed R ∧ SourceTableProblem.Work R B F ∧
        ∃ sim : Refinement o B read obs,
          (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
          (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  rw [MeetsSpec,rep.observer_iff,rep.work_iff,and_assoc]

theorem Represents.meets_iff {B : Implementation L M} {read : Observer L M} (rep : Represents R closedInputs o) :
    MeetsSpec (paired R) o B I read F LineageRootObservation.observation ↔
      TerminalRoots R ∧ ExpansionClosed R ∧ SourceTableProblem.Work R B F ∧
        ∃ sim : Refinement o B read LineageRootObservation.observation,
          (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
          (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  rw [MeetsSpec,rep.adequate_iff,rep.work_iff,and_assoc]

end S8S10.PortOrigin.ReachableSourceReference
