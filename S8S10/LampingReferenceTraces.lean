import S8S10.LampingReferencePaths
import S8S10.ProducerPolicySchedules

namespace S8S10.PortOrigin.LampingReferenceTraces

open Schedule (Steps Trace Terminal)
open SourceHistoryJoin (Contact)
open TraceSourceJoin (contacts)
open LampingProjection (LampingResult)
open LampingReferencePaths (Observed Permits)

/-- A legal structural interaction allowing either fan patch. Each event
    is counted; only the list of fan commitments is used as a condition. -/
def AnyFire (r : RefState) (f : Frame) (s : RefState) : Prop := ∃ o, RefFire o r f s

def Accepts (o : Oracle) (cs : List Contact) : Prop :=
  ∀ c ∈ cs, o c.state c.positive c.negative = c.answer

theorem forget (path : Trace (RefFire o) fs r s) : Trace AnyFire fs r s := by
  induction path with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨_,h⟩ ih

/-- Replaying a fixed raw trace at a different oracle asks exactly the
    fan questions recorded on it, including those in disconnected garbage. -/
theorem replay_iff (raw : Trace AnyFire fs r s) :
    Trace (RefFire o) fs r s ↔ Accepts o (contacts r.past fs) := by
  refine ⟨fun path c mem => (TraceContactCommit.realized path c mem).2,?_⟩
  induction raw with
  | nil => exact fun _ => .nil
  | @cons r f u fs z edge _ ih =>
    obtain ⟨old,fire⟩ := edge
    have before : f.before = r.net := by cases fire; rfl
    have past : u.past = f :: r.past := by cases fire; rfl
    intro accept
    refine .cons (LampingReadingSpec.switch_at fire (fun d bit => ?_)) (ih ?_)
    · exact accept ⟨r,f.positiveId,f.negativeId,d⟩ (by simp [contacts,bit,before])
    · intro c m
      exact accept c (by unfold contacts; exact List.mem_append_right _ (past ▸ m))

def Respects (o : Oracle) : Prop :=
  ∀ {t A k r p n} (ct : t.Closed), Steps (RefStep o) k (refInit A t) r →
    HistoryOracle.LiveFan r p n → Permits ct r p n (o r p n)

/-- For a policy on producer trees, all path constraints at a fixed
    terminating input can be verified on one complete native execution.
    The quantified prefixes include live pairs that have not yet fired. -/
theorem respects_one_trace (ct : t.Closed) (choose : ProducerPolicySchedules.Policy)
    (full : Trace (RefFire (ProducerPolicySchedules.oracle choose)) fs (refInit A t) z)
    (stop : Terminal (RefStep (ProducerPolicySchedules.oracle choose)) z) :
    (∀ c ∈ contacts [] fs, Permits ct c.state c.positive c.negative c.answer) ↔
    ∀ {k r p n}, Steps (RefStep (ProducerPolicySchedules.oracle choose)) k (refInit A t) r →
      HistoryOracle.LiveFan r p n → Permits ct r p n (ProducerPolicySchedules.oracle choose r p n) := by
  constructor
  · intro checked k r p n pre live xs i j seen
    have named : ∃ pair, ProducerBindingTransport.key r p n = some pair := by
      obtain ⟨_,view,_,_⟩ := seen
      rcases view with ⟨pair,_,_,_,id,_⟩ | ⟨pair,_,_,_,id,_⟩ <;> exact ⟨pair,id⟩
    obtain ⟨pair,id⟩ := named
    obtain ⟨c,mem,same⟩ := ProducerPolicySchedules.matches_named ct full stop pre live id
    obtain ⟨_,prior⟩ := TraceSourceJoin.reached .nil full c mem
    have safe := checked c mem
    rw [LampingReferencePaths.permits_same ct prior pre same] at safe
    have bit := (TraceContactCommit.realized full c mem).2
    rw [ProducerPolicySchedules.same_answer (choose := choose) same] at bit
    exact (safe xs i j seen).trans bit.symm
  · intro every c mem
    obtain ⟨_,prior⟩ := TraceSourceJoin.reached .nil full c mem
    obtain ⟨live,bit⟩ := TraceContactCommit.realized full c mem
    exact bit ▸ every prior live

def CorrectRoot (obs : ReferenceObservation) (t : Term) (r : RefState) : Prop :=
  ∃ v, obs.denotes r v ∧ LampingResult t v

/-- A negative constraint records a conjunction of finite decisions that
    cannot be accepted together. A path observation is guarded by the prefix
    exposing it. A terminal constraint may mention no fan at all. -/
inductive Forbidden (obs : ReferenceObservation) : List Contact → Prop where
  | terminal {t A fs r} (closed : t.Closed) (raw : Trace AnyFire fs (refInit A t) r)
      (clear : NoActivePair nativeSignature r.net) (bad : ¬ CorrectRoot obs t r) :
      Forbidden obs (contacts [] fs)
  | binding {t A fs r p n xs i j d} (ct : t.Closed) (raw : Trace AnyFire fs (refInit A t) r)
      (live : HistoryOracle.LiveFan r p n) (seen : Observed ct r p n xs i j) (wrong : decide (i = j) ≠ d) :
      Forbidden obs (⟨r,p,n,d⟩ :: contacts [] fs)

def Safe (obs : ReferenceObservation) (o : Oracle) : Prop :=
  ∀ cs, Forbidden obs cs → ¬ Accepts o cs

def TerminalSound (o : Oracle) (obs : ReferenceObservation) : Prop :=
  ∀ {t A k r}, t.Closed → Steps (RefStep o) k (refInit A t) r → Terminal (RefStep o) r → CorrectRoot obs t r

theorem safe_iff : Safe obs o ↔ Respects o ∧ TerminalSound o obs := by
  constructor
  · intro safe
    constructor
    · intro t A k r p n ct path live xs i j seen
      obtain ⟨fs,tr,_⟩ := path.labels
      by_cases bit : decide (i = j) = o r p n
      · exact bit
      · apply False.elim
        apply safe _ (.binding ct (forget tr) live seen bit)
        exact List.forall_mem_cons.mpr ⟨rfl,(replay_iff (forget tr)).mp tr⟩
    · intro t A k r ct path stop
      apply Classical.byContradiction
      intro wrong
      obtain ⟨fs,tr,_⟩ := path.labels
      exact safe _ (.terminal ct (forget tr) ((ref_terminal_iff o r).mp stop) wrong) ((replay_iff (forget tr)).mp tr)
  · rintro ⟨respect,sound⟩ _ clause accept
    cases clause with
    | terminal ct raw clear bad =>
      exact bad (sound ct ((replay_iff raw).mpr accept).steps ((ref_terminal_iff o _).mpr clear))
    | binding ct raw live seen wrong =>
      obtain ⟨answer,pre⟩ := List.forall_mem_cons.mp accept
      exact wrong ((respect ct ((replay_iff raw).mpr pre).steps live _ _ _ seen).trans answer)

/-- A positive witness is a complete conservative run reading the specified
    result. Its finite list is synthesized independently of any total oracle. -/
def Returning (obs : ReferenceObservation) (t v : Term) (cs : List Contact) : Prop :=
  ∃ fs r, Trace AnyFire fs (refInit allLAPP t) r ∧ NoActivePair nativeSignature r.net ∧
    obs.denotes r v ∧ contacts [] fs = cs

def Complete (obs : ReferenceObservation) (o : Oracle) : Prop :=
  ∀ {t v}, t.Closed → LampingResult t v → ∃ cs, Returning obs t v cs ∧ Accepts o cs

theorem returning_iff :
    (∃ cs, Returning obs t v cs ∧ Accepts o cs) ↔
      ∃ k r, Steps (RefStep o) k (refInit allLAPP t) r ∧ Terminal (RefStep o) r ∧ obs.denotes r v := by
  constructor
  · rintro ⟨_,⟨fs,r,raw,clear,root,rfl⟩,accept⟩
    exact ⟨_,r,((replay_iff raw).mpr accept).steps,(ref_terminal_iff o r).mpr clear,root⟩
  · rintro ⟨_,r,pre,halt,root⟩
    obtain ⟨fs,tr,_⟩ := pre.labels
    exact ⟨_,⟨fs,r,forget tr,(ref_terminal_iff o r).mp halt,root,rfl⟩,(replay_iff (forget tr)).mp tr⟩

theorem adequate_iff (meaning : Paired) (o : Oracle) (obs : ReferenceObservation) :
    (ReferenceAdequate meaning o obs ∧ Respects o) ↔ Answers meaning o ∧ Safe obs o ∧ Complete obs o := by
  rw [LampingProjection.referenceAdequate_iff_lamping,safe_iff]
  constructor
  · rintro ⟨⟨answers,sound,complete⟩,respect⟩
    exact ⟨answers,⟨respect,fun ct tr halt => sound ct tr halt⟩,fun ct nf => returning_iff.mpr (complete ct nf)⟩
  · rintro ⟨answers,⟨respect,sound⟩,complete⟩
    exact ⟨⟨answers,fun ct tr halt => sound ct tr halt,fun ct nf => returning_iff.mp (complete ct nf)⟩,respect⟩

/-- Public local refinement and cost are unchanged. The independent trace
    conditions express exactly the path-respecting specialization. -/
theorem meets_iff (meaning : Paired) (o : Oracle) (B : Implementation R M)
    (I : Interpretation R M) (read : Observer R M) (F : Cost.Bound) (obs : ReferenceObservation) :
    (MeetsSpec meaning o B I read F obs ∧ Respects o) ↔
      Answers meaning o ∧ Safe obs o ∧ Complete obs o ∧ CostBound o B F ∧
      ∃ sim : Refinement o B read obs,
        (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
        (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  constructor
  · rintro ⟨⟨base,cost,refine⟩,respect⟩
    obtain ⟨answers,safe,complete⟩ := (adequate_iff ..).mp ⟨base,respect⟩
    exact ⟨answers,safe,complete,cost,refine⟩
  · rintro ⟨answers,safe,complete,cost,refine⟩
    obtain ⟨base,respect⟩ := (adequate_iff ..).mpr ⟨answers,safe,complete⟩
    exact ⟨⟨base,cost,refine⟩,respect⟩

/-- Identify a physical commitment after any charged prefix, even if
    several pairs are live. The reference trace counts every structural step. -/
theorem physical_commit {B : Implementation R M} {read : Observer R M} {g h : Live B} (sim : Refinement o B read obs)
    (answers : Answers meaning o) (safe : Safe obs o) (ct : t.Closed)
    (pre : Trace (LiveFire B) cs (start B A t ct) g) (fire : LiveFire B g c h)
    (commit : c.commit = some (actionOf .dupPos .dupNeg d)) :
    ∃ fs r e, Trace (RefFire o) fs (refInit A t) r ∧ cs.filterMap Charge.commit = fs.map Frame.action ∧
      sim.corresponds r g c h e ∧ HistoryOracle.LiveFan r e.positiveId e.negativeId ∧
      Permits ct r e.positiveId e.negativeId d := by
  obtain ⟨fs,r,tr,count,related⟩ := sim.project (sim.initial A t ct) pre
  obtain ⟨e,site,live,bit⟩ := sim.fan_answer answers ct tr.steps related fire commit
  have same := Bool.eq_iff_iff.mpr (bit.trans (answers ct tr.steps live).symm)
  exact ⟨fs,r,e,tr,count,site,live,same ▸ (safe_iff.mp safe).1 ct tr.steps live⟩

end S8S10.PortOrigin.LampingReferenceTraces
