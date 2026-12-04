import S8S10.SourceReportSchedules
import S8S10.FiniteScheduleEnumeration

namespace S8S10.PortOrigin.SourceReportHorizons

open ProducerPolicySchedules (Policy oracle)
open ProducerScheduleCoverage (events)
open SourceReportSchedules (Reports reader choose)
open SourceTableSemantics (Fires)
open Schedule (Trace)

structure Prefix (policy : Policy) (s : RefState) where
  frames : List Frame
  last : RefState
  path : Trace (RefFire (oracle policy)) frames s last

def Extends (a b : Prefix policy s) : Prop :=
  ∃ tail, Trace (RefFire (oracle policy)) tail a.last b.last ∧ b.frames = a.frames ++ tail

theorem Extends.trans {a b c : Prefix policy s} (l : Extends a b) (r : Extends b c) : Extends a c := by
  obtain ⟨xs,p,h⟩ := l
  obtain ⟨ys,q,j⟩ := r
  exact ⟨xs ++ ys,p.append q,by rw [j,h,List.append_assoc]⟩

theorem Extends.keeps {a b : Prefix policy s} (h : Extends a b) :
    ∀ e ∈ events s.past a.frames, e ∈ events s.past b.frames := by
  obtain ⟨tail,_,eq⟩ := h
  rw [eq,NativeProducerJoin.events_append a.path]
  exact fun _ => List.mem_append_left _

def Horizon (a : Prefix policy s) (depth : Nat) : Prop :=
  ∀ {xs u}, Trace (RefFire (oracle policy)) xs s u → xs.length ≤ depth →
    ∀ e ∈ events s.past xs, e ∈ events s.past a.frames

private theorem sweep (wf : s.net.WellFormed nativeSignature [.neg]) (a : Prefix policy s) (batch : List (List Frame))
    (valid : ∀ xs ∈ batch, ∃ u, Trace (RefFire (oracle policy)) xs s u) :
    ∃ b : Prefix policy s, Extends a b ∧
      ∀ xs ∈ batch, ∀ e ∈ events s.past xs, e ∈ events s.past b.frames := by
  induction batch generalizing a with
  | nil => exact ⟨a,⟨[],.nil,by simp⟩,by simp⟩
  | cons xs rest ih =>
    obtain ⟨_,path⟩ := valid xs List.mem_cons_self
    obtain ⟨tail,pad,v,_,next,_,_,perm,_,_⟩ := KeyedProducerJoin.join wf a.path path
    let mid : Prefix policy s := ⟨_,v,a.path.append next⟩
    have ext : Extends a mid := ⟨_,next,rfl⟩
    obtain ⟨b,continued,cover⟩ := ih mid (fun ys mem => valid ys (.tail _ mem))
    refine ⟨b,ext.trans continued,fun ys mem e atEvent => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · apply continued.keeps
      rw [NativeProducerJoin.events_append path] at perm
      exact perm.mem_iff.mpr (List.mem_append_left _ atEvent)
    · exact cover ys later e atEvent

private theorem advance (wf : s.net.WellFormed nativeSignature [.neg]) (a : Prefix policy s) (depth : Nat) :
    ∃ b, Extends a b ∧ Horizon b depth := by
  let batch := FiniteScheduleEnumeration.prefixes (oracle policy) s depth
  obtain ⟨b,ext,cover⟩ := sweep wf a batch (fun _ mem => (FiniteScheduleEnumeration.mem_prefixes_iff.mp mem).imp fun _ h => h.1)
  exact ⟨b,ext,fun path len => cover _ (FiniteScheduleEnumeration.mem_prefixes_iff.mpr ⟨_,path,len⟩)⟩

/-- One nested sequence of actual native prefixes. It is chosen from
    the totalized producer policy before any source coverage premise. -/
noncomputable def stage (policy : Policy) (s : RefState) (wf : s.net.WellFormed nativeSignature [.neg]) :
    Nat → Prefix policy s
  | 0 => ⟨[],s,.nil⟩
  | h+1 => (advance wf (stage policy s wf h) (h+1)).choose

theorem nested (policy : Policy) (s : RefState) (wf : s.net.WellFormed nativeSignature [.neg]) (h : Nat) :
    Extends (stage policy s wf h) (stage policy s wf (h+1)) :=
  (advance wf (stage policy s wf h) (h+1)).choose_spec.1

theorem horizon (policy : Policy) (s : RefState) (wf : s.net.WellFormed nativeSignature [.neg]) (h : Nat) :
    Horizon (stage policy s wf h) h := by
  cases h with
  | zero =>
    intro xs u _ len e mem
    obtain rfl : xs = [] := by simpa using len
    exact mem
  | succ n => exact (advance wf (stage policy s wf n) (n+1)).choose_spec.2

/-- The check on one stage contains no universal quantifier over native
    schedules. The same definition covers nonnormalizing source terms. -/
def StagesPass (D : Reports) (P : SourceDecisionView.Inputs) (closed : ∀ {A t}, P A t → t.Closed) : Prop :=
  ∀ {A t}, (inp : P A t) → ∀ h,
    let s := refInit A t
    let a := stage (choose D t s.initialNet) s (compileRoot_wellFormed A t (closed inp)) h
    Trace (Fires (reader D) t) a.frames s a.last

theorem covered_iff (ok : SourceReportSchedules.Consistent D) (closed : ∀ {A t}, P A t → t.Closed) :
    SourceDecisionView.Covered (reader D) P ↔ StagesPass D P closed := by
  constructor
  · intro cover A t inp h
    exact (SourceReportSchedules.canonical_of_covered ok cover inp _ _).mp (stage _ _ _ h).path
  · intro checks site
    let A := site.placement
    let t := site.term
    let s := refInit A t
    let pol := choose D t s.initialNet
    have wf := compileRoot_wellFormed A t (closed site.allowed)
    have allNative : ∀ xs u, Trace (RefFire (oracle pol)) xs s u ↔ Trace (Fires (reader D) t) xs s u := by
      intro xs u
      constructor
      · intro path
        exact SourceReportSchedules.admitted_of_events (checks site.allowed xs.length) path
          (horizon pol s wf xs.length path (Nat.le_refl _))
      · exact SourceReportSchedules.canonical_trace ok
    let one : SourceDecisionView.Inputs := fun B v => B = A ∧ v = t
    have rep : ReachableSourceReference.Represents (reader D) one (oracle pol) := by
      rintro _ _ ⟨rfl,rfl⟩
      exact allNative
    let atSite : SourceDecisionView.Site (reader D) one :=
      ⟨A,t,⟨rfl,rfl⟩,site.frames,site.state,site.positive,site.negative,site.path,site.live⟩
    exact ⟨_,(ReachableSourceReference.represents_iff.mp rep atSite _).mpr rfl⟩

open ReachableSourceReference (Represents closedInputs TerminalResult ExpansionClosed)
open SourceReportSchedules (completion)
open SourceTableReference (paired)

abbrev ClosedStages (D : Reports) := StagesPass D closedInputs (fun ct => ct)

theorem exact_iff (ok : SourceReportSchedules.Consistent D) :
    Represents (reader D) closedInputs (completion D) ↔ ClosedStages D := by
  rw [ClosedStages,← covered_iff ok]
  constructor
  · exact fun rep => (SourceReportSchedules.determined_iff ok).mp
      ((ReachableSourceReference.exists_iff (fun ct => ct)).mp ⟨_,rep⟩)
  · exact fun cover => ((SourceReportSchedules.determined_iff ok).mpr cover).represents (fun ct => ct) (fun _ _ _ => false)

/-- The three source/reference obligations stand on their own. The first
    uses the nested prefixes, even for a diverging input. The latter two
    refer to native whole-net halts, an arbitrary fixed terminal observer,
    and backward halting along a needed source step for all-LAPP. -/
theorem reference_iff (ok : SourceReportSchedules.Consistent D) (obs : ReferenceObservation) :
    (Represents (reader D) closedInputs (completion D) ∧ ReferenceAdequate (paired (reader D)) (completion D) obs) ↔
      ClosedStages D ∧ TerminalResult (reader D) obs ∧ ExpansionClosed (reader D) := by
  constructor
  · rintro ⟨rep,adequate⟩
    exact ⟨(exact_iff ok).mp rep,(rep.observer_iff obs).mp adequate⟩
  · rintro ⟨all,h⟩
    have rep : Represents (reader D) closedInputs (completion D) := (exact_iff ok).mpr all
    exact ⟨rep,(rep.observer_iff obs).mpr h⟩

/-- Candidates, their terminal records, and their cost function are
    unchanged when replacing the universal coverage check by stages. -/
theorem meets_iff (ok : SourceReportSchedules.Consistent D) (obs : ReferenceObservation)
    (B : Implementation L M) (I : Interpretation L M) (physical : Observer L M) (F : Cost.Bound) :
    (Represents (reader D) closedInputs (completion D) ∧ MeetsSpec (paired (reader D)) (completion D) B I physical F obs) ↔
      ClosedStages D ∧ TerminalResult (reader D) obs ∧ ExpansionClosed (reader D) ∧
        SourceTableProblem.Work (reader D) B F ∧ ∃ sim : Refinement (completion D) B physical obs,
          (∀ r g, sim.related r g → I.represents g.val (graphOf r.net)) ∧
          (∀ r g c h e, sim.corresponds r g c h e → I.site r g.val c h.val e) := by
  constructor
  · rintro ⟨rep,meets⟩
    exact ⟨(exact_iff ok).mp rep,(rep.meets_observer_iff obs).mp meets⟩
  · rintro ⟨all,h⟩
    have rep : Represents (reader D) closedInputs (completion D) := (exact_iff ok).mpr all
    exact ⟨rep,(rep.meets_observer_iff obs).mpr h⟩

end S8S10.PortOrigin.SourceReportHorizons
