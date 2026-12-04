import S8S10.ReachableSourceReference
import S8S10.LampingReferenceTraces

namespace S8S10.PortOrigin.VisibleTerminalReference

open Schedule (Steps Terminal Trace)
open LampingProjection (LampingResult)
open SourceTableSemantics (Reader Justifies)
open ReachableSourceReference (Admitted Represents closedInputs)
open LampingReferenceTraces (AnyFire Accepts)
open TraceSourceJoin (contacts)

/-- Interface exposed to the terminal observer. Its input type can already
    be a quotient by node renaming and wire list order. -/
structure Reading (V : Type u) where
  denotes : V → Term → Prop
  unique : ∀ {x v w}, denotes x v → denotes x w → v = w

def Reading.observe (read : Reading V) (view : RefState → V) : ReferenceObservation :=
  ⟨fun r => read.denotes (view r), fun a b => read.unique a b⟩

/-- A terminal trace is fixed before a reference answer function is chosen. -/
structure Halt where
  term : Term
  placement : Placement
  frames : List Frame
  last : RefState
  closed : term.Closed
  raw : Trace AnyFire frames (refInit placement term) last
  stopped : NoActivePair nativeSignature last.net

def Halt.accepted (run : Halt) (o : Oracle) := Accepts o (contacts [] run.frames)

theorem Halt.accepted_iff (h : Halt) :
    h.accepted o ↔ Trace (RefFire o) h.frames (refInit h.placement h.term) h.last :=
  (LampingReferenceTraces.replay_iff h.raw).symm

def Halt.ofRun {t : Term} (ct : t.Closed) (tr : Trace (RefFire o) fs (refInit A t) r)
    (stop : Terminal (RefStep o) r) : Halt :=
  ⟨t,A,fs,r,ct,LampingReferenceTraces.forget tr,(ref_terminal_iff o r).mp stop⟩

theorem Halt.ofRun_accepted {t : Term} (ct : t.Closed) (tr : Trace (RefFire o) fs (refInit A t) r)
    (stop : Terminal (RefStep o) r) : (Halt.ofRun ct tr stop).accepted o :=
  (Halt.ofRun ct tr stop).accepted_iff.mpr tr

/-- Every actual whole-net halt must have a normalizable source, including
    on eager markings and in runs with no fan/fan interactions. -/
def NormalHalts (o : Oracle) : Prop :=
  ∀ h : Halt, h.accepted o → ∃ v, LampingResult h.term v

/-- A single visible terminal value must distinguish every pair of different
    source normal forms, even across different placements or input terms. -/
def Separates (view : RefState → V) (o : Oracle) : Prop :=
  ∀ (h j : Halt), h.accepted o → j.accepted o → view h.last = view j.last →
    ∀ {v w}, LampingResult h.term v → LampingResult j.term w → v = w

def readings (view : RefState → V) (o : Oracle) (x : V) (v : Term) : Prop :=
  ∃ h : Halt, h.accepted o ∧ view h.last = x ∧ LampingResult h.term v

theorem readings_iff (normal : NormalHalts o) (sep : Separates view o) (h : Halt) (accept : h.accepted o) :
    readings view o (view h.last) v ↔ LampingResult h.term v := by
  constructor
  · rintro ⟨j,hj,eq,res⟩
    obtain ⟨w,nf⟩ := normal h accept
    exact (sep j h hj accept eq res nf) ▸ nf
  · exact fun res => ⟨h,accept,rfl,res⟩

/-- Existence of a mathematical observer using exactly this view. Unseen
    values admit no reading in the constructed relation. No computation
    using the source term is required of a physical readback algorithm here. -/
theorem observer_iff (view : RefState → V) (o : Oracle) :
    (∃ read : Reading V, LampingReferenceTraces.TerminalSound o (read.observe view)) ↔
      NormalHalts o ∧ Separates view o := by
  constructor
  · rintro ⟨read,sound⟩
    have get (h : Halt) (accept : h.accepted o) : ∃ v, read.denotes (view h.last) v ∧ LampingResult h.term v :=
      sound h.closed (h.accepted_iff.mp accept).steps ((ref_terminal_iff o _).mpr h.stopped)
    refine ⟨fun h yes => (get h yes).imp (fun _ => And.right),?_⟩
    intro h j left right eq v w hv jw
    obtain ⟨a,ha,na⟩ := get h left
    obtain ⟨b,hb,nb⟩ := get j right
    have va := ((LampingProjection.lampingResult_iff h.closed).mp hv).unique ((LampingProjection.lampingResult_iff h.closed).mp na)
    have wb := ((LampingProjection.lampingResult_iff j.closed).mp jw).unique ((LampingProjection.lampingResult_iff j.closed).mp nb)
    exact va.trans ((read.unique (eq ▸ ha) hb).trans wb.symm)
  · rintro ⟨normal,sep⟩
    let read : Reading V := ⟨readings view o,by
      rintro x v w ⟨h,lh,le,vh⟩ ⟨j,rj,re,wj⟩
      exact sep h j lh rj (le.trans re.symm) vh wj⟩
    refine ⟨read,?_⟩
    intro t A k r ct pre stop
    obtain ⟨fs,tr,_⟩ := pre.labels
    let h := Halt.ofRun ct tr stop
    have accepted := Halt.ofRun_accepted ct tr stop
    obtain ⟨v,normal⟩ := normal h accepted
    exact ⟨v,⟨h,accepted,rfl,normal⟩,normal⟩

inductive Mode where
  | admitted
  | exact

def Mode.policy (mode : Mode) (R : Reader) (o : Oracle) : Prop := match mode with
  | .admitted => Admitted R closedInputs o
  | .exact => Represents R closedInputs o

def Mode.allows (mode : Mode) (R : Reader) (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop := match mode with
  | .admitted => Justifies R t r p n d
  | .exact => ∀ b, Justifies R t r p n b ↔ d = b

theorem Mode.policy_iff (mode : Mode) :
    mode.policy R o ↔ ∀ {A t k r p n}, t.Closed → Steps (RefStep o) k (refInit A t) r →
      HistoryOracle.LiveFan r p n → mode.allows R t r p n (o r p n) := by
  cases mode with
  | admitted => exact ReachableSourceReference.admitted_iff
  | exact =>
    refine ⟨?_,ReachableSourceReference.represents_of_native⟩
    intro rep A t k r p n ct pre live
    obtain ⟨fs,path,_⟩ := pre.labels
    exact ReachableSourceReference.represents_iff.mp rep
      ⟨A,t,ct,fs,r,p,n,(rep ct _ _).mp path,live⟩

def Frozen (o : Oracle) : Prop := ∀ {t v}, t.Closed → LampingResult t v →
  LampingFrozenCompleteness.Halts o (refInit allLAPP t)

/-- The existential observer does not get to see the past unless it is
    part of the declared view. Terminal soundness and the frozen positive
    requirement use the same oracle. -/
theorem outcomes_iff (view : RefState → V) (o : Oracle) :
    (∃ read : Reading V, LampingReferenceTraces.TerminalSound o (read.observe view) ∧
      LampingReferenceTraces.Complete (read.observe view) o) ↔ NormalHalts o ∧ Separates view o ∧ Frozen o := by
  constructor
  · rintro ⟨read,sound,complete⟩
    obtain ⟨normal,separates⟩ := (observer_iff view o).mp ⟨read,sound⟩
    refine ⟨normal,separates,?_⟩
    intro t v ct nf
    obtain ⟨k,r,pre,stop,_⟩ := LampingReferenceTraces.returning_iff.mp (complete ct nf)
    exact ⟨k,r,pre,stop⟩
  · rintro ⟨normal,separates,frozen⟩
    obtain ⟨read,sound⟩ := (observer_iff view o).mpr ⟨normal,separates⟩
    refine ⟨read,sound,?_⟩
    intro t v ct nf
    obtain ⟨k,r,pre,stop⟩ := frozen ct nf
    obtain ⟨w,seen,result⟩ := sound ct pre stop
    have eq := ((LampingProjection.lampingResult_iff ct).mp result).unique ((LampingProjection.lampingResult_iff ct).mp nf)
    exact LampingReferenceTraces.returning_iff.mpr ⟨k,r,pre,stop,eq ▸ seen⟩

theorem public_exact (rep : Represents R closedInputs o) (view : RefState → V) :
    (∃ read : Reading V, ReferenceAdequate (SourceTableReference.paired R) o (read.observe view)) ↔
      NormalHalts o ∧ Separates view o ∧ Frozen o := by
  rw [← outcomes_iff]
  constructor
  · rintro ⟨read,base⟩
    obtain ⟨_,sound,complete⟩ := (LampingProjection.referenceAdequate_iff_lamping ..).mp base
    exact ⟨read,sound,fun ct nf => LampingReferenceTraces.returning_iff.mpr (complete ct nf)⟩
  · rintro ⟨read,sound,complete⟩
    exact ⟨read,(LampingProjection.referenceAdequate_iff_lamping ..).mpr
      ⟨rep.answers,sound,fun ct nf => LampingReferenceTraces.returning_iff.mp (complete ct nf)⟩⟩

end S8S10.PortOrigin.VisibleTerminalReference
