import S8S10.LocalFanPatchRefinement
import S8S10.TerminalObservation

namespace S8S10.PortOrigin.LocalFanPatch

open Schedule (Trace)
open SourceTableSemantics (Fires)

variable (K : Policy R)

/-- A source-table terminal witness includes the input and placement. -/
structure SourceHalt (S : SourceTableSemantics.Reader) where
  placement : Placement
  term : Term
  closed : term.Closed
  frames : List Frame
  last : RefState
  path : Trace (Fires S term) frames (refInit placement term) last
  stopped : ReferenceCertificate.stopped last.net = true

/-- Quotient equality includes record labels and all auxiliary slots. -/
def Separates (S : SourceTableSemantics.Reader) (obs : ReferenceObservation) : Prop :=
  ∀ a b : SourceHalt S, graphOf (decode K a.last) = graphOf (decode K b.last) →
    ∀ v, obs.denotes a.last v ↔ obs.denotes b.last v

/-- Test retained information against UTLC alone. The two source runs can
    have different lengths, placements and copy histories. -/
def SeparatesNormalForms (S : SourceTableSemantics.Reader) : Prop :=
  ∀ (a b : SourceHalt S) {v w}, a.term.NormalFormOf v → b.term.NormalFormOf w → v ≠ w →
    graphOf (decode K a.last) ≠ graphOf (decode K b.last)

theorem separates_iff (sound : SourceTableProblem.Sound S obs) :
    Separates K S obs ↔ SeparatesNormalForms K S := by
  have answers (a : SourceHalt S) (v) : obs.denotes a.last v ↔ a.term.NormalFormOf v := by
    obtain ⟨w,root,nf⟩ := sound a.closed a.path a.stopped
    exact ⟨fun seen => obs.unique root seen ▸ nf,fun valid => nf.unique valid ▸ root⟩
  constructor
  · intro sep a b v w l r apart same
    have seen := (sep a b same v).mp ((answers a v).mpr l)
    exact apart (((answers b v).mp seen).unique r)
  · intro sep a b same v
    obtain ⟨x,_,ax⟩ := sound a.closed a.path a.stopped
    obtain ⟨y,_,by_⟩ := sound b.closed b.path b.stopped
    have eq : x = y := Classical.byContradiction fun ne => sep a b ax by_ ne same
    subst y
    rw [answers a,answers b]
    exact ⟨fun av => ax.unique av ▸ by_,fun bv => by_.unique bv ▸ ax⟩

/-- Existence of a partial mathematical graph reader. Without a further
    construction this criterion assigns no evaluator or readback cost. -/
theorem reader_iff : (∃ output : Graph (Node R) → Option Term,
    Reads K S (fun g v => output g = some v) obs) ↔ Separates K S obs := by
  classical
  constructor
  · rintro ⟨output,reads⟩ a b eq v
    have l := reads a.closed a.path a.stopped v
    have r := reads b.closed b.path b.stopped v
    exact l.symm.trans (eq ▸ r)
  · intro sep
    let seen (g : Graph (Node R)) (v : Term) :=
      ∃ a : SourceHalt S, graphOf (decode K a.last) = g ∧ obs.denotes a.last v
    let output (g : Graph (Node R)) := if hit : ∃ v, seen g v then some hit.choose else none
    refine ⟨output,?_⟩
    intro A t fs r ct path stop v
    let a : SourceHalt S := ⟨A,t,ct,fs,r,path,stop⟩
    have atRoot (w) : seen (graphOf (decode K r)) w ↔ obs.denotes r w := by
      constructor
      · rintro ⟨b,eq,hw⟩
        exact (sep b a eq w).mp hw
      · exact fun hw => ⟨a,rfl,hw⟩
    change output (graphOf (decode K r)) = some v ↔ _
    dsimp only [output]
    split
    · rename_i hit
      have value := (atRoot _).mp hit.choose_spec
      exact ⟨fun eq => Option.some.inj eq ▸ value,fun hv => congrArg some (obs.unique value hv)⟩
    · rename_i miss
      constructor
      · intro eq; cases eq
      · intro hv; exact (miss ⟨v,(atRoot _).mpr hv⟩).elim

theorem reads_of_meets {read : Observer (Option R) Empty} (exact : Decisions K S) (fallback : Oracle)
    (met : MeetsSpec (SourceTableReference.paired S) (SourcePrefixReplay.completeWith
      (SourceTableReference.answer S) fallback) (implementation K) (interpretation K) read F obs) :
    Reads K S read obs := by
  have nativeMet := (OracleTransport.AgreeOnRuns.meets_iff (public_agreement K exact fallback)).mpr met
  intro A t fs r ct path stop v
  have native := (SourceDecisionView.exact_iff_traces.mp exact ct fs r).mpr path
  have end_ := (ReferenceCertificate.stopped_iff (oracle K) r).mp stop
  have correct : obs.denotes r v ↔ t.NormalFormOf v := nativeMet.1.terminal_iff_normalFormOf ct native.steps end_
  obtain ⟨h,rep,tr,halt⟩ := physical_halt K ct native end_
  obtain ⟨base,_,sim,_⟩ := nativeMet
  obtain ⟨⟨w,readW⟩,valid⟩ := completed_sound base sim ct tr halt
  rw [← rep]
  exact ⟨fun hit => correct.mpr (valid v hit),
    fun hv => (valid w readW).unique (correct.mp hv) ▸ readW⟩

/-- Eliminate the existential graph observer from the public specification.
    Under exact pairing, separation tests the remaining information in the
    stopped graph even across different compiled inputs and schedules. -/
theorem exists_observer_iff (exact : Decisions K S) (fallback : Oracle) :
    (∃ output : Graph (Node R) → Option Term, MeetsSpec (SourceTableReference.paired S)
      (SourcePrefixReplay.completeWith (SourceTableReference.answer S) fallback)
      (implementation K) (interpretation K) (fun g v => output g = some v) F obs) ↔
    SourceTableProblem.Sound S obs ∧ SourceTableProblem.FrozenComplete S obs ∧ SeparatesNormalForms K S ∧
      ∀ {A t fs r}, t.Closed → Trace (Fires S t) fs (refInit A t) r → ReferenceCertificate.stopped r.net = true →
        fs.length ≤ F (compileRoot A t).nodes.length fs.length := by
  constructor
  · rintro ⟨out,met⟩
    have reads : Reads K S (fun g v => out g = some v) obs := reads_of_meets K exact fallback met
    obtain ⟨sound,frozen,bound⟩ := (meets_iff K exact reads fallback).mp met
    exact ⟨sound,frozen,(separates_iff K sound).mp ((reader_iff K).mp ⟨out,reads⟩),bound⟩
  · rintro ⟨sound,frozen,sep,bound⟩
    obtain ⟨out,reads⟩ := (reader_iff K).mpr ((separates_iff K sound).mpr sep)
    exact ⟨out,(meets_iff K exact reads fallback).mpr ⟨sound,frozen,bound⟩⟩

end S8S10.PortOrigin.LocalFanPatch
