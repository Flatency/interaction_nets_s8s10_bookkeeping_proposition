import S8S10.NestedProjectionMeeting

namespace S8S10.PortOrigin.NestedProjectionTerminal

open NestedProjectionMeeting (source projection closed marks canonical)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace Terminal MaximalRun)

def normalForm := Term.lam projection

theorem normal : source.NormalFormOf normalForm := Term.normalizeFor_sound (fuel := 2) (by decide)

private def count (outer inner : Bool) := 12 + (!outer).toNat + (!inner).toNat
def stepsNeeded (A : Placement) := count (A []) (A [.fn,.body])

private theorem computed (outer inner : Bool) :
    (ReferenceDriver.finish? compareRequests (count outer inner) (refInit (marks outer inner) source)).bind
      (fun r => (Readback.readAt r.net 8 [] (.pin 0)).map (fun t => (r.past.length,t))) =
      some (count outer inner,normalForm) := by
  cases outer <;> cases inner <;> decide +kernel

/-- A checked driver execution for each marking. Its history length is the
    actual number of contractions, and its terminal graph reads λw.K. -/
theorem finish (A : Placement) :
    ∃ r, ReferenceDriver.finish? compareRequests (stepsNeeded A) (refInit A source) = some r ∧
      Steps (RefStep compareRequests) (stepsNeeded A) (refInit A source) r ∧
      Terminal (RefStep compareRequests) r ∧ ReadsRoot r.net normalForm := by
  have cert := computed (A []) (A [.fn,.body])
  rw [← canonical A] at cert
  obtain ⟨r,done_,result⟩ := Option.bind_eq_some_iff.mp cert
  obtain ⟨t,read,pair⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨len,rfl⟩ := Prod.mk.inj pair
  obtain ⟨⟨_,_,path⟩,stop⟩ := ReferenceDriver.sound done_
  obtain ⟨fs,tr,_⟩ := path.labels
  have hist : r.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace tr
  rw [hist,List.length_reverse] at len
  exact ⟨r,done_,by simpa only [stepsNeeded,← len] using tr.steps,stop,8,read⟩

theorem bounded (A : Placement) : FrontCopyFanRefinement.BoundedCopies A source := by
  obtain ⟨r,done_,_⟩ := finish A
  exact (FrontCopyFanRefinement.halt_iff_bounded_copies closed A).mp ⟨_,r,done_⟩

private abbrev machine := FrontCopyMachine.implementation
abbrev initial (A : Placement) := S8S10.start machine A source closed

private theorem visible {g h : Live machine} {c} (e : LiveFire machine g c h) : c.commit.isSome :=
  FrontCopyMachine.commit_visible e

/-- Every maximal physical schedule terminates after the stated number
    of contractions. Every terminal charge trace pays exactly that work. -/
theorem all_maximal (A : Placement) :
    ∃ h, Steps (RunStep machine) (stepsNeeded A) (initial A) h ∧ Terminal (RunStep machine) h ∧
      (∀ v, AmbientCopySpec.physical h.val v ↔ normalForm = v) ∧
      (∀ out, MaximalRun (RunStep machine) (initial A) out → out = some (stepsNeeded A,h)) ∧
      ∀ cs g, Trace (LiveFire machine) cs (initial A) g → Terminal (RunStep machine) g →
        Cost.work (managerCount (machine.initial A source)) cs = stepsNeeded A := by
  obtain ⟨_,_,run,stop,read⟩ := finish A
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨h,path,rel⟩ := sim.replay_length visible (sim.initial A source closed) run
  have final := sim.coupled_halt visible rel stop
  exact ⟨h,path,final,fun _ => (sim.observe rel final _).trans (AmbientCopySpec.of_ordinary read),
    fun _ => Schedule.maximalOutcome sim.diamond path final,
    fun _ _ tr halt => FrontCopyFanRefinement.work_eq_reference closed run stop tr halt⟩

theorem terminal_read (run : Steps (RefStep compareRequests) k (refInit A source) r)
    (stop : Terminal (RefStep compareRequests) r) :
    k = stepsNeeded A ∧ ∀ v, AmbientCopySpec.reference.denotes r v ↔ normalForm = v := by
  obtain ⟨h,path,final,meaning,_,_⟩ := all_maximal A
  let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
  obtain ⟨g,other,rel⟩ := sim.replay_length visible (sim.initial A source closed) run
  have ends := sim.coupled_halt visible rel stop
  obtain ⟨rfl,len⟩ := (Schedule.randomDescent sim.diamond path final).1 other ends
  exact ⟨len,fun _ => (sim.observe rel ends _).symm.trans (meaning _)⟩

theorem driver_sound (found : ReferenceDriver.finish? compareRequests k (refInit A source) = some r) :
    ∃ v, AmbientCopySpec.reference.denotes r v ∧ Quot.mk Term.Beta source = Quot.mk Term.Beta v := by
  obtain ⟨⟨_,_,run⟩,stop⟩ := ReferenceDriver.sound found
  exact ⟨normalForm,((terminal_read run stop).2 _).mpr rfl,
    (Term.churchRosser ..).mpr ⟨_,normal.1,.refl _⟩⟩

end S8S10.PortOrigin.NestedProjectionTerminal
