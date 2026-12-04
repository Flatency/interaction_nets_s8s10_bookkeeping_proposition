import S8S10.DemandTerminal
import S8S10.PortOriginTrace
import S8S10.AllOrdersExample

namespace S8S10.MixedUnreadable

open PortOrigin.Trace (Move runScript scriptOK script_reachable)

/-- λh.(λx.x x)(λz.h z). The only eager application in the mixed
    placement is the neutral application underneath the argument lambda. -/
def source : Term := .lam (.app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 1) (.var 0))))
def placement : Placement := fun addr => addr == [.body,.arg,.body]
def eager : Placement := fun _ => true
def normalForm : Term := .lam (.app (.var 0) (.lam (.app (.var 1) (.var 0))))

theorem closed : source.Closed := by simp [source,Term.Closed,Term.Scoped]
theorem source_nf : source.NormalFormOf normalForm := Term.normalizeFor_sound (fuel := 2) (by decide +kernel)

private def mixedMoves : List Move :=
  [⟨1,0,.lam,.nfrcNeg⟩, ⟨2,10,.lapp,.nfrcNeg⟩, ⟨3,11,.lam,.app⟩,
   ⟨4,12,.lapp,.nfrcNeg⟩, ⟨6,5,.lam,.dupNeg⟩, ⟨9,7,.nfrcPos,.app⟩,
   ⟨15,13,.lam,.app⟩, ⟨17,20,.dupPos,.nfrcNeg⟩, ⟨16,22,.lam,.nfrcNeg⟩,
   ⟨21,18,.nfrcPos,.dupNeg⟩, ⟨26,23,.nfrcPos,.nfrcNeg⟩, ⟨28,14,.nfrcPos,.nfrcNeg⟩,
   ⟨29,27,.nfrcPos,.nfrcNeg⟩]

private def eagerMoves : List Move :=
  [⟨1,0,.lam,.nfrcNeg⟩, ⟨3,2,.lam,.app⟩, ⟨6,5,.lam,.dupNeg⟩, ⟨9,7,.nfrcPos,.app⟩,
   ⟨11,4,.lam,.app⟩, ⟨13,16,.dupPos,.nfrcNeg⟩, ⟨12,18,.lam,.nfrcNeg⟩, ⟨17,14,.nfrcPos,.dupNeg⟩,
   ⟨22,19,.nfrcPos,.nfrcNeg⟩, ⟨24,10,.nfrcPos,.nfrcNeg⟩, ⟨25,23,.nfrcPos,.nfrcNeg⟩]

def finish := runScript (refInit placement source) mixedMoves
def eagerFinish := runScript (refInit eager source) eagerMoves

private def rejected (r : RefState) : Bool :=
  ReferenceCertificate.stopped r.net && r.past.all (·.action.pairing.isNone) &&
    (Readback.readAt r.net (Readback.fuelBound r.net) [] (.pin 0)).isNone

structure Failure (o : Oracle) (A : Placement) (n : Nat) (r : RefState) : Prop where
  run : Schedule.Steps (RefStep o) n (refInit A source) r
  terminal : Schedule.Terminal (RefStep o) r
  noFans : ∀ f ∈ r.past, f.action.pairing = none
  noRead : ∀ v, ¬ ReadsRoot r.net v

private theorem rejected_run (o : Oracle) (ok : scriptOK (refInit A source) ms = true)
    (bad : rejected (runScript (refInit A source) ms) = true) :
    Failure o A ms.length (runScript (refInit A source) ms) := by
  simp only [rejected,Bool.and_eq_true,List.all_eq_true,Option.isNone_iff_eq_none] at bad
  exact ⟨script_reachable o _ _ ok,(ReferenceCertificate.stopped_iff o _).mp bad.1.1,bad.1.2,
    fun _ read => by have h := Readback.readsRoot_iff_bound.mp read; rw [bad.2] at h; contradiction⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem complete (o : Oracle) : Failure o placement 13 finish :=
  rejected_run (ms := mixedMoves) o (by decide +kernel) (by decide +kernel)

theorem eager_complete (o : Oracle) : Failure o eager 11 eagerFinish :=
  rejected_run (ms := eagerMoves) o (by decide +kernel) (by decide +kernel)

theorem no_read (v : Term) : ¬ ReadsRoot finish.net v := (complete (fun _ _ _ => false)).noRead v

/-- The shared application has at its argument a positive fan principal,
    for which the public syntax reader returns stuck. -/
theorem blocked_argument :
    Readback.mate finish.net (.port 19 1) = some (.port 24 0) ∧
    Readback.label finish.net 24 = some .dupPos ∧ Readback.view finish.net (.port 19 1) = .stuck :=
  ⟨by decide +kernel,by decide +kernel,rfl⟩

/-- Terminal soundness for every placement as currently specified is
    impossible, independently of any candidate bookkeeping implementation. -/
theorem not_adequate (meaning : Paired) (o : Oracle) : ¬ ReferenceAdequate meaning o := by
  intro adequate
  have witness := complete o
  obtain ⟨v,seen,_⟩ := adequate.sound closed witness.run witness.terminal
  exact witness.noRead v seen

theorem not_meets {R M} (meaning : Paired) (o : Oracle) (B : Implementation R M)
    (I : Interpretation R M) (read : Observer R M) (F : Cost.Bound) : ¬ MeetsSpec meaning o B I read F :=
  fun spec => not_adequate meaning o spec.1

end S8S10.MixedUnreadable
