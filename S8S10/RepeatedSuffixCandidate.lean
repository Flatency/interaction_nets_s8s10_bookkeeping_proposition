import S8S10.RepeatedSuffixAnn

namespace S8S10.PortOrigin.RepeatedSuffixCandidate
open RepeatedSource (source)
open RepeatedBirthPublicComm (reader)
open Trace (Move)
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

/-- Literal native moves in one candidate suffix. At a fan pair this proposes
ANN; the original public report is a separate, undischarged obligation below. -/
def moves : List Move :=
  [⟨41,36,.dupPos,.dupNeg⟩,⟨40,37,.dupPos,.dupNeg⟩,
   ⟨20,17,.dupPos,.eraNeg⟩,⟨9,41,.lam,.eraNeg⟩,⟨42,43,.eraPos,.eraNeg⟩,
   ⟨7,40,.lam,.eraNeg⟩,⟨41,42,.eraPos,.eraNeg⟩,
   ⟨3,0,.lam,.nfrcNeg⟩,⟨4,42,.lapp,.nfrcNeg⟩,⟨5,43,.lapp,.app⟩,
   ⟨41,45,.nfrcPos,.app⟩,⟨49,46,.nfrcPos,.app⟩,⟨52,44,.nfrcPos,.nfrcNeg⟩,
   ⟨23,51,.lapp,.nfrcNeg⟩,⟨27,52,.lam,.app⟩,⟨35,53,.lapp,.nfrcNeg⟩,
   ⟨31,39,.lam,.dupNeg⟩,⟨56,54,.lam,.app⟩,⟨58,59,.dupPos,.dupNeg⟩,
   ⟨57,55,.lam,.nfrcNeg⟩,⟨59,60,.nfrcPos,.nfrcNeg⟩,
   ⟨22,48,.lapp,.nfrcNeg⟩,⟨26,59,.lam,.app⟩,⟨34,60,.lapp,.nfrcNeg⟩,
   ⟨30,38,.lam,.dupNeg⟩,⟨63,61,.lam,.app⟩,⟨65,66,.dupPos,.dupNeg⟩,
   ⟨64,62,.lam,.nfrcNeg⟩,⟨66,67,.nfrcPos,.nfrcNeg⟩]

def frame (r : RefState) (m : Move) := frameOf (fun _ _ _ => true) r m.i m.j m.a m.b
def advance (r : RefState) (m : Move) : RefState :=
  ⟨contract nativeSignature r.net m.i m.j m.a m.b ((nativeRhs true m.a m.b).getD default),
    frame r m :: r.past⟩
def run : RefState → List Move → RefState
  | r,[] => r
  | r,m::ms => run (advance r m) ms
def frames : RefState → List Move → List Frame
  | _,[] => []
  | r,m::ms => frame r m :: frames (advance r m) ms

private def Legal : RefState → List Move → Prop
  | _,[] => True
  | r,m::ms => ActiveAt nativeSignature r.net m.i m.j m.a m.b ∧
    (nativeRhs true m.a m.b).isSome = true ∧ Legal (advance r m) ms
private instance (g : Net Tag) (p n : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g p n a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance
private def legalB : RefState → List Move → Bool
  | _,[] => true
  | r,m::ms => decide (ActiveAt nativeSignature r.net m.i m.j m.a m.b) &&
      (nativeRhs true m.a m.b).isSome && legalB (advance r m) ms
private theorem legalB_sound (h : legalB r ms = true) : Legal r ms := by
  induction ms generalizing r with
  | nil => trivial
  | cons m ms ih =>
    simp only [legalB,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,ih h.2⟩

/-- Only actual fan requests appear here; every request carries the complete
pre-state of this particular suffix, not an assigned name or oracle answer. -/
def requests : RefState → List Move → List (RefState × Nat × Nat)
  | _,[] => []
  | r,m::ms => if (actionOf m.a m.b true).pairing.isSome then
      (r,m.i,m.j) :: requests (advance r m) ms
    else requests (advance r m) ms

def Paid (r : RefState) (ms : List Move) : Prop :=
  ∀ x ∈ requests r ms, SourceTableSemantics.Justifies reader source x.1 x.2.1 x.2.2 true

private theorem pairing (m : Move) :
    (actionOf m.a m.b true).pairing = if m.a == .dupPos && m.b == .dupNeg then some true else none := by
  cases m with | mk _ _ a b => cases a <;> cases b <;> rfl

private theorem legal_trace (ok : Legal r ms) (paid : Paid r ms) :
    Schedule.Trace (SourceTableSemantics.Fires reader source) (frames r ms) r (run r ms) := by
  induction ms generalizing r with
  | nil => exact .nil
  | cons m ms ih =>
    obtain ⟨live,rhs,tail⟩ := ok
    have rule : nativeRhs true m.a m.b = some ((nativeRhs true m.a m.b).getD default) := by
      cases h : nativeRhs true m.a m.b <;> simp_all
    have edge : RefFire (fun _ _ _ => true) r (frame r m) (advance r m) := .fire live rule
    have pair := pairing m
    apply Schedule.Trace.cons (SourceTableSemantics.of_justified edge ?_) (ih tail ?_)
    · intro b hit
      change (actionOf m.a m.b true).pairing = some b at hit
      have eq : b = true := by
        rw [pair] at hit
        split at hit
        · exact (Option.some.inj hit).symm
        · contradiction
      subst b
      exact paid (r,m.i,m.j) (by simp [requests,hit])
    · intro x mem
      apply paid x
      simp only [requests]
      split
      · exact List.mem_cons_of_mem _ mem
      · exact mem

abbrev start := RepeatedSuffixAnn.next
def finish := run start moves

private theorem checked : Legal start moves := legalB_sound (by decide +kernel)

theorem request_ids : (requests start moves).map (fun x => (x.2.1,x.2.2)) =
    [(41,36),(40,37),(58,59),(65,66)] := by decide +kernel

/-- Exact source-report gap, under the original lifted GeneralPortReference.
No hypothesis claims equality of the final terms or changes the reader. -/
def RemainingReports : Prop := Paid start moves

theorem public_suffix (paid : RemainingReports) :
    Schedule.Trace (SourceTableSemantics.Fires reader source)
      (frames start moves) start finish := legal_trace checked paid

private def passive : Wire → Bool
  | (.port _ 0,.port _ 0) => false
  | _ => true

theorem passive_finish : finish.net.wires.all passive = true := by decide +kernel

theorem no_active_finish : NoActivePair nativeSignature finish.net := by
  intro i j a b live
  rcases live.2.2.2.2.2 with one | two <;>
    exact Bool.noConfusion (List.all_eq_true.mp passive_finish _ (by assumption))

theorem terminal_finish : Schedule.Terminal
    (Schedule.Unlabelled (SourceTableSemantics.Fires reader source)) finish := by
  rintro z ⟨f,⟨bit,edge⟩,_⟩
  cases edge with | fire live rule => exact no_active_finish _ _ _ _ live

/-- The concrete passive endpoint is still a well-formed native graph. -/
theorem finish_wellFormed : finish.net.WellFormed nativeSignature [.neg] := by decide +kernel

def normalForm : Term := .lam (.app (.app (.var 0) RepeatedSource.idTerm) RepeatedSource.idTerm)
theorem finish_read : Readback.readAt finish.net 8 [] (.pin 0) = some normalForm := by decide +kernel

theorem source_normal : source.NormalFormOf normalForm := by
  apply Term.normalizeFor_sound (fuel := 7)
  decide +kernel

private theorem frames_length (r : RefState) (ms : List Move) : (frames r ms).length = ms.length := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => simpa [frames] using congrArg Nat.succ (ih (advance r m))

/-- Conditional ordinary whole-net halt: exactly four original D0 reports
remain to turn the 29-step native suffix into a 39-step public execution. -/
theorem ordinary_halt_of_reports (paid : RemainingReports) :
    ∃ fs, Schedule.Trace (SourceTableSemantics.Fires reader source) fs
      RepeatedTrace.initial finish ∧ fs.length = 39 ∧
      Schedule.Terminal (Schedule.Unlabelled (SourceTableSemantics.Fires reader source)) finish := by
  obtain ⟨fs,pre,len⟩ := RepeatedSuffixAnn.public_prefix
  exact ⟨fs ++ frames start moves,pre.append (public_suffix paid),
    by simp [len,frames_length,moves],terminal_finish⟩
end S8S10.PortOrigin.RepeatedSuffixCandidate
