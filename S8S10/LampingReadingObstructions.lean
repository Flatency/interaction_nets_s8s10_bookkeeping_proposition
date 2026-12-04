import S8S10.LampingReferenceCorrect
import S8S10.LampingReadingAudit
import S8S10.SalikhmetovSource
import S8S10.ReferenceDriver

namespace S8S10.PortOrigin.LampingReadingObstructions

open Lamping
open ReferenceExamples (dupTerm idTerm omega)
open LampingContactReadings (Table Allows Observed)
open LampingReadingSpec (PermittedFire)
open Schedule (Steps Terminal Unlabelled)

private def allApp : Placement := fun _ => true
private def ann : Oracle := fun _ _ _ => true

private def annAfter (r : RefState) (p n : Nat) : RefState :=
  ⟨contract nativeSignature r.net p n .dupPos .dupNeg ((nativeRhs true .dupPos .dupNeg).get (by decide)),
   frameOf ann r p n .dupPos .dupNeg :: r.past⟩

private theorem ann_fire (live : HistoryOracle.LiveFan r p n) :
    RefFire ann r (frameOf ann r p n .dupPos .dupNeg) (annAfter r p n) :=
  .fire live (Option.some_get _).symm

/-- This check only uses the audit at the fan frames actually fired.
    The soundness theorem for that audit covers arbitrary source histories. -/
private def checks (t : Term) (fuel : Nat) (past : List Frame) : List Frame → Bool
  | [] => true
  | f :: fs =>
    (f.action.pairing.all fun d =>
      let r : RefState := ⟨f.before,past⟩
      (ProducerBindingTransport.key r f.positiveId f.negativeId).all fun pair =>
        LampingReadingAudit.audit t r.initialNet pair d fuel) && checks t fuel (f :: past) fs

private theorem checked_trace (run : Schedule.Trace (RefFire o) fs r z)
    (ok : checks t fuel r.past fs = true) : Schedule.Trace (PermittedFire t) fs r z := by
  induction run with
  | nil => exact .nil
  | @cons r f s fs z edge tail ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    have before : f.before = r.net := by cases edge; rfl
    have past : s.past = f :: r.past := by cases edge; rfl
    refine .cons ⟨⟨o,edge⟩,?_⟩ (ih (past ▸ rest))
    intro d bit xs h
    obtain ⟨pair,named,rep⟩ := h
    simp only [bit,Option.all_some,before] at head
    exact LampingReadingAudit.audit_sound (by simpa [named] using head) rep

private theorem recorded {o : Oracle} (pre : Steps (RefStep o) k (refInit A t) r) :
    Schedule.Trace (RefFire o) r.past.reverse (refInit A t) r := by
  obtain ⟨fs,tr,_⟩ := pre.labels
  simpa only [FixedReference.past_of_trace tr,refInit,List.append_nil,List.reverse_reverse] using tr

private theorem no_nf_of_omega {t : Term} (red : t.Reduces omega) (v : Term) : ¬ t.NormalFormOf v := by
  rintro ⟨toV,nf⟩
  obtain ⟨w,fromV,fromOmega⟩ := toV.confluent red
  obtain rfl := SourceHistoryContext.omega_reduces fromOmega
  cases fromV with
  | refl => contradiction
  | step edge _ => exact (Term.normal_iff_no_beta _).mp nf _ edge

private theorem initial_observation {t : Term} (ct : t.Closed)
    (named : ProducerBindingTransport.key r p n = some key)
    (obs : LampingPrefixObservation.observe t r.initialNet key [] = some cells) :
    Observed t r p n cells := by
  let whole := Lambda.CompleteDerivation.nil (LampingProjection.encode t)
  obtain ⟨s,read⟩ := (LampingPrefixObservation.observe_iff ct whole).mp obs
  exact ⟨key,named,.producers whole read⟩

namespace EmptyDiagonal

/-- D (λy. D y), with D = λx. x x. -/
def source : Term := .app dupTerm (.lam (.app dupTerm (.var 0)))
private abbrev seed := refInit allApp source
private def script : List Trace.Move :=
  [⟨2,1,.lam,.app⟩,⟨5,4,.lam,.dupNeg⟩,⟨10,3,.lam,.app⟩,⟨7,6,.lam,.app⟩]
def contact := Trace.runScript seed script

theorem closed : source.Closed := by simp [source,dupTerm,Term.Closed,Term.Scoped]

theorem no_nf (v : Term) : ¬ source.NormalFormOf v :=
  no_nf_of_omega (.step (.arg (.body (.contract _ _))) (.refl _)) v

theorem reached (o : Oracle) : Steps (RefStep o) 4 seed contact :=
  Trace.script_reachable o seed script (by decide +kernel)

theorem live : HistoryOracle.LiveFan contact 12 9 :=
  (First.mem_moves contact.net ⟨12,9,.dupPos,.dupNeg⟩).mp (by decide +kernel)

def pair := (ProducerBindingTransport.key contact 12 9).get (by decide +kernel)
theorem named : ProducerBindingTransport.key contact 12 9 = some pair := (Option.some_get _).symm

def empty : Table := fun _ _ => some []

/-- The history is the empty complete family history from the translation.
    Both producer queries resolve, but their lexical intersection is empty. -/
theorem observation : Observed source contact 12 9 empty := by
  let st := (LampingPrefixObservation.stage source contact.initialNet pair []).get (by decide +kernel)
  have found : LampingPrefixObservation.stage source contact.initialNet pair [] = some st := (Option.some_get _).symm
  have matrix : st.cells contact.initialNet pair = empty := by
    funext i j; cases i <;> cases j <;> decide +kernel
  have obs : LampingPrefixObservation.observe source contact.initialNet pair [] = some empty := by
    simp [LampingPrefixObservation.observe,found,matrix]
  exact initial_observation closed named obs

theorem no_choice : ¬ ∃ d, Allows source contact 12 9 d :=
  LampingContactReadings.no_choice_iff.mpr (.inl ⟨false,empty,[],observation,rfl,rfl⟩)

theorem permitted_prefix : Steps (Unlabelled (PermittedFire source)) 4 seed contact :=
  (checked_trace (recorded (reached ann)) (fuel := 0) (by decide +kernel)).steps

theorem halt_of_ann (answer : o contact 12 9 = true) :
    ∃ z, Steps (RefStep o) 6 seed z ∧ Terminal (RefStep o) z := by
  let s := annAfter contact 12 9
  have fire : RefFire o contact (frameOf ann contact 12 9 .dupPos .dupNeg) s :=
    LampingReadingSpec.switch_at (ann_fire live) (by intro d bit; cases bit; exact answer)
  let last : Trace.Move := ⟨11,8,.lam,.app⟩
  let z := Trace.runScript s [last]
  have tail : Steps (RefStep o) 1 s z := Trace.script_reachable o s [last] (by decide +kernel)
  refine ⟨z,?_,ReferenceDriver.next_none.mp ?_⟩
  · cases tail with
    | cons edge stop => cases stop; exact ((reached o).snoc ⟨_,fire⟩).snoc edge
  · have empty : First.moves z.net = [] := by decide +kernel
    simp [ReferenceDriver.next,empty]

theorem adequate_requires_comm (adequate : ReferenceAdequate meaning o obs) : o contact 12 9 = false := by
  cases bit : o contact 12 9 with
  | false => rfl
  | true =>
    obtain ⟨_,path,halt⟩ := halt_of_ann bit
    obtain ⟨v,_,nf⟩ := adequate.sound closed path halt
    exact (no_nf v nf).elim

end EmptyDiagonal

theorem not_feasible : ¬ LampingReadingSpec.Feasible :=
  fun h => EmptyDiagonal.no_choice (h EmptyDiagonal.closed EmptyDiagonal.permitted_prefix EmptyDiagonal.live)

theorem no_respecting (o : Oracle) : ¬ LampingReadingSpec.Respects o :=
  fun h => EmptyDiagonal.no_choice ⟨_,h EmptyDiagonal.closed (EmptyDiagonal.reached o) EmptyDiagonal.live⟩

theorem no_reference (o : Oracle) (obs : ReferenceObservation) :
    ¬ LampingReadingSpec.ReferenceCorrect o obs := fun h => no_respecting o h.contacts

theorem no_meets {B : Implementation R M} {read : Observer R M} :
    ¬ LampingReadingSpec.Meets o B I read F obs := fun h => no_respecting o h.1

namespace ErasedArgument

/-- (λw.I) (D (λy. D y)). Delay the erasing beta until the inner contact. -/
def source : Term := .app (.lam idTerm) EmptyDiagonal.source
private abbrev seed := refInit allApp source
private def script : List Trace.Move :=
  [⟨6,5,.lam,.app⟩,⟨9,8,.lam,.dupNeg⟩,⟨14,7,.lam,.app⟩,⟨11,10,.lam,.app⟩]
def contact := Trace.runScript seed script

theorem closed : source.Closed :=
  ⟨by simp [idTerm,Term.Scoped],EmptyDiagonal.closed⟩

theorem normal_form : source.NormalFormOf idTerm := ⟨.step (.contract _ _) (.refl _),rfl⟩

theorem reached (o : Oracle) : Steps (RefStep o) 4 seed contact :=
  Trace.script_reachable o seed script (by decide +kernel)

theorem live : HistoryOracle.LiveFan contact 16 13 :=
  (First.mem_moves contact.net ⟨16,13,.dupPos,.dupNeg⟩).mp (by decide +kernel)

theorem no_choice : ¬ ∃ d, Allows source contact 16 13 d := by
  let key := (ProducerBindingTransport.key contact 16 13).get (by decide +kernel)
  let st := (LampingPrefixObservation.stage source contact.initialNet key []).get (by decide +kernel)
  have found : LampingPrefixObservation.stage source contact.initialNet key [] = some st := (Option.some_get _).symm
  have matrix : st.cells contact.initialNet key = EmptyDiagonal.empty := by
    funext i j; cases i <;> cases j <;> decide +kernel
  have seen : Observed source contact 16 13 EmptyDiagonal.empty :=
    initial_observation closed (key := key) (Option.some_get _).symm
      (by simp [LampingPrefixObservation.observe,found,matrix])
  exact LampingContactReadings.no_choice_iff.mpr (.inl ⟨false,_,[],seen,rfl,rfl⟩)

/-- The same forbidden site occurs on a native schedule that actually
    finishes with the source normal form. This is a whole-net halt. -/
theorem correct_continuation :
    ∃ s r, RefFire ann contact (frameOf ann contact 16 13 .dupPos .dupNeg) s ∧
      Steps (RefStep ann) 4 s r ∧ Terminal (RefStep ann) r ∧ ReadsRoot r.net idTerm := by
  let s := annAfter contact 16 13
  let r := (ReferenceDriver.finish? ann 4 s).get (by decide +kernel)
  have found : ReferenceDriver.finish? ann 4 s = some r := (Option.some_get _).symm
  obtain ⟨⟨n,_,pre⟩,halt⟩ := ReferenceDriver.sound found
  obtain ⟨fs,tr,rfl⟩ := pre.labels
  have hist := congrArg List.length (FixedReference.past_of_trace tr)
  have n : fs.length = 4 := by
    simp only [List.length_append,List.length_reverse] at hist
    have a : r.past.length = 9 := by decide +kernel
    have b : s.past.length = 5 := by decide +kernel
    omega
  exact ⟨s,r,ann_fire live,n ▸ tr.steps,halt,⟨8,by decide +kernel⟩⟩

end ErasedArgument

namespace MissingCrossing

/-- (I (I D)) D; the two identity applications disappear in the source. -/
def source : Term := .app (.app idTerm (.app idTerm dupTerm)) dupTerm
private abbrev seed := refInit allApp source
private def script : List Trace.Move :=
  [⟨3,2,.lam,.app⟩,⟨5,4,.lam,.app⟩,⟨6,1,.lam,.app⟩,⟨9,8,.lam,.dupNeg⟩,⟨12,7,.lam,.app⟩]
def contact := Trace.runScript seed script

theorem closed : source.Closed := by simp [source,idTerm,dupTerm,Term.Closed,Term.Scoped]

theorem no_nf (v : Term) : ¬ source.NormalFormOf v :=
  no_nf_of_omega (.step (.fn (.contract (.var 0) (.app idTerm dupTerm)))
    (.step (.fn (.contract (.var 0) dupTerm)) (.refl _))) v

theorem reached (o : Oracle) : Steps (RefStep o) 5 seed contact :=
  Trace.script_reachable o seed script (by decide +kernel)

theorem live : HistoryOracle.LiveFan contact 14 11 :=
  (First.mem_moves contact.net ⟨14,11,.dupPos,.dupNeg⟩).mp (by decide +kernel)

def pair := (ProducerBindingTransport.key contact 14 11).get (by decide +kernel)
theorem named : ProducerBindingTransport.key contact 14 11 = some pair := (Option.some_get _).symm

theorem both_allowed (d : Bool) : Allows source contact 14 11 d := by
  have pass : LampingReadingAudit.audit source contact.initialNet pair d 3 = true := by
    cases d <;> decide +kernel
  rintro xs ⟨other,key,rep⟩
  cases Option.some.inj (named.symm.trans key)
  exact LampingReadingAudit.audit_sound pass rep

def endpoint := (ReferenceDriver.finish? ann 7 seed).get (by decide +kernel)

theorem ann_suffix :
    ∃ s, PermittedFire source contact (frameOf ann contact 14 11 .dupPos .dupNeg) s ∧
      Steps (Unlabelled (PermittedFire source)) 1 s endpoint := by
  let s := annAfter contact 14 11
  let last : Trace.Move := ⟨13,10,.lam,.app⟩
  have tail := Trace.script_reachable ann s [last] (by decide +kernel)
  obtain ⟨fs,tr,size⟩ := tail.labels
  have one : fs.length = 1 := by simpa using size
  obtain ⟨f,rfl⟩ := List.length_eq_one_iff.mp one
  cases tr with
  | cons edge stop =>
    cases stop
    refine ⟨s,⟨⟨ann,ann_fire live⟩,fun d _ => both_allowed d⟩,.cons ⟨_,⟨⟨ann,edge⟩,?_⟩⟩ .nil⟩
    have hist := FixedReference.past_of_trace (Schedule.Trace.cons edge .nil)
    have head := congrArg (fun past => past.head?.map (fun frame => frame.action.pairing)) hist
    have silent : f.action.pairing = none := by simpa [s,last,Trace.runScript,Trace.Move.fire] using head.symm
    simp [silent]

theorem spurious_halt : Steps (Unlabelled (PermittedFire source)) 7 seed endpoint ∧
    NoActivePair nativeSignature endpoint.net ∧ ∀ v, ¬ source.NormalFormOf v := by
  have found : ReferenceDriver.finish? ann 7 seed = some endpoint := (Option.some_get _).symm
  obtain ⟨⟨_,_,path⟩,halt⟩ := ReferenceDriver.sound found
  exact ⟨(checked_trace (recorded path) (fuel := 3) (by decide +kernel)).steps,
    (ref_terminal_iff ann _).mp halt,no_nf⟩

/-- Only the selected bit is shared with the constant-ANN run. All other
    answers may differ. The last beta has no pairing decision. -/
theorem halt_of_ann (answer : o contact 14 11 = true) :
    Steps (RefStep o) 7 seed endpoint ∧ Terminal (RefStep o) endpoint := by
  let s := annAfter contact 14 11
  have fire : RefFire o contact (frameOf ann contact 14 11 .dupPos .dupNeg) s :=
    LampingReadingSpec.switch_at (ann_fire live) (by intro d bit; cases bit; exact answer)
  let last : Trace.Move := ⟨13,10,.lam,.app⟩
  have tail : Steps (RefStep o) 1 s endpoint :=
    Trace.script_reachable o s [last] (by decide +kernel)
  cases tail with
  | cons edge stop =>
    cases stop
    exact ⟨((reached o).snoc ⟨_,fire⟩).snoc edge,(ref_terminal_iff o _).mpr spurious_halt.2.1⟩

/-- Any solution of the original public reference obligations must choose
    COMM here, whatever its pairing semantics or terminal observer. -/
theorem adequate_requires_comm (adequate : ReferenceAdequate meaning o obs) :
    o contact 14 11 = false := by
  cases bit : o contact 14 11 with
  | false => rfl
  | true =>
    obtain ⟨pre,halt⟩ := halt_of_ann bit
    obtain ⟨v,_,nf⟩ := adequate.sound closed pre halt
    exact (no_nf v nf).elim

end MissingCrossing
end S8S10.PortOrigin.LampingReadingObstructions
