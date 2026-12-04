import S8S10.ReportBookkeepingProblem
import S8S10.GroupedOmegaHistories

namespace S8S10.PortOrigin.ReachableReportExamples

open GroupedSocketOmega (source place start meet_ closed pre a)
open GroupedLambdaSockets (At cells)
open FanJointWitness (Cells)
open ProducerBindingTransport (Key)
open SocketCausality (Tree atNode feasible)
open SourceReportSchedules (Reports reader Selects Consistent)
open SourceDecisionView (Site Covered)
open ReachableSourceReference (closedInputs)
open ReachableReportAgreement (UniqueAt)
open SourceTableSemantics (Justifies Fires)

abbrev actual := GroupedSocketOmega.key
abbrev g := GroupedSocketOmega.start.net
abbrev rows := cells a

/-- Negative control: dropping the two off-diagonal cells of a real
    source table turns its evidenced crossing into a false diagonal. -/
def diagonal (w : Cells) : Cells := fun i j => if i = j then w i j else some []

private theorem wrong : BindingChoice.select (diagonal rows) = some true := by decide +kernel

def observed : Reports := fun t net key xs w =>
  t = source ∧ net = g ∧ key = actual ∧ GroupedLambdaSockets.reports At source g actual xs w

def altered (destination : Key) : Reports := fun t net key xs w =>
  t = source ∧ net = g ∧ key = destination ∧ ∃ table,
    GroupedLambdaSockets.reports At source g actual xs table ∧ (w = table ∨ w = diagonal table)

private theorem both (d : Bool) : Selects (altered k) source g k d := by
  cases d with
  | false => exact ⟨pre,rows,⟨rfl,rfl,rfl,rows,GroupedSocketOmega.saved,.inl rfl⟩,GroupedSocketOmega.selects⟩
  | true => exact ⟨pre,diagonal rows,⟨rfl,rfl,rfl,rows,GroupedSocketOmega.saved,.inr rfl⟩,wrong⟩

private theorem only (why : Justifies (reader observed) t r p n d) : d = false := by
  obtain ⟨_,_,⟨_,_,_,_,_,real⟩,pick⟩ := why
  exact Option.some.inj (pick.symm.trans (GroupedOmegaHistories.selects real))

/-- Native beta has no newborn slots. Such a producer cannot name the
    positive principal in any physical state, on any closed input. -/
def impossible : Key := (.output (actionOf .lam .app false) 0 actual.1 actual.2,actual.2)

private theorem not_named : ProducerBindingTransport.key r p n ≠ some impossible := by
  intro named
  have pos := (ProducerBindingTransport.key_iff.mp named).1
  have ok := SocketCausality.feasible_of_extract pos
  change false = true at ok
  contradiction

def off := DescendantWindowSpec.add observed (altered impossible)

theorem off_read : reader off t r p n xs w ↔ reader observed t r p n xs w := by
  constructor
  · rintro ⟨k,found,yes | ⟨_,_,eq,_⟩⟩
    · exact ⟨k,found,yes⟩
    · exact (not_named (eq ▸ found)).elim
  · rintro ⟨k,found,h⟩; exact ⟨k,found,Or.inl h⟩

theorem off_domain : ¬ Consistent off ∧ UniqueAt off closedInputs ∧ NamedFanAgreement.Reconciles off closedInputs := by
  have ok : UniqueAt off closedInputs := by
    intro s d b hd hb
    have same {bit} (h : s.allows bit) : bit = false := by
      obtain ⟨xs,w,report,pick⟩ := h
      exact only ⟨xs,w,off_read.mp report,pick⟩
    exact (same hd).trans (same hb).symm
  refine ⟨?_,ok,NamedFanAgreement.of_unique ok (fun ct => ct)⟩
  intro all_
  have sel (b) : Selects off source g impossible b := by
    obtain ⟨xs,w,h,bit⟩ := both (k := impossible) b
    exact ⟨xs,w,Or.inr h,bit⟩
  exact Bool.noConfusion (all_ (sel false) (sel true))

private theorem before (D : Reports) :
    Schedule.Trace (Fires (reader D) source) meet_.past.reverse GroupedSocketOmega.start meet_ := by
  obtain ⟨fs,path,_⟩ := (GroupedSocketOmega.reached (fun _ _ _ => false)).labels
  have eq : meet_.past.reverse = fs := by
    simp only [FixedReference.past_of_trace path,GroupedSocketOmega.start,refInit,List.append_nil,List.reverse_reverse]
  apply SourceTableSemantics.realize (o := fun _ _ _ => false) (fs := meet_.past.reverse)
  · exact eq.symm ▸ path
  · have no : TraceSourceJoin.contacts [] meet_.past.reverse = [] := rfl
    intro c h
    rw [show GroupedSocketOmega.start.past = [] from rfl,no] at h
    cases h

private def waiting (D : Reports) : Site (reader D) closedInputs :=
  ⟨place,source,closed,_,meet_,28,33,before D,GroupedSocketOmega.active⟩

theorem live_conflict : ¬ UniqueAt (altered actual) closedInputs ∧
    ¬ NamedFanAgreement.Reconciles (altered actual) closedInputs ∧ ∀ v, ¬ source.NormalFormOf v := by
  have named : ProducerBindingTransport.key meet_ 28 33 = some actual := (Option.some_get _).symm
  have base : meet_.initialNet = g := by decide +kernel
  let s := waiting (altered actual)
  have allows (b) : s.allows b := by
    obtain ⟨xs,w,cand,pick⟩ := both (k := actual) b
    exact ⟨xs,w,⟨actual,named,base.symm ▸ cand⟩,pick⟩
  have no : ¬ UniqueAt (altered actual) closedInputs := fun unique => Bool.noConfusion (unique s (allows false) (allows true))
  exact ⟨no,fun join => no (NamedFanAgreement.necessary join),GroupedSocketOmega.no_nf⟩

/-- Removing every report satisfies the exchange test but blocks this
    same live pair. The four ordinary prefix steps still run. -/
theorem missing : let empty : Reports := fun _ _ _ _ _ => False
    NamedFanAgreement.Reconciles empty closedInputs ∧ ¬ Covered (reader empty) closedInputs := by
  let empty : Reports := fun _ _ _ _ _ => False
  have absent {s : Site (reader empty) closedInputs} {b} : ¬ s.allows b := by
    rintro ⟨_,_,⟨_,_,bad⟩,_⟩; exact bad
  exact ⟨NamedFanAgreement.of_unique (fun _ _ _ h _ => (absent h).elim) (fun ct => ct),
    fun cov => (cov (waiting empty)).elim (fun _ h => absent h)⟩

end S8S10.PortOrigin.ReachableReportExamples
