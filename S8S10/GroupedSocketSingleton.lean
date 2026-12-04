import S8S10.GroupedSocketDomain
import S8S10.BinaryCopyExamples

namespace S8S10.PortOrigin.GroupedSocketSingleton

open Source (Addr binderAt usesOf)
open Development (Mark Marked)
open GroupedLambdaSockets (Axis)
open FiniteSourceHistory (initial run)
open LambdaSocketRows (Row Answer)
open SocketRowHistory (At)
open BinaryCopyExamples (repKey repTickets openKey openTickets)

def liftAxis (a : Branches Mark) : Axis := ⟨[a.first],[a.second]⟩
def lift (k : LambdaSocketRows.Sockets) : GroupedLambdaSockets.Sockets := ⟨liftAxis k.positive,liftAxis k.negative⟩

def binaryTicket (t : Term) (ticket : Mark) := ∀ u ∈ ticket.copies, ∃ b l r, binderAt t u = some b ∧ usesOf t b = [l,r]
def binarySockets (t : Term) (k : LambdaSocketRows.Sockets) := ∀ i, binaryTicket t (k.positive.get i) ∧ binaryTicket t (k.negative.get i)

private theorem criterion (two : binaryTicket t ticket) : GroupedLambdaSockets.accepts t ticket m = LambdaSocketRows.accepts t ticket m := by
  unfold GroupedLambdaSockets.accepts LambdaSocketRows.accepts
  apply congrArg (fun b => (ticket.origin == m.origin) && b)
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have each (u) (mem : u ∈ ticket.copies) : GroupedLambdaSockets.fork t u m.copies = LambdaSocketRows.fork t u m.copies := by
    obtain ⟨b,l,r,at_,uses⟩ := two u mem
    exact GroupedLambdaSockets.binary (trail := m.copies) at_ uses
  exact ⟨fun h u mem => (each u mem) ▸ h u mem,fun h u mem => (each u mem).symm ▸ h u mem⟩
private theorem shell_eq (two : binaryTicket t ticket) :
    GroupedLambdaSockets.shells t s ticket region = LambdaSocketRows.shells s t ticket region := by
  unfold GroupedLambdaSockets.shells LambdaSocketRows.shells
  apply congrArg (fun f => (FiniteSourceHistory.addresses s).filterMap f)
  funext a
  cases h : RepeatedLocalHistory.subtree s a with
  | none => rfl
  | some z => cases z <;> simp [criterion two]

private theorem col_eq (two : binaryTicket t n) :
    GroupedLambdaSockets.columns t s p a [n] = LambdaSocketRows.column t s p n a := by
  unfold GroupedLambdaSockets.columns GroupedLambdaSockets.unique LambdaSocketRows.column
  simp only [List.mapM_cons,List.mapM_nil,shell_eq two]
  cases ws : LambdaSocketRows.shells s t n (LambdaSocketRows.scope p n a) with
  | nil => rfl
  | cons z zs => cases zs <;> simp

theorem locate_eq (cert : binarySockets t k) :
    GroupedLambdaSockets.locate t s (lift k) i = (LambdaSocketRows.locate t s k i).map (fun row => [row]) := by
  have single (j : Bool) : GroupedLambdaSockets.piece t s (liftAxis k.negative) (k.positive.get j) = LambdaSocketRows.locate t s k j := by
    unfold GroupedLambdaSockets.piece GroupedLambdaSockets.unique LambdaSocketRows.locate
    dsimp only
    rw [shell_eq (cert j).1]
    cases ws : LambdaSocketRows.shells s t (k.positive.get j) [] with
    | nil => rfl
    | cons root tail => cases tail with
      | cons => rfl
      | nil =>
        obtain ⟨addr,m,b⟩ := root
        change (do return Row.mk m ⟨← GroupedLambdaSockets.columns t s (k.positive.get j) addr [k.negative.first],
          ← GroupedLambdaSockets.columns t s (k.positive.get j) addr [k.negative.second]⟩) = _
        have l := col_eq (s := s) (p := k.positive.get j) (a := addr) (cert false).2
        have r := col_eq (s := s) (p := k.positive.get j) (a := addr) (cert true).2
        change GroupedLambdaSockets.columns _ _ _ _ [k.negative.first] = _ at l
        change GroupedLambdaSockets.columns _ _ _ _ [k.negative.second] = _ at r
        rw [l,r]; rfl
  have atArm : GroupedLambdaSockets.locate t s (lift k) i = [k.positive.get i].mapM (GroupedLambdaSockets.piece t s (liftAxis k.negative)) := by cases i <;> rfl
  rw [atArm,List.mapM_cons,single]
  cases LambdaSocketRows.locate t s k i <;> rfl

theorem at_iff (cert : binarySockets t k) :
    GroupedLambdaSockets.At t (lift k) xs i as_ ↔ ∃ a, as_ = [a] ∧ At t k xs i a := by
  constructor
  · rintro ⟨pre,rest,s,_,split_,go,loc,hit⟩
    rw [locate_eq cert] at loc
    obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp loc
    cases one : LambdaSocketRows.now r s <;> simp [GroupedLambdaSockets.read,one] at hit
    exact ⟨_,hit.symm,_,_,_,_,split_,go,found,one⟩
  · rintro ⟨a,rfl,pre,rest,s,r,split_,go,found,one⟩
    exact ⟨pre,rest,s,[r],split_,go,by simp [locate_eq cert,found],by simp [GroupedLambdaSockets.read,one]⟩

theorem reports_iff (two : binarySockets t sockets)
    (old : SocketRowHistory.fromKey g k = some sockets)
    (group : GroupedLambdaSockets.fromKey g k = some (lift sockets)) :
    GroupedLambdaSockets.reports GroupedLambdaSockets.At t g k xs w ↔ SocketRowHistory.reports At t g k xs w := by
  constructor
  · rintro ⟨q,as_,u,atK,go,seen,rfl⟩
    cases Option.some.inj (atK.symm.trans group)
    have each (i : Bool) := (at_iff two).mp (seen i)
    let a := fun i => (each i).choose
    exact ⟨_,a,u,old,go,fun i => (each i).choose_spec.2,by
      funext i j; change some ((as_ i).flatMap _) = some (LambdaSocketRows.marks (a i) j)
      rw [show as_ i = [a i] from (each i).choose_spec.1]; simp⟩
  · rintro ⟨q,a,u,atK,go,seen,rfl⟩
    cases Option.some.inj (atK.symm.trans old)
    exact ⟨_,(fun i => [a i]),u,group,go,fun i => (at_iff two).mpr ⟨a i,rfl,seen i⟩,by
      funext i j; simp [GroupedLambdaSockets.cells,LambdaSocketRows.cells]⟩

private def binary? (t : Term) (ticket : Mark) := ticket.copies.all fun u => (binderAt t u).any fun b => (usesOf t b).length == 2

private theorem certified (h : binary? t ticket = true) : binaryTicket t ticket := by
  intro u mem
  have ok := List.all_eq_true.mp h u mem
  cases found : binderAt t u with
  | none => simp [found] at ok
  | some b =>
    have len : (usesOf t b).length = 2 := by simpa [found] using ok
    cases us : usesOf t b with
    | nil => simp [us] at len
    | cons l tail => cases tail with
      | nil => simp [us] at len
      | cons r rest => cases rest <;> simp_all

theorem open_reports :
    GroupedLambdaSockets.reports GroupedLambdaSockets.At Source.openSource Trace.openStart.net openKey xs w ↔
    SocketRowHistory.reports At Source.openSource Trace.openStart.net openKey xs w := by
  apply reports_iff (sockets := openTickets) _ BinaryCopyExamples.open_native (by decide +kernel)
  intro i; constructor <;> apply certified <;> cases i <;> decide +kernel

theorem repeated_reports (c : Bool) :
    GroupedLambdaSockets.reports GroupedLambdaSockets.At RepeatedSource.source RepeatedTrace.initial.net (repKey c) xs w ↔
    SocketRowHistory.reports At RepeatedSource.source RepeatedTrace.initial.net (repKey c) xs w := by
  apply reports_iff (sockets := repTickets c) _ (BinaryCopyExamples.repeated_native c) (by cases c <;> decide +kernel)
  intro i; constructor <;> apply certified <;> cases c <;> cases i <;> decide +kernel

end S8S10.PortOrigin.GroupedSocketSingleton
