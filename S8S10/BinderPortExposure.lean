import S8S10.BinderSocketSeparation
import S8S10.TerminalReportTables

namespace S8S10.PortOrigin.BinderPortExposure

open Development (Mark Marked)
open Source (Addr)
open FiniteSourceHistory (run initial)
open FanJointWitness (Cells)
open NativeBinderSocketRead (Arms)
open BinderSocketSeparation (reports useBirth)
open VariablePortReference (owner)
open SourceMarkWords (code address?)
open ProducerBindingTransport (Key)
open TerminalReportTables (Certificate)
open BindingChoice (select)

/-- At a single snapshot it suffices to find the lambda nodes and the
    variables. No variable-to-binder matching is used in the exposure test. -/
def Present (a : Arms) (s : Marked) : Prop :=
  (∀ b ∈ a.binders.first ++ a.binders.second, ∃ q body, address? s (code b) = some q ∧ Source.subtermAt s.erase q = some (.lam body)) ∧
  ∀ x ∈ a.variables.first ++ a.variables.second, VariableCopyBirth.Var s x

theorem present_iff (ct : t.Closed) (start : run (initial t) ps = some s) :
    Present a s ↔ NativeBinderSocketRead.available a s (owner s) = true := by
  change _ ↔ ((a.binders.first ++ a.binders.second).all (fun b => ((address? s (code b)).bind (Source.subtermAt s.erase)).any
    (fun | .lam _ => true | _ => false)) && (a.variables.first ++ a.variables.second).all (fun x => (owner s x).isSome)) = true
  simp only [Present,Bool.and_eq_true,List.all_eq_true]
  apply and_congr
  · apply forall_congr'; intro b
    apply forall_congr'; intro _
    cases pos : address? s (code b) with
    | none => simp
    | some q => cases st : Source.subtermAt s.erase q with
      | none => simp [st]
      | some v => cases v <;> simp [st]
  · apply forall_congr'; intro x
    apply forall_congr'; intro _
    constructor
    · intro var_
      obtain ⟨h,real,rfl⟩ := SourceVariableHistory.complete start var_
      obtain ⟨b,_,edge⟩ := real.sound ct
      exact Option.isSome_iff_exists.mpr ⟨b,edge⟩
    · intro has
      obtain ⟨b,edge⟩ := Option.isSome_iff_exists.mp has
      exact BinderBirthRectangle.live_of_owner start edge

/-- Partial table from the decoded native producers and original syntax.
    It can return a value even if no source prefix can expose these arms. -/
def predict (t : Term) (g : Net Tag) (k : Key) : Option Cells :=
  if useBirth t g k then do
    let p ← BinderSocketBirth.decode t g k
    guard (BinderBirthRectangle.aligned p t)
    return BinderBirthRectangle.table p (BinderBirthRectangle.lexical p t)
  else do
    let a ← NativeBinderSocketRead.decode t g k
    guard (DirectSocketScope.aligned t a)
    return DirectSocketScope.table a (DirectSocketScope.possible t)

/-- No NF, choice of patch, or expected binding occurs in either alternative. -/
def Exposed (t : Term) (g : Net Tag) (k : Key) (xs : List Addr) : Prop :=
  if useBirth t g k then ∃ p pre cut s, BinderSocketBirth.decode t g k = some p ∧ xs = pre ++ [cut] ∧
    run (initial t) pre = some s ∧ Nonempty (BinderBirthLamping.Geometry p s cut)
  else ∃ a s, NativeBinderSocketRead.decode t g k = some a ∧ run (initial t) xs = some s ∧ Present a s

private theorem at_birth (ct : t.Closed) (dec : BinderSocketBirth.decode t g k = some p)
    (ok : BinderBirthRectangle.aligned p t = true) :
    BinderBirthLamping.reports t g k xs w ↔
      (∃ pre cut s, xs = pre ++ [cut] ∧ run (initial t) pre = some s ∧ Nonempty (BinderBirthLamping.Geometry p s cut)) ∧
        w = BinderBirthRectangle.table p (BinderBirthRectangle.lexical p t) := by
  constructor
  · intro rd
    have eq := BinderBirthRectangle.exact ct dec ok ((BinderBirthLamping.reports_iff ct).mp rd)
    obtain ⟨_,pre,cut,s,found,rest,start,geom,_⟩ := rd
    cases Option.some.inj (found.symm.trans dec)
    exact ⟨⟨pre,cut,s,rest,start,geom⟩,eq⟩
  · rintro ⟨⟨pre,cut,s,rfl,start,geom⟩,rfl⟩
    have rd : BinderBirthLamping.reports t g k (pre ++ [cut]) _ := ⟨p,pre,cut,s,dec,rfl,start,geom,rfl⟩
    exact BinderBirthRectangle.exact ct dec ok ((BinderBirthLamping.reports_iff ct).mp rd) ▸ rd

private theorem together (ct : t.Closed) (dec : NativeBinderSocketRead.decode t g k = some a)
    (ok : DirectSocketScope.aligned t a = true) :
    NativeBinderSocketRead.computed t g k xs w ↔
      (∃ s, run (initial t) xs = some s ∧ Present a s) ∧ w = DirectSocketScope.table a (DirectSocketScope.possible t) := by
  constructor
  · intro rd
    have eq := DirectSocketScope.report ct dec ok rd
    obtain ⟨_,s,found,start,obs⟩ := (NativeBinderSocketRead.reports_iff ct).mp rd
    cases Option.some.inj (found.symm.trans dec)
    unfold NativeBinderSocketRead.observe at obs
    split at obs
    next ready => exact ⟨⟨s,start,(present_iff ct start).mpr ready⟩,eq⟩
    next => contradiction
  · rintro ⟨⟨s,start,present⟩,rfl⟩
    have ready := (present_iff ct start).mp present
    exact (NativeBinderSocketRead.reports_iff ct).mpr ⟨a,s,dec,start,by
      simp [NativeBinderSocketRead.observe,ready,DirectSocketScope.exact ct start ok ready]⟩

theorem exact (ct : t.Closed) (hit : predict t g k = some rows) :
    reports t g k xs w ↔ Exposed t g k xs ∧ w = rows := by
  cases yes : useBirth t g k
  · obtain ⟨a,dec,rest⟩ := Option.bind_eq_some_iff.mp (by simpa only [predict,yes,Bool.false_eq_true,if_false] using hit)
    by_cases ok : DirectSocketScope.aligned t a = true
    · cases Option.some.inj (by simpa [ok,guard] using rest)
      simpa [reports,Exposed,yes,dec] using (together (xs := xs) (w := w) ct dec ok)
    · simp [ok,guard,failure,Option.bind] at rest
  · obtain ⟨p,dec,rest⟩ := Option.bind_eq_some_iff.mp (by simpa only [predict,yes,if_true] using hit)
    by_cases ok : BinderBirthRectangle.aligned p t = true
    · cases Option.some.inj (by simpa [ok,guard] using rest)
      simpa [reports,Exposed,yes,dec] using (at_birth (xs := xs) (w := w) ct dec ok)
    · simp [ok,guard,failure,Option.bind] at rest

theorem selects_iff (ct : t.Closed) (hit : predict t g k = some rows) :
    SourceReportSchedules.Selects reports t g k d ↔ (∃ xs, Exposed t g k xs) ∧ select rows = some d := by
  constructor
  · rintro ⟨xs,w,rd,bit⟩
    obtain ⟨geo,rfl⟩ := (exact ct hit).mp rd
    exact ⟨⟨xs,geo⟩,bit⟩
  · rintro ⟨⟨xs,geo⟩,bit⟩
    exact ⟨xs,rows,(exact ct hit).mpr ⟨geo,rfl⟩,bit⟩

/-- Reuse the scheduling theorem once the table, genuine source exposure
    and induced choice have been verified at each contact on one halt. -/
theorem certificate (ct : t.Closed) (path : ∃ o, Schedule.Trace (RefFire o) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net)
    (check : ∀ c ∈ TraceSourceJoin.contacts [] fs, ∃ k rows xs,
      ProducerBindingTransport.key c.state c.positive c.negative = some k ∧ predict t (compileRoot A t) k = some rows ∧
      Exposed t (compileRoot A t) k xs ∧ select rows = some c.answer) :
    Certificate reports A t fs z := by
  refine ⟨path,halt,?_⟩
  intro c mem
  obtain ⟨k,rows,xs,dec,pred,exp,bit⟩ := check c mem
  exact ⟨⟨k,dec,rows,⟨xs,(exact ct pred).mpr ⟨exp,rfl⟩⟩,fun _ _ rd => ((exact ct pred).mp rd).2,bit⟩⟩

end S8S10.PortOrigin.BinderPortExposure
