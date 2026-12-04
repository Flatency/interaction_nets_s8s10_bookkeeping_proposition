import S8S10.GroupedSocketOmega
import S8S10.GroupedShellAgreement

namespace S8S10.PortOrigin.GroupedOmegaHistories

open GroupedSocketOmega (source left right omegaCall loop tickets key)
open Development (Mark Marked)
open FiniteSourceHistory (initial run Reach check step)
open OmegaDynamicSource (Call Lambda)
open GroupedLambdaSockets (At locate reports cells)
open Source (Addr)
def place (l : Marked) (c : Call) : Marked :=
  .lam ⟨[],[]⟩ (SourceHistoryContext.wrap ⟨[.body],[]⟩ ⟨[.body,.fn],[]⟩ ⟨[.body,.fn,.fn],[]⟩ 0 l c.term)
def orig := CompiledForkBeta.stamp left GroupedSocketExamples.rectangle
def normal (w : List (Mark × Mark)) := w.map fun (x,b) => (SocketRowBindings.name x,SocketRowBindings.name b)
def reference (i j : Bool) := normal ((GroupedSocketOmega.a i).flatMap (fun ans => LambdaSocketRows.marks ans j))
def valid (l : Marked) := [false,true].all fun i =>
  let s := place l omegaCall
  (locate source s tickets i).all fun rs => GroupedWindowRetention.localRows l rs &&
    (GroupedLambdaSockets.read rs s).any fun as_ => [false,true].all fun j =>
      normal (as_.flatMap (fun a => LambdaSocketRows.marks a j)) == reference i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exhaustive : check valid 10 orig = true := by decide +kernel

private theorem right_run (h : Reach (loop k).term v) : ∃ n, v = (loop n).term := by
  obtain ⟨qs,go⟩ := h.exists_run
  clear h
  induction qs generalizing k with
  | nil => exact ⟨k,(Option.some.inj go).symm⟩
  | cons q qs ih =>
    obtain ⟨u,fire,rest⟩ := Option.bind_eq_some_iff.mp go
    obtain ⟨_,rfl⟩ := OmegaDynamicSource.only_beta _ fire
    exact ih (k := k+1) rest

private theorem project (go : run (initial source) ps = some s) :
    ∃ l n, s = place l (loop n) ∧ Reach orig l := by
  have path := FiniteSourceHistory.reach_of_run go
  change Reach (place orig omegaCall) s at path
  obtain ⟨l,r,eq,moves,more⟩ := SourceHistoryContext.project_under_binder path
  obtain ⟨n,rfl⟩ := right_run (k := 0) more
  exact ⟨l,n,eq,moves⟩

private theorem still (reach : Reach orig l) : ∃ xs, run (initial source) xs = some (place l omegaCall) := by
  have lift_ {a b : Marked} (at_ : Reach a b) : Reach (place a omegaCall) (place b omegaCall) := by
    induction at_ with
    | refl => exact .refl _
    | @cons a u b p fire _ ih =>
      apply Reach.cons (p := left ++ p) (u := place u omegaCall) _ ih
      simp [place,left,SourceHistoryContext.wrap,FiniteSourceHistory.step_body,FiniteSourceHistory.step_fn,
        FiniteSourceHistory.step_arg,fire]
  exact (lift_ reach).exists_run

private theorem origin_arg (n : Nat) : (loop n).arg.ports.owner.origin = right ++ [.arg] := by
  induction n with | zero => rfl | succ n ih => exact ih
private theorem origin_fn (n : Nat) : (loop n).fn.ports.owner.origin = right ++ [.fn] ∨
    (loop n).fn.ports.owner.origin = right ++ [.arg] := by
  cases n with | zero => exact Or.inl rfl | succ n => exact Or.inr (origin_arg n)

private theorem fixed (l : Marked) (n : Nat) :
    locate source (place l (loop n)) tickets i = locate source (place l omegaCall) tickets i := by
  apply GroupedShellAgreement.locate_eq
  intro w mem
  have certified : (GroupedShellAgreement.allTickets tickets).all (fun w => w.origin != [] &&
      w.origin != (right ++ [.fn]) && w.origin != (right ++ [.arg])) = true := by decide +kernel
  have ⟨⟨root,fn_⟩,arg_⟩ : (w.origin ≠ [] ∧ w.origin ≠ right ++ [.fn]) ∧ w.origin ≠ right ++ [.arg] := by
    simpa using List.all_eq_true.mp certified w mem
  have skip {m : Mark} (no : w.origin ≠ m.origin) : GroupedLambdaSockets.accepts source w m = false := by
    simp [GroupedLambdaSockets.accepts,no]
  have skipFn : w.origin ≠ (loop n).fn.ports.owner.origin := by
    rcases origin_fn n with eq | eq <;> simpa only [eq] using (by first | exact fn_ | exact arg_ : w.origin ≠ _)
  have two {u v : OmegaDynamicSource.Lambda} (before : w.origin ≠ u.ports.owner.origin) (after_ : w.origin ≠ v.ports.owner.origin) :
      GroupedShellAgreement.Same source w u.term v.term :=
    .lam (.app .var .var) (skip before) (skip after_)
  exact .lam (.app (.app (.refl _) (.refl _)) (.app (two skipFn fn_) (two (by rw [origin_arg]; exact arg_) arg_)))
    (skip root) (skip root)

/-- All legal source scripts of the non-normalizing input are included.
    The finite check concerns only the left operand; the right operand
    can reduce before, between or after any of those left steps. -/
theorem every_row (hit : At source tickets xs i ans) (j : Bool) :
    normal (ans.flatMap (fun a => LambdaSocketRows.marks a j)) = reference i j := by
  obtain ⟨pre,_,s,rs,_,go,found,seen⟩ := hit
  obtain ⟨l,n,rfl,reach⟩ := project go
  rw [fixed] at found
  have h := List.all_eq_true.mp (FiniteSourceHistory.check_sound exhaustive reach) i (by cases i <;> simp)
  simp only [found,Option.all_some,Bool.and_eq_true] at h
  obtain ⟨ps,base⟩ := still reach
  have eq := GroupedWindowRetention.keep (rs := rs) base go
    (show RepeatedLocalHistory.subtree (place l omegaCall) left = some l by cases l <;> rfl)
    (show RepeatedLocalHistory.subtree (place l (loop n)) left = some l by cases l <;> rfl) h.1
  rw [eq,seen] at h
  exact beq_iff_eq.mp (List.all_eq_true.mp h.2 j (by cases j <;> simp))

theorem exact (report : reports At source GroupedSocketOmega.start.net key xs out) (i j : Bool) :
    (out i j).map normal = some (reference i j) := by
  obtain ⟨q,as_,_,decode,_,each,rfl⟩ := report
  have at_ : GroupedLambdaSockets.fromKey GroupedSocketOmega.start.net key = some tickets := (Option.some_get _).symm
  have e : q = tickets := Option.some.inj (decode.symm.trans at_)
  subst q
  exact congrArg some (every_row (each i) j)

theorem selects (report : reports At source GroupedSocketOmega.start.net key xs out) :
    BindingChoice.select out = some false := by
  have data_ (i j : Bool) : ∃ es, out i j = some es ∧ es ≠ [] := by
    obtain ⟨es,ok,eq⟩ := Option.map_eq_some_iff.mp (exact report i j)
    have have_ : reference i j ≠ [] := by cases i <;> cases j <;> decide +kernel
    exact ⟨es,ok,fun empty => have_ (eq.symm.trans (by simp [normal,empty]))⟩
  apply BindingChoice.select_by_occupancy
  · intro i j; obtain ⟨_,ok,_⟩ := data_ i j; simp [ok]
  · intro i j; obtain ⟨_,ok,nonempty⟩ := data_ i j
    simp [BindingChoice.binding,ok,Patch.supports_comm,nonempty]

theorem justified : SourceTableSemantics.Justifies (SourceReportSchedules.reader (reports At))
    source GroupedSocketOmega.meet_ 28 33 bit ↔ bit = false := by
  have named : ProducerBindingTransport.key GroupedSocketOmega.meet_ 28 33 = some key := (Option.some_get _).symm
  have base : GroupedSocketOmega.meet_.initialNet = GroupedSocketOmega.start.net := by decide +kernel
  constructor
  · rintro ⟨_,_,⟨k,at_,report⟩,sel⟩
    have e : k = key := Option.some.inj (at_.symm.trans named)
    subst k
    rw [base] at report
    exact Option.some.inj (sel.symm.trans (selects report))
  · rintro rfl
    exact ⟨_,_,⟨_,named,base.symm ▸ GroupedSocketOmega.saved⟩,GroupedSocketOmega.selects⟩

/-- If all the right-side steps occur *before* any selected lambda is
    available, the grouped reader can still locate every socket afresh. -/
theorem late_exposure (n : Nat) :
    run (initial source) (List.replicate n right ++ GroupedSocketOmega.pre) = some (place GroupedSocketOmega.part (loop n)) ∧
    ∀ i, let s := place GroupedSocketOmega.part (loop n)
         (locate source s tickets i).bind (GroupedLambdaSockets.read · s) = some (GroupedSocketOmega.a i) := by
  have delay : run (initial source) (List.replicate n right) = some (place orig (loop n)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have one : step (place orig (loop n)) right = some (place orig (loop (n+1))) := by
        simp only [right,place,SourceHistoryContext.wrap,FiniteSourceHistory.step_body,FiniteSourceHistory.step_arg,
          OmegaDynamicSource.beta]; rfl
      rw [List.replicate_succ',CompiledIdentityBinding.after_script ih,one]
  have legal : run (initial source) (List.replicate n right ++ GroupedSocketOmega.pre) =
      some (place GroupedSocketOmega.part (loop n)) := by
    rw [FiniteSourceHistory.run_append,delay]; rfl
  refine ⟨legal,fun i => ?_⟩
  have start_ : locate source (place GroupedSocketOmega.part omegaCall) tickets i = some (GroupedSocketOmega.rows i) :=
    (Option.some_get _).symm
  change (locate source (place GroupedSocketOmega.part (loop n)) tickets i).bind _ = _
  rw [fixed,start_]; simp only [Option.bind_some]
  have base := GroupedSocketOmega.ran
  have local_ : GroupedWindowRetention.localRows GroupedSocketOmega.part (GroupedSocketOmega.rows i) = true := by cases i <;> decide +kernel
  have same := GroupedWindowRetention.keep base legal
    (show RepeatedLocalHistory.subtree GroupedSocketOmega.before_ left = some GroupedSocketOmega.part from (Option.some_get _).symm)
    (show RepeatedLocalHistory.subtree (place GroupedSocketOmega.part (loop n)) left = some GroupedSocketOmega.part from rfl) local_
  exact same.symm.trans (Option.some_get _).symm

end S8S10.PortOrigin.GroupedOmegaHistories
