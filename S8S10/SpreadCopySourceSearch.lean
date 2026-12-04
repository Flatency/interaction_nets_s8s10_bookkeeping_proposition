import S8S10.SpreadCopyDevelopment

namespace S8S10.PortOrigin.SpreadCopyDevelopment

open Source (Addr binderAt)
open Development (Marked)
open FiniteSourceHistory (initial run step addresses)
open RepeatedLocalHistory (subtree)
open SpreadCopyMeeting (Site locate)

theorem expose_window (w : Window m t moves event owner inside) : expose m t moves event owner inside = some w := by
  obtain ⟨before,b,a,am,f,vm,bm,legal,redex,cut,fn,bind,var,bOrig,vOrig,obj⟩ := w
  obtain ⟨term,lam,leaf⟩ := obj
  unfold expose
  repeat' split <;> grind

structure Contact (m : Site) (t : Term) (moves : List Addr) (event : Addr) where
  owner : Addr
  inside : Addr
  window : Window m t moves event owner inside

private def residual (m : Site) (t : Term) (moves : List Addr) (event : Addr) (arg : Marked) (p : Addr) :
    Option (Contact m t moves event) := do
  let owner ← binderAt arg.erase p
  let inside := p.drop (owner.length+1)
  let w ← expose m t moves event owner inside
  return ⟨owner,inside,w⟩

/-- Search the selected redex's current argument for occurrences, then use
    de Bruijn binding to recover the owner, including in a copied redex. -/
def contacts (m : Site) (t : Term) (moves : List Addr) (event : Addr) : List (Contact m t moves event) := Id.run do
  let some before := run (initial t) moves | return []
  let some (.app _ (.lam _ _) arg) := subtree before event | return []
  return (addresses arg).filterMap (residual m t moves event arg)

theorem mem_contacts (c : Contact m t moves event) : c ∈ contacts m t moves event := by
  obtain ⟨owner,inside,w⟩ := c
  have p := SourceMarkWords.address_mem w.occurrence
  obtain ⟨b,lam,var⟩ := w.owns
  have actual := Source.binderAt_of_body_index lam var
  simp only [contacts,w.legal,w.redex,Id.run,pure]
  apply List.mem_filterMap.mpr
  refine ⟨_,p,?_⟩
  have drop : (owner ++ .body :: inside).drop (owner.length+1) = inside := by
    rw [List.drop_append]; simp
  simp only [residual,actual]
  dsimp only [Bind.bind,Option.bind]
  rw [drop,expose_window w]
  rfl

def Contact.answer (c : Contact m t moves event) : Option Bool := do
  let u ← step c.window.before event
  BindingChoice.select (sourceTable c.window u)

def Contact.Full (c : Contact m t moves event) : Prop := ∀ i, groups c.window i ≠ []

theorem answer_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (c : Contact m t moves event) :
    c.answer = some d ↔ d = true ∧ c.Full := by
  obtain ⟨u,fire,_,_,bits⟩ := observed ct pre hit c.window
  rw [physical_source ct pre hit] at bits
  simp only [Contact.answer,fire]
  change BindingChoice.select (sourceTable c.window u) = some d ↔ _
  rw [bits]
  unfold Contact.Full
  cases l : groups c.window false <;> cases h : groups c.window true <;> cases d <;> simp [l,h,Bool.forall_bool]

def answerAt (m : Site) (t : Term) (moves : List Addr) (event : Addr) :=
  (contacts m t moves event).findSome? Contact.answer

private theorem find_answer {xs : List α} {f : α → Option Bool} {P : α → Prop}
    (spec : ∀ x d, f x = some d ↔ d = true ∧ P x) :
    xs.findSome? f = some d ↔ d = true ∧ ∃ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x with
    | none =>
      have absent : ¬ P x := fun ok => by have := (spec x true).mpr ⟨rfl,ok⟩; simp [h] at this
      simp [List.findSome?,h,ih,absent]
    | some v =>
      obtain ⟨rfl,ok⟩ := (spec x v).mp h
      have yes : ∃ z ∈ x :: xs, P z := ⟨x,.head _,ok⟩
      simp only [List.findSome?,h,yes,and_true,Option.some.injEq]
      exact eq_comm

/-- A partial source answer exists precisely when a surviving lexical
    wire has a witness in each arm. Neither addresses nor a pairing bit
    have to be supplied for the two auxiliary source groups. -/
theorem at_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) :
    answerAt m t moves event = some d ↔ d = true ∧ ∃ c : Contact m t moves event, c.Full := by
  rw [answerAt,find_answer (fun c _ => answer_iff ct pre hit c)]
  exact and_congr_right fun _ => ⟨fun ⟨c,_,h⟩ => ⟨c,h⟩,fun ⟨c,h⟩ => ⟨c,mem_contacts c,h⟩⟩

private theorem append_run (pre : run a xs = some b) : run a (xs ++ ys) = run b ys := by
  induction xs generalizing a with
  | nil => cases pre; rfl
  | cons p xs ih =>
    obtain ⟨_,fired,tail⟩ := Option.bind_eq_some_iff.mp pre
    simpa [run,fired] using ih tail

def Window.wait (w : Window m t moves event owner inside) (legal : run w.before more = some late)
    (apart : ∀ p ∈ more, SourceDisjointHistory.Apart p event) : Window m t (moves ++ more) event owner inside :=
  {w with before := late, legal := (append_run w.legal).trans legal,
          redex := (SourceDisjointHistory.run_subtree apart legal).trans w.redex}

/-- Exchange the selected beta with a whole disjoint source interval. Both
    orders reach the same marked source state, even when the selected
    window already arose from duplication and has nontrivial copy marks. -/
theorem exchange (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (w : Window m t moves event owner inside)
    (legal : run w.before more = some late) (apart : ∀ x ∈ more, SourceDisjointHistory.Apart x event) :
    ∃ u v, step w.before event = some u ∧ run u more = some v ∧ step late event = some v ∧
      run (initial t) (moves ++ event :: more) = some v ∧ run (initial t) ((moves ++ more) ++ [event]) = some v ∧
      targetTable w (FrontCopyReplay.decode r) u p n = targetTable (w.wait legal apart) (FrontCopyReplay.decode r) v p n := by
  obtain ⟨u,fire,_,cu,_⟩ := observed ct pre hit w
  obtain ⟨v,tail,last⟩ := SourceDisjointHistory.run_exchange apart legal fire
  obtain ⟨v',fire',script,cv,_⟩ := observed ct pre hit (w.wait legal apart)
  obtain rfl := Option.some.inj (last.symm.trans fire')
  exact ⟨u,v,fire,tail,last,by rw [append_run w.legal]; simp [run,fire,tail],script,
    funext fun i => funext fun j => (cu i j).trans (cv i j).symm⟩

end S8S10.PortOrigin.SpreadCopyDevelopment
