import S8S10.BinderBirthRectangle

namespace S8S10.PortOrigin.DirectSocketScope

open Development (Mark Marked)
open NativeBinderSocketRead (Arms available)
open FiniteSourceHistory (run initial)
open MarkedScopeOrder (path before)
open VariablePortReference (owner)
open SourceMarkWords (code)
open FanJointWitness (Cells)

theorem ancestor (start : run (initial t) ps = some s) (edge : owner s x = some b) :
    path b <+: path x := by
  obtain ⟨v,a,atX,atB,lex⟩ := (VariablePortReference.owner_iff start).mp edge
  obtain ⟨_,q,rfl,_⟩ := LexicalSubterm.binder_iff.mp lex
  exact (MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable (FiniteSourceHistory.reach_of_run start)) atB atX).mpr
    (List.prefix_append ..)

/-- Necessary irrespective of which valid prefix made the marks resident. -/
def possible (t : Term) (x b : Mark) := Source.binderAt t x.origin == some b.origin && (path b).isPrefixOf (path x)

theorem necessary (ct : t.Closed) (start : run (initial t) ps = some s) (edge : owner s x = some b) :
    possible t x b = true :=
  Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (FirstForkUnused.original ct start edge),
    List.isPrefixOf_iff_prefix.mpr (ancestor start edge)⟩

def table (a : Arms) (binds : Mark → Mark → Bool) : Cells := fun i j => some <|
  (a.binders.get i).flatMap fun b => (a.variables.get j).filterMap fun x =>
    if a.accepts x && binds x b then some (x,b) else none

theorem arm_mem {a : Branches (List Mark)} (mem : x ∈ a.get i) : x ∈ a.first ++ a.second := by
  cases i <;> simp_all [Branches.get]

private theorem filter_eq {l : List α} {f g : α → Option β} (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.filterMap_cons,h _ (.head _),ih (fun y hy => h y (.tail _ hy))]

private theorem flat_eq {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,h _ (.head _),ih (fun y hy => h y (.tail _ hy))]

theorem table_congr {a : Arms} (law : ∀ b ∈ a.binders.first ++ a.binders.second,
    ∀ x ∈ a.variables.first ++ a.variables.second, a.accepts x = true → f x b = g x b) :
    table a f = table a g := by
  funext i j
  unfold table
  apply congrArg some
  apply flat_eq
  intro b hb
  apply filter_eq
  intro x hx
  cases ok : a.accepts x with
  | false => rfl
  | true => simp [law b (arm_mem hb) x (arm_mem hx) ok]

/-- Check only pairs that could bind. Both the original binding position
    and ancestry can reject pairs with different copy histories. -/
def aligned (t : Term) (a : Arms) := (a.binders.first ++ a.binders.second).all fun b =>
  (a.variables.first ++ a.variables.second).all fun x => !(a.accepts x && possible t x b) || x.copies == b.copies

theorem exact {a : Arms} (ct : t.Closed) (start : run (initial t) ps = some s)
    (same : aligned t a = true) (ready : available a s (owner s) = true) :
    a.cells (owner s) = table a (possible t) := by
  apply table_congr (f := fun x b => owner s x == some b)
  intro b hb x hx accept
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  refine ⟨necessary ct start,fun poss => ?_⟩
  have eq := List.all_eq_true.mp (List.all_eq_true.mp same b hb) x hx
  have cp : x.copies = b.copies := by simpa [accept,poss] using eq
  have lex := beq_iff_eq.mp (Bool.and_eq_true_iff.mp poss).1
  have peer : SameCopyBinding.atOrigin x b.origin = b := by simp [SameCopyBinding.atOrigin,cp]
  have seen := SourceSuffixWords.address_mem (NativeBinderSocketRead.available_present ready hb hx).1
  obtain ⟨_,bound⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).2 x hx)
  rw [← peer] at seen
  exact peer ▸ SameCopyBinding.owner ct start (BinderBirthRectangle.live_of_owner start bound) lex seen

theorem report (ct : t.Closed) (dec : NativeBinderSocketRead.decode t g k = some a) (same : aligned t a = true)
    (rd : NativeBinderSocketRead.computed t g k ps w) : w = table a (possible t) := by
  obtain ⟨_,s,found,start,obs⟩ := (NativeBinderSocketRead.reports_iff ct).mp rd
  cases Option.some.inj (found.symm.trans dec)
  unfold NativeBinderSocketRead.observe at obs
  split at obs
  next ready => exact (Option.some.inj obs).symm.trans (exact ct start same ready)
  next => contradiction

end S8S10.PortOrigin.DirectSocketScope
