import S8S10.SourceVariableHistory

namespace S8S10.PortOrigin.VariableHistorySearch

open Development (Mark Marked)
open Source (Addr subtermAt)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open FiniteSourceHistory (addresses initial run step)
open VariableCopyBirth (Var From)
open SourceVariableHistory (History Realized)

/-- The live variable marks in this snapshot, with no binder lookup. -/
def vars : Marked → List Mark
  | .var m _ => [m]
  | .lam _ s => vars s
  | .app _ f a => vars f ++ vars a

theorem mem_vars : x ∈ vars s ↔ Var s x := by
  induction s with
  | var => simp [vars,Var,eq_comm]
  | lam _ _ ih => exact ih
  | app _ _ _ hf ha => simp [vars,Var,hf,ha]

private theorem address_of {s : Marked} (h : markAt s p = some x) : p ∈ addresses s := by
  induction s generalizing p with
  | var => cases p with | nil => simp [addresses] | cons d p => cases d <;> cases h
  | lam _ b ih =>
    cases p with
    | nil => simp [addresses]
    | cons d p => cases d <;> first | cases h | simpa [addresses] using ih h
  | app _ f a hf ha =>
    cases p with
    | nil => simp [addresses]
    | cons d p => cases d <;> first | cases h | simpa [addresses] using hf h | simpa [addresses] using ha h

def uses (body : Marked) : List Mark := (addresses body).filterMap fun p =>
  if subtermAt body.erase p = some (.var (p.count .body)) then markAt body p else none

theorem mem_uses : m ∈ uses body ↔ ∃ p, subtermAt body.erase p = some (.var (p.count .body)) ∧ markAt body p = some m := by
  constructor
  · intro h
    obtain ⟨p,_,found⟩ := List.mem_filterMap.mp h
    split at found
    · exact ⟨p,by assumption,found⟩
    · contradiction
  · rintro ⟨p,kind,found⟩
    exact List.mem_filterMap.mpr ⟨p,address_of found,by simp [kind,found]⟩

/-- Every use of the contracted binder and every variable in its actual
    argument is obtained from the beta redex before substitution. -/
def births (s : Marked) (cut : Addr) : List (Mark × Mark) :=
  match subtree s cut with
  | some (.app _ (.lam _ body) arg) => (uses body).flatMap fun m => (vars arg).map (m,·)
  | _ => []

theorem mem_births : (m,y) ∈ births s cut ↔ From s cut m y := by
  constructor
  · intro h
    unfold births at h
    split at h
    next _ _ body arg red =>
      obtain ⟨v,use,pairs⟩ := List.mem_flatMap.mp h
      obtain ⟨w,leaf,eq⟩ := List.mem_map.mp pairs
      cases eq
      obtain ⟨p,kind,found⟩ := mem_uses.mp use
      obtain ⟨q,k,atY,var_⟩ := VariableCopyBirth.var_iff.mp (mem_vars.mp leaf)
      exact ⟨_,_,_,_,p,q,k,red,kind,found,atY,var_⟩
    next => cases h
  · rintro ⟨_,_,body,arg,p,q,k,red,kind,atM,atY,var_⟩
    simp only [births,red]
    exact List.mem_flatMap.mpr ⟨m,mem_uses.mpr ⟨p,kind,atM⟩,List.mem_map.mpr
      ⟨y,mem_vars.mpr (VariableCopyBirth.var_iff.mpr ⟨q,k,atY,var_⟩),rfl⟩⟩

structure State where
  term : Marked
  histories : Mark → List History

def start (t : Term) : State :=
  ⟨initial t,fun x => if x.copies.isEmpty && ((subtermAt t x.origin).any fun a => a matches .var _) then [.source x.origin] else []⟩

def advance (v : State) (cut : Addr) (s : Marked) : State :=
  ⟨s,fun x => (if x ∈ vars s then v.histories x else []) ++
    (births v.term cut).flatMap fun (m,y) =>
      if Lineage.inserted m y = x then (v.histories y).map (.copy m) else []⟩

def walk (v : State) : List Addr → Option State
  | [] => some v
  | cut :: cs => (step v.term cut).bind fun s => walk (advance v cut s) cs

structure Valid (t : Term) (xs : List Addr) (v : State) : Prop where
  ran : run (initial t) xs = some v.term
  sound : ∀ x h, h ∈ v.histories x → Realized t xs v.term h ∧ h.variable = x
  exists_hist : ∀ x, Var v.term x → ∃ h, h ∈ v.histories x

theorem at_start (t : Term) : Valid t [] (start t) := by
  refine ⟨rfl,?_,?_⟩
  · intro x h mem
    change h ∈ (if _ then _ else []) at mem
    split at mem
    next yes =>
      obtain ⟨empty,isVar⟩ := Bool.and_eq_true_iff.mp yes
      simp only [Option.any_eq_true] at isVar
      obtain ⟨a,atPos,kind⟩ := isVar
      cases a with
      | var k =>
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨.source atPos,by cases x; simp_all [History.variable]⟩
      | lam | app => contradiction
    next => cases mem
  · intro x live
    obtain ⟨p,k,hx,leaf⟩ := VariableCopyBirth.var_iff.mp live
    change subtermAt (initial t).erase p = some (.var k) at leaf
    rw [FiniteSourceHistory.initial_erase] at leaf
    obtain rfl := Option.some.inj ((SourceVariableHistory.at_source leaf).symm.trans hx)
    exact ⟨.source p,by simp [start,leaf]⟩

theorem at_next (v : Valid t xs q) (fire : step q.term c = some s) :
    Valid t (xs ++ [c]) (advance q c s) := by
  refine ⟨by simp [FiniteSourceHistory.run_append,v.ran,run,fire,advance],?_,?_⟩
  · intro x h mem
    rcases List.mem_append.mp mem with kept | born
    · split at kept
      next live =>
        obtain ⟨r,hx⟩ := v.sound _ _ kept
        exact ⟨.keep r fire (hx ▸ mem_vars.mp live),hx⟩
      next => cases kept
    · obtain ⟨⟨m,y⟩,pair,born⟩ := List.mem_flatMap.mp born
      dsimp only at born
      split at born
      next eq =>
        obtain ⟨old,prior,rfl⟩ := List.mem_map.mp born
        obtain ⟨r,hx⟩ := v.sound _ _ prior
        exact ⟨.copy r fire (hx ▸ mem_births.mp pair),by simpa [History.variable,hx] using eq⟩
      next => cases born
  · intro x live
    change Var s x at live
    rcases VariableCopyBirth.cases_step fire live with old | ⟨m,y,birth,rfl⟩
    · obtain ⟨h,mem⟩ := v.exists_hist _ old
      exact ⟨h,List.mem_append_left _ (by simpa [mem_vars.mpr live] using mem)⟩
    · obtain ⟨h,mem⟩ := v.exists_hist _ (VariableCopyBirth.parent_var birth)
      refine ⟨.copy m h,List.mem_append_right _ (List.mem_flatMap.mpr ⟨(m,y),mem_births.mpr birth,?_⟩)⟩
      simp [mem]

theorem walks (v : Valid t xs q) (ran : run q.term cs = some s) :
    ∃ u, walk q cs = some u ∧ u.term = s ∧ Valid t (xs ++ cs) u := by
  induction cs generalizing xs q with
  | nil => exact ⟨q,rfl,Option.some.inj ran,by simpa using v⟩
  | cons c cs ih =>
    obtain ⟨w,fire,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨u,go,eq,cert⟩ := ih (at_next v fire) rest
    exact ⟨u,by simpa [walk,fire] using go,eq,by simpa using cert⟩

theorem replay (ran : run (initial t) cs = some s) :
    ∃ u, walk (start t) cs = some u ∧ u.term = s ∧ Valid t cs u := by
  simpa using walks (at_start t) ran

end S8S10.PortOrigin.VariableHistorySearch
