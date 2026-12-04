import S8S10.SpreadCopyCrossing

namespace S8S10.PortOrigin.SpreadCopyCrossing

open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (run initial step)
open RepeatedLocalHistory (subtree)
open NestedSpreadSourceHistory (uses mem_uses)
open GroupedRequestMachine (absoluteUses)

structure Window (m : Site) (t : Term) (moves : List Addr) (event owner : Addr) where
  before : Marked
  body : Marked
  arg : Marked
  innerBody : Marked
  appMark : Mark
  fnMark : Mark
  innerMark : Mark
  legal : run (initial t) moves = some before
  redex : subtree before event = some (.app appMark (.lam fnMark body) arg)
  inner : subtree arg owner = some (.lam innerMark innerBody)
  cutOrigin : appMark.origin = m.cut
  fnOrigin : fnMark.origin = m.outer.owner
  binderOrigin : innerMark.origin = m.inner.owner

def expose (m : Site) (t : Term) (moves : List Addr) (event owner : Addr) : Option (Window m t moves event owner) :=
  match legal : run (initial t) moves with
  | some before =>
    match redex : subtree before event with
    | some (.app am (.lam fm b) arg) =>
      match inner : subtree arg owner with
      | some (.lam im body) =>
        if origins : am.origin = m.cut ∧ fm.origin = m.outer.owner ∧ im.origin = m.inner.owner then
          some ⟨before,b,arg,body,am,fm,im,legal,redex,inner,origins.1,origins.2.1,origins.2.2⟩
        else none
      | _ => none
    | _ => none
  | none => none

def rows (w : Window m t moves event owner) (i : Bool) := uses w.body (absoluteUses m.outer i)
def cols (w : Window m t moves event owner) (j : Bool) := uses w.innerBody (absoluteUses m.inner j)
def targetTable (w : Window m t moves event owner) (g : Net GroupedRequestMachine.Node) (u : Marked) (p n : Nat) :=
  portRectangle (uses w.body) (uses w.innerBody) g u event owner p n

private theorem select_product {a b : Bool → List Addr}
    (cells : ∀ i j, q i j = some (SourceEventCells.pairs (a i) (b j))) :
    BindingChoice.select q = (if (a false).isEmpty || (a true).isEmpty || (b false).isEmpty || (b true).isEmpty
      then none else some false) := by
  have occupied (i j) : BindingChoice.binding q i j ↔ a i ≠ [] ∧ b j ≠ [] := by
    simp only [BindingChoice.binding,cells,Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
    constructor
    · rintro ⟨⟨v,x⟩,mem⟩
      have pair := SourceEventCells.mem_pairs.mp mem
      exact ⟨List.ne_nil_of_mem pair.1,List.ne_nil_of_mem pair.2⟩
    · rintro ⟨l,r⟩
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ l
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ r
      exact ⟨_,SourceEventCells.mem_pairs.mpr ⟨hv,hx⟩⟩
  split
  · rename_i empty
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro d bit
    have support := ((BindingChoice.select_eq_some_iff _ _).mp bit).2 d |>.mpr rfl
    have diag (i : Bool) : a i ≠ [] ∧ b i ≠ [] := (occupied i i).mp ((support i i).mp (by cases d <;> cases i <;> rfl))
    simp [List.isEmpty_iff,(diag false).1,(diag false).2,(diag true).1,(diag true).2] at empty
  · rename_i full
    apply BindingChoice.select_by_occupancy false (fun i j => by simp [cells])
    intro i j
    rw [occupied,Patch.supports_comm]
    cases i <;> cases j <;> simp_all [List.isEmpty_iff]

theorem observed (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (w : Window m t moves event owner) :
    ∃ u, step w.before event = some u ∧ run (initial t) (moves ++ [event]) = some u ∧
      (∀ i j, targetTable w (FrontCopyReplay.decode r) u p n i j = some (SourceEventCells.pairs (rows w i) (cols w j))) ∧
      BindingChoice.select (targetTable w (FrontCopyReplay.decode r) u p n) =
        (if (rows w false).isEmpty || (rows w true).isEmpty || (cols w false).isEmpty || (cols w true).isEmpty
          then none else some false) := by
  obtain ⟨u,fire⟩ := CompiledForkBeta.step_here w.redex
  have outerUse (i v) (h : v ∈ rows w i) := (mem_uses.mp h).2.1
  have innerUse (j x) (h : x ∈ cols w j) : CopiedSourceBinder.Owns w.arg.erase owner x :=
    ⟨_,by rw [CompiledIdentityWindows.erased_subtree,w.inner]; rfl,(mem_uses.mp h).2.1⟩
  have cells := SourceEventCells.rectangle fire w.redex outerUse innerUse
  refine ⟨u,fire,(CompiledIdentityBinding.after_script w.legal).trans fire,?_⟩
  rw [targetTable,rectangle ct pre hit]
  exact ⟨cells,select_product cells⟩

structure Probe where
  moves : List Addr
  event : Addr
  owner : Addr

def answerAt (m : Site) (t : Term) (x : Probe) : Option Bool := do
  let w ← expose m t x.moves x.event x.owner
  let u ← step w.before x.event
  BindingChoice.select (SourceEventCells.nestedProbe u x.event x.owner (rows w) (cols w))

theorem answerAt_sound (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (ans : answerAt m t x = some d) : d = false := by
  obtain ⟨w,_,rest⟩ := Option.bind_eq_some_iff.mp ans
  obtain ⟨u,fire,bit⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨v,last,_,_,source⟩ := observed ct pre hit w
  cases Option.some.inj (fire.symm.trans last)
  rw [targetTable,rectangle ct pre hit] at source
  change BindingChoice.select (SourceEventCells.nestedProbe u x.event x.owner (rows w) (cols w)) = _ at source
  rw [bit] at source
  split at source <;> cases source
  rfl

def queryWith (observe : Site → Probe) (r : RefState) (p n : Nat) : Option Bool := do
  let m ← locate r p n
  let t ← r.source?
  answerAt m t (observe m) <|> query r p n

theorem query_agrees (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) (observe : Site → Probe) :
    queryWith observe r p n = query r p n := by
  cases hit : locate r p n with
  | none => simp [queryWith,query,hit]
  | some m =>
    simp only [queryWith,hit,RefState.source_of_steps ct pre]
    cases obs : answerAt m t (observe m) with
    | none => simp [obs]
    | some d =>
      obtain rfl := answerAt_sound ct pre hit obs
      simp [obs,answer ct pre hit]

end S8S10.PortOrigin.SpreadCopyCrossing
