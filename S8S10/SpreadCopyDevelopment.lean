import S8S10.SpreadCopyBinding
import S8S10.NestedSpreadSourceHistory
import S8S10.SourceEventOrigins

namespace S8S10.PortOrigin.SpreadCopyDevelopment

open Source (Addr subtermAt)
open Development (Marked Mark)
open FiniteSourceHistory (initial run step)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open SpreadCopyMeeting (Site locate)
open NestedSpreadSourceHistory (uses mem_uses)
open GroupedRequestMachine (absoluteUses)

/-- Bind the window to an actual source contraction and to the two
    physical objects' original locations. Current addresses may differ
    from the original ones and either arm may already be empty. -/
structure Window (m : Site) (src : Term) (moves : List Addr) (event owner inside : Addr) where
  before : Marked
  body : Marked
  arg : Marked
  appMark : Mark
  lamMark : Mark
  varMark : Mark
  binderMark : Mark
  legal : run (initial src) moves = some before
  redex : subtree before event = some (.app appMark (.lam lamMark body) arg)
  cutOrigin : appMark.origin = m.cut
  fnOrigin : lamMark.origin = m.fork.owner
  binder : markAt arg owner = some binderMark
  occurrence : markAt arg (owner ++ .body :: inside) = some varMark
  binderOrigin : binderMark.origin = m.pos.obj.location
  varOrigin : varMark.origin = m.neg.obj.location ++ [.body]
  owns : CopiedSourceBinder.Owns arg.erase owner inside

def expose (m : Site) (src : Term) (moves : List Addr) (event owner inside : Addr) :
    Option (Window m src moves event owner inside) :=
  match legal : run (initial src) moves with
  | none => none
  | some before =>
    match redex : subtree before event with
    | some (.app a (.lam f b) arg) =>
      match lam : subtermAt arg.erase owner, bx : markAt arg owner, vx : markAt arg (owner ++ .body :: inside) with
      | some (.lam obj), some bm, some vm =>
        if ok : a.origin = m.cut ∧ f.origin = m.fork.owner ∧ bm.origin = m.pos.obj.location ∧
            vm.origin = m.neg.obj.location ++ [.body] ∧ subtermAt obj inside = some (.var (inside.count .body)) then
          some ⟨before,b,arg,a,f,vm,bm,legal,redex,ok.1,ok.2.1,bx,vx,ok.2.2.1,ok.2.2.2.1,_,lam,ok.2.2.2.2⟩
        else none
      | _,_,_ => none
    | _ => none

def groups (w : Window m t moves event owner inside) (b : Bool) := uses w.body (absoluteUses m.fork b)

def targetTable (w : Window m t moves event owner inside) (g : Net GroupedRequestMachine.Node)
    (u : Marked) (p n : Nat) :=
  SpreadCopyMeeting.portTable (fun ps => uses w.body (ps.map (fun pin => pin.request.origin))) g u event owner inside p n

def sourceTable (w : Window m t moves event owner inside) (u : Marked) :=
  SourceEventCells.probe u event owner inside (groups w) (groups w)

theorem physical_source (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (w : Window m t moves event owner inside) (u : Marked) :
    targetTable w (FrontCopyReplay.decode r) u p n = sourceTable w u :=
  SpreadCopyMeeting.port_table ct pre hit _ _ _ _ _

private theorem disjoint (valid : Compiler.CompiledForks.Valid t g id' m.fork)
    (w : Window m t moves event owner inside) (l : v ∈ groups w false) (r : v ∈ groups w true) : False := by
  obtain ⟨_,_,x,hx,mx⟩ := mem_uses.mp l
  obtain ⟨_,_,y,hy,my⟩ := mem_uses.mp r
  cases Option.some.inj (hx.symm.trans hy)
  rw [ForkChainLabels.absolute_arm] at mx my
  obtain ⟨p,hp,ep⟩ := List.mem_map.mp mx
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp my
  exact valid.separate p hp ((show p = q by simpa using ep.trans eq.symm) ▸ hq)

/-- Read each node's two parents against the immediately preceding source
    state. This distinguishes calls with the same original syntax paths. -/
theorem parents (w : Window m t moves event owner inside) (fire : step w.before event = some u)
    (member : v ∈ groups w i) (candidate : z ∈ groups w j) :
    let occurrence := event ++ (v ++ (owner ++ .body :: inside))
    let binder := event ++ (z ++ owner)
    (Source.binderAt u.erase occurrence = some binder ↔
      (SourceEventOrigins.read w.before u occurrence).bind List.head? =
        (SourceEventOrigins.read w.before u binder).bind List.head?) ∧
    SourceEventOrigins.read w.before u occurrence = some [event ++ (.fn :: .body :: v),event ++ (.arg :: (owner ++ .body :: inside))] ∧
    SourceEventOrigins.read w.before u binder = some [event ++ (.fn :: .body :: z),event ++ (.arg :: owner)] := by
  obtain ⟨_,hv,_,hx,_⟩ := mem_uses.mp member
  obtain ⟨_,hz,_,hy,_⟩ := mem_uses.mp candidate
  exact SourceEventOrigins.binding_iff (FiniteSourceHistory.reach_of_run w.legal) fire w.redex w.owns
    hv hz hx hy w.occurrence w.binder

/-- The four physical auxiliary sockets read a diagonal of *current*
    occurrences. When erasure empties one arm, this window cannot select
    either native patch under the existing exact-support observation. -/
theorem observed (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) (w : Window m t moves event owner inside) :
    ∃ u, step w.before event = some u ∧ run (initial t) (moves ++ [event]) = some u ∧
      (∀ i j, targetTable w (FrontCopyReplay.decode r) u p n i j = some (if i = j then groups w i else [])) ∧
      BindingChoice.select (targetTable w (FrontCopyReplay.decode r) u p n) =
        (if (groups w false).isEmpty || (groups w true).isEmpty then none else some true) := by
  obtain ⟨_,_,fork,_,_⟩ := SpreadCopyMeeting.located ct pre hit
  have valid := CompiledForkCells.valid_lookup fork
  obtain ⟨u,fire⟩ := CompiledForkBeta.step_here w.redex
  have bound (i v) (h : v ∈ groups w i) := (mem_uses.mp h).2.1
  have apart (i j : Bool) (v : Addr) (off : i ≠ j) (l : v ∈ groups w i) (h : v ∈ groups w j) : False := by
    cases i <;> cases j <;> first | exact off rfl | exact disjoint valid w l h | exact disjoint valid w h l
  refine ⟨u,fire,(CompiledIdentityBinding.after_script w.legal).trans fire,?_⟩
  unfold targetTable
  rw [SpreadCopyMeeting.port_table ct pre hit]
  change (∀ i j, SourceEventCells.probe u event owner inside (groups w) (groups w) i j = _) ∧ _
  constructor
  · intro i j
    rw [SourceEventCells.intersection fire w.redex w.owns bound bound]
    by_cases eq : i = j
    · subst j; simp
    · simp only [if_neg eq,Option.some.injEq,List.filter_eq_nil_iff]
      exact fun v hv h => apart i j v eq hv (List.contains_iff_mem.mp h)
  · have choice := SourceEventCells.choice fire w.redex w.owns bound bound
    change BindingChoice.select (SourceEventCells.probe u event owner inside (groups w) (groups w)) = _
    split
    · rename_i empty
      apply Option.eq_none_iff_forall_ne_some.mpr
      intro d h
      have supp := (choice d).mp h
      rcases Bool.or_eq_true_iff.mp empty with left | right
      · obtain ⟨v,hv,_⟩ := (supp false false).mpr (.inr rfl)
        simp [List.isEmpty_iff.mp left] at hv
      · obtain ⟨v,hv,_⟩ := (supp true true).mpr (.inr rfl)
        simp [List.isEmpty_iff.mp right] at hv
    · rename_i full
      apply (choice true).mpr
      intro i j
      simp only [Bool.true_eq_false,false_or]
      constructor
      · rintro ⟨v,hv,hj⟩
        exact Classical.byContradiction fun ne => apart i j v ne hv hj
      · rintro rfl
        have ne : groups w i ≠ [] := by intro nil; cases i <;> simp [nil] at full
        obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ne
        exact ⟨v,hv,hv⟩

end S8S10.PortOrigin.SpreadCopyDevelopment
