import S8S10.LocalCutHistory

namespace S8S10.PortOrigin.LocalCutHistory

open Development (Mark Marked)
open Source (Addr)
open FiniteSourceHistory (run step)
open ResidualCutDomain (At)

private def Present (s : Marked) (a : Addr) := ∃ p, At s a p

private theorem app_parts : clear (.app m f a) xs = true ↔ clear f xs = true ∧ clear a xs = true ∧
    (∀ k ∈ xs, Present f k → ¬ Present a k) ∧
    (m.origin ∈ xs → ¬ Present f m.origin ∧ ¬ Present a m.origin) := by
  simp only [clear_iff]
  constructor
  · intro yes
    refine ⟨fun k hk p q l r => ?_,fun k hk p q l r => ?_,?_,?_⟩
    · exact (List.cons.inj (yes k hk (.fn :: p) (.fn :: q) l r)).2
    · exact (List.cons.inj (yes k hk (.arg :: p) (.arg :: q) l r)).2
    · rintro k hk ⟨p,l⟩ ⟨q,r⟩
      cases yes k hk (.fn :: p) (.arg :: q) l r
    · intro h
      constructor
      · rintro ⟨p,l⟩
        cases yes _ h [] (.fn :: p) ⟨m,rfl,rfl⟩ l
      · rintro ⟨q,r⟩
        cases yes _ h [] (.arg :: q) ⟨m,rfl,rfl⟩ r
  · rintro ⟨lf,ra,apart,root⟩ k hk p q hp hq
    have node (e : At (.app m f a) k []) : k = m.origin := by
      obtain ⟨n,mn,eq⟩ := e
      cases mn
      exact eq.symm
    have impossible {r : Addr} : ¬ At (.app m f a) k (.body :: r) := fun ⟨_,h,_⟩ => by cases h
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons d q =>
        cases node hp
        cases d with
        | fn => exact ((root hk).1 ⟨q,hq⟩).elim
        | arg => exact ((root hk).2 ⟨q,hq⟩).elim
        | body => exact (impossible hq).elim
    | cons d p =>
      cases q with
      | nil =>
        cases node hq
        cases d with
        | fn => exact ((root hk).1 ⟨p,hp⟩).elim
        | arg => exact ((root hk).2 ⟨p,hp⟩).elim
        | body => exact (impossible hp).elim
      | cons e q =>
        cases d <;> cases e <;> first
          | exact (impossible hp).elim
          | exact (impossible hq).elim
          | exact congrArg (_ :: ·) (lf k hk p q hp hq)
          | exact congrArg (_ :: ·) (ra k hk p q hp hq)
          | exact (apart k hk ⟨p,hp⟩ ⟨q,hq⟩).elim
          | exact (apart k hk ⟨q,hq⟩ ⟨p,hp⟩).elim

private theorem before (ran : run s ps = some u) (present : Present u k) : Present s k := by
  obtain ⟨p,atP⟩ := present
  exact earlier ran atP

/-- When two different children of an application are reduced, both
    intermediate states have unique tracked origins provided the initial
    and final states do. Neither child is required to be affine. -/
theorem independent (left : run f ps = some f') (right : run a qs = some a')
    (old : clear (.app m f a) xs = true) (last : clear (.app m f' a') xs = true) :
    clear (.app m f' a) xs = true ∧ clear (.app m f a') xs = true := by
  obtain ⟨lf,ra,apart,root⟩ := app_parts.mp old
  obtain ⟨lf',ra',_,_⟩ := app_parts.mp last
  refine ⟨app_parts.mpr ⟨lf',ra,fun k hk l => apart k hk (before left l),fun h => ?_⟩,
    app_parts.mpr ⟨lf,ra',fun k hk l r => apart k hk l (before right r),fun h => ?_⟩⟩
  · exact ⟨fun l => (root h).1 (before left l),(root h).2⟩
  · exact ⟨(root h).1,fun r => (root h).2 (before right r)⟩

private theorem clear_first : check xs s ps = true → clear s xs = true := by
  cases ps with
  | nil => exact id
  | cons p ps => exact fun h => (Bool.and_eq_true_iff.mp h).1

/-- Exchange a beta in the function with one in the argument, preserving
    the entire local check for any following script, even a failing one. -/
theorem swap_children (left : step f p = some f') (right : step a q = some a') (tail_ : List Addr) :
    check xs (.app m f a) ((.fn :: p) :: (.arg :: q) :: tail_) =
      check xs (.app m f a) ((.arg :: q) :: (.fn :: p) :: tail_) := by
  simp only [check,FiniteSourceHistory.step_fn,FiniteSourceHistory.step_arg,left,right,Option.map_some,Option.any_some]
  cases old : clear (.app m f a) xs with
  | false => rfl
  | true =>
    cases last : check xs (.app m f' a') tail_ with
    | false => simp
    | true =>
      obtain ⟨l,r⟩ := independent (ps := [p]) (qs := [q]) (by simpa [run] using left)
        (by simpa [run] using right) old (clear_first last)
      simp [l,r]

private theorem lam_parts : clear (.lam m body) xs = true ↔ clear body xs = true ∧
    (m.origin ∈ xs → ¬ Present body m.origin) := by
  simp only [clear_iff]
  constructor
  · intro yes
    refine ⟨fun k hk p q l r => (List.cons.inj (yes k hk (.body :: p) (.body :: q) l r)).2,?_⟩
    rintro hk ⟨p,l⟩
    cases yes _ hk [] (.body :: p) ⟨m,rfl,rfl⟩ l
  · rintro ⟨child,root⟩ k hk p q hp hq
    have node (e : At (.lam m body) k []) : k = m.origin := by
      obtain ⟨n,mn,eq⟩ := e; cases mn; exact eq.symm
    have fn {r : Addr} : ¬ At (.lam m body) k (.fn :: r) := fun ⟨_,h,_⟩ => by cases h
    have arg {r : Addr} : ¬ At (.lam m body) k (.arg :: r) := fun ⟨_,h,_⟩ => by cases h
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons e q =>
        cases node hp
        cases e <;> first | exact (fn hq).elim | exact (arg hq).elim | exact (root hk ⟨q,hq⟩).elim
    | cons d p =>
      cases q with
      | nil =>
        cases node hq
        cases d <;> first | exact (fn hp).elim | exact (arg hp).elim | exact (root hk ⟨p,hp⟩).elim
      | cons e q =>
        cases d <;> cases e <;> first
          | exact (fn hp).elim
          | exact (fn hq).elim
          | exact (arg hp).elim
          | exact (arg hq).elim
          | exact congrArg (_ :: ·) (child k hk p q hp hq)

private theorem under_lam (fire : step body p = some b) (start : clear (.lam m body) xs = true)
    (ok : clear b xs = true) : clear (.lam m b) xs = true := by
  have ran : run body [p] = some b := by simpa [run] using fire
  exact lam_parts.mpr ⟨ok,fun h present => (lam_parts.mp start).2 h (before ran present)⟩

private theorem under_fn (fire : step f p = some f') (start : clear (.app m f a) xs = true)
    (ok : clear f' xs = true) : clear (.app m f' a) xs = true := by
  have ran : run f [p] = some f' := by simpa [run] using fire
  obtain ⟨_,ra,apart,root⟩ := app_parts.mp start
  exact app_parts.mpr ⟨ok,ra,fun k hk l => apart k hk (before ran l),
    fun h => ⟨fun l => (root h).1 (before ran l),(root h).2⟩⟩

private theorem under_arg (fire : step a p = some a') (start : clear (.app m f a) xs = true)
    (ok : clear a' xs = true) : clear (.app m f a') xs = true := by
  have ran : run a [p] = some a' := by simpa [run] using fire
  obtain ⟨lf,_,apart,root⟩ := app_parts.mp start
  exact app_parts.mpr ⟨lf,ok,fun k hk l r => apart k hk l (before ran r),
    fun h => ⟨(root h).1,fun r => (root h).2 (before ran r)⟩⟩

def Disjoint (p q : Addr) := ¬ p <+: q ∧ ¬ q <+: p

private theorem drop {d : Branch} (apart : Disjoint (d :: p) (d :: q)) : Disjoint p q :=
  ⟨fun h => apart.1 (List.cons_prefix_cons.mpr ⟨rfl,h⟩),fun h => apart.2 (List.cons_prefix_cons.mpr ⟨rfl,h⟩)⟩

/-- A diamond at incomparable syntax addresses preserves all term marks.
    Each midpoint satisfies the origin check whenever its endpoints do.
    The proof descends through the shared syntax context. -/
theorem disjoint_steps (s : Marked) (apart : Disjoint p q) (left : step s p = some l) (right : step s q = some r) :
    ∃ u, step l q = some u ∧ step r p = some u ∧ ∀ xs, clear s xs = true → clear u xs = true →
      clear l xs = true ∧ clear r xs = true := by
  induction s generalizing p q l r with
  | var m i => cases p <;> cases left
  | lam m body ih =>
    cases p with
    | nil => exact (apart.1 (by simp)).elim
    | cons d p =>
      cases q with
      | nil => exact (apart.2 (by simp)).elim
      | cons e q =>
        cases d <;> cases e <;> try contradiction
        obtain ⟨l',a,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_body .. ▸ left)
        obtain ⟨r',b,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_body .. ▸ right)
        obtain ⟨u,rl,lr,clear_⟩ := ih (drop apart) a b
        refine ⟨.lam m u,by simp [FiniteSourceHistory.step_body,rl],by simp [FiniteSourceHistory.step_body,lr],?_⟩
        intro xs start last
        obtain ⟨ok,ok'⟩ := clear_ xs (lam_parts.mp start).1 (lam_parts.mp last).1
        exact ⟨under_lam a start ok,under_lam b start ok'⟩
  | app m f arg ih ij =>
    have body_none (q : Addr) : step (.app m f arg) (.body :: q) = none := by cases f <;> rfl
    cases p with
    | nil => exact (apart.1 (by simp)).elim
    | cons d p =>
      cases q with
      | nil => exact (apart.2 (by simp)).elim
      | cons e q =>
        cases d <;> cases e
        all_goals first | exact (Option.noConfusion ((body_none _).symm.trans left)) |
          exact (Option.noConfusion ((body_none _).symm.trans right)) | skip
        case fn.fn =>
          obtain ⟨l',a,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_fn .. ▸ left)
          obtain ⟨r',b,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_fn .. ▸ right)
          obtain ⟨u,rl,lr,cc⟩ := ih (drop apart) a b
          refine ⟨.app m u arg,by simp [FiniteSourceHistory.step_fn,rl],by simp [FiniteSourceHistory.step_fn,lr],?_⟩
          intro xs start last
          obtain ⟨ok,ok'⟩ := cc xs (app_parts.mp start).1 (app_parts.mp last).1
          exact ⟨under_fn a start ok,under_fn b start ok'⟩
        case arg.arg =>
          obtain ⟨l',a,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_arg .. ▸ left)
          obtain ⟨r',b,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_arg .. ▸ right)
          obtain ⟨u,rl,lr,cc⟩ := ij (drop apart) a b
          refine ⟨.app m f u,by simp [FiniteSourceHistory.step_arg,rl],by simp [FiniteSourceHistory.step_arg,lr],?_⟩
          intro xs start last
          obtain ⟨ok,ok'⟩ := cc xs (app_parts.mp start).2.1 (app_parts.mp last).2.1
          exact ⟨under_arg a start ok,under_arg b start ok'⟩
        case fn.arg =>
          obtain ⟨l',a,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_fn .. ▸ left)
          obtain ⟨r',b,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_arg .. ▸ right)
          refine ⟨.app m l' r',by simp [FiniteSourceHistory.step_arg,b],by simp [FiniteSourceHistory.step_fn,a],?_⟩
          exact fun _ => independent (ps := [p]) (qs := [q]) (by simpa [run] using a) (by simpa [run] using b)
        case arg.fn =>
          obtain ⟨r',a,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_arg .. ▸ left)
          obtain ⟨l',b,rfl⟩ := Option.map_eq_some_iff.mp (FiniteSourceHistory.step_fn .. ▸ right)
          refine ⟨.app m l' r',by simp [FiniteSourceHistory.step_fn,b],by simp [FiniteSourceHistory.step_arg,a],?_⟩
          exact fun _ start last => (independent (ps := [q]) (qs := [p]) (by simpa [run] using b)
            (by simpa [run] using a) start last).symm

/-- Finite reordering by exchanges of adjacent enabled redexes at
    incomparable positions, anywhere in the same marked source script. -/
inductive Exchanges (s : Marked) : List Addr → List Addr → Prop
  | refl (ps) : Exchanges s ps ps
  | swap (prefixRun : run s pre = some v) (apart : Disjoint p q)
      (left : step v p = some l) (right : step v q = some r) (tail_ : List Addr) :
      Exchanges s (pre ++ p :: q :: tail_) (pre ++ q :: p :: tail_)
  | trans : Exchanges s a b → Exchanges s b c → Exchanges s a c

/-- Both failure and the complete marked result of evaluation agree, as
    does the history check for any finite set of origins. -/
theorem Exchanges.invariant (path : Exchanges s ps qs) :
    run s ps = run s qs ∧ ∀ xs, check xs s ps = check xs s qs := by
  induction path with
  | refl => exact ⟨rfl,fun _ => rfl⟩
  | trans _ _ left right => exact ⟨left.1.trans right.1,fun xs => (left.2 xs).trans (right.2 xs)⟩
  | @swap pre v p q l r reached apart left right tail_ =>
    obtain ⟨u,one,two,mid⟩ := disjoint_steps v apart left right
    refine ⟨by simp [FiniteSourceHistory.run_append,reached,run,left,right,one,two],?_⟩
    intro xs
    simp only [check_append reached]
    apply congrArg (check xs s pre && ·)
    simp only [check,left,right,one,two,Option.any_some]
    cases old : clear v xs with
    | false => rfl
    | true =>
      cases last : check xs u tail_ with
      | false => simp
      | true =>
        obtain ⟨hl,hr⟩ := mid xs old (clear_first last)
        simp [hl,hr]

theorem Exchanges.symm (path : Exchanges s ps qs) : Exchanges s qs ps := by
  induction path with
  | refl ps => exact .refl ps
  | swap reached apart left right tail_ => exact .swap reached ⟨apart.2,apart.1⟩ right left tail_
  | trans _ _ l r => exact .trans r l

/-- Move any finite sequence of independent contractions in the report's
    prefix. Its final common beta, actual successor, and four marked lists
    remain the very same objects. -/
theorem Exchanges.report (path : Exchanges (FiniteSourceHistory.initial t) pre alt)
    (win : LampingBinderCut.window g k = some w)
    (checked : check (origins w) (FiniteSourceHistory.initial t) pre = true)
    (ran : run (FiniteSourceHistory.initial t) pre = some s)
    (hit : ResidualInitialCut.read g k s = some e) :
    reports t g k (alt ++ [e.cut]) (LampingSourceTableReader.markings e.next e.rows) := by
  obtain ⟨same,checks⟩ := path.invariant
  exact ⟨w,alt,s,e,win,(checks _).symm.trans checked,same.symm.trans ran,hit,rfl,rfl⟩

/-- A report remains valid with exactly the same table when the prefix
    before its final beta is reordered. -/
theorem Exchanges.reports_iff (path : Exchanges (FiniteSourceHistory.initial t) pre alt) :
    reports t g k (pre ++ [cut]) rows ↔ reports t g k (alt ++ [cut]) rows := by
  have go {a b : List Addr} (order : Exchanges (FiniteSourceHistory.initial t) a b)
      (rd : reports t g k (a ++ [cut]) rows) : reports t g k (b ++ [cut]) rows := by
    obtain ⟨w,z,s,e,win,check_,ran,hit,trail,table⟩ := rd
    have rev := congrArg List.reverse trail
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      List.cons.injEq] at rev
    have end_ := rev.1
    have start : a = z := by simpa using congrArg List.reverse rev.2
    subst z cut rows
    exact order.report win check_ ran hit
  exact ⟨go path,go path.symm⟩

end S8S10.PortOrigin.LocalCutHistory
