import S8S10.DirectHistoryAgreement
import S8S10.OldGroupedCutAgreement

namespace S8S10.PortOrigin.CopyParseAgreement

open Development (Mark Marked)
open SourceMarkWords (code words Free)
open MarkedScopeOrder (path before)
open OrderedCopyHistories (Tree Occurs)
open FiniteSourceHistory (Reach step run initial)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open SourceCopyOwner (copiedOwner)

private theorem word_inj {a b : Mark} (h : code a = code b) : a = b := by
  obtain ⟨p,xs⟩ := a
  obtain ⟨q,ys⟩ := b
  obtain ⟨rfl,e⟩ := List.append_inj' h (by simp)
  cases List.singleton_inj.mp e
  rfl

private theorem safe_ancestor (free : Free (words s)) (atV : code v ∈ words s)
    (inside : path b <+: path v) : SurvivingMarkedWires.Safe (words s) (code b) := by
  have pref := OldGroupedCutAgreement.copies_prefix inside
  intro w hw tail nz eq
  have p : w <+: b.copies := by
    have sub : w <+: code b := eq ▸ List.prefix_append .. 
    rcases List.prefix_or_prefix_of_prefix sub (List.prefix_append b.copies [b.origin]) with yes | rev
    · exact yes
    · have size := congrArg List.length eq
      have nonzero := List.length_pos_iff.mpr nz
      simp only [code,List.length_append,List.length_singleton] at size
      exact (rev.eq_of_length_le (by omega)) ▸ List.prefix_refl _
  have bad := SourceMarkWords.comparable_eq free hw atV (p.trans (pref.trans (List.prefix_append ..)))
  have size := (p.trans pref).length_le
  rw [bad] at size
  simp [code] at size
  omega

private theorem present_before (safe : SurvivingMarkedWires.Safe (words s) w)
    (later : Reach s u) (old : w ∈ words u) : w ∈ words s := by
  obtain ⟨xs,ne,members,eq⟩ := SourceMarkWords.factors later old
  cases xs with
  | nil => contradiction
  | cons a xs =>
    cases xs with
    | nil => exact (show a = w by simpa using eq) ▸ members a (List.mem_cons_self)
    | cons b bs =>
      have nz := SourceMarkWords.words_nonempty s b (members b (.tail _ (.head _)))
      exact (safe a (members a (.head _)) (b :: bs).flatten (by simp [nz]) eq).elim

/-- An ancestor of an argument variable which is still resident at any
    later point must already enclose the function's use. An ancestor
    inside the argument would have been copied and its old word lost. -/
theorem surviving_ancestor (ran : run (initial t) ps = some s) (fire : step s cut = some z)
    (birth : VariableCopyBirth.From s cut m v) (rest : Reach z u)
    (resident : code b ∈ words u) (inside : path b <+: path v) : path b <+: path m := by
  obtain ⟨app,lam,body,arg,p,q,k,red,leaf,atM,atV,_⟩ := birth
  have v_ := (DynamicBinderPorts.under red (.arg :: q)).trans atV
  have m_ := (DynamicBinderPorts.under red (.fn :: .body :: p)).trans atM
  have reach := FiniteSourceHistory.reach_of_run ran
  have free := SourceMarkWords.preserves reach (SourceMarkWords.initial_free _)
  have safe := safe_ancestor free (SourceMarkWords.word_mem v_) inside
  have old := present_before safe (.cons fire rest) resident
  obtain ⟨a,b',ab,eq⟩ := SourceMarkWords.exists_read_of_mem old
  cases word_inj eq
  have ord := MarkedScopeOrder.reachable reach
  have below := (MarkedScopeOrder.prefix_iff ord ab v_).mp inside
  apply (MarkedScopeOrder.prefix_iff ord ab m_).mpr
  rcases List.prefix_or_prefix_of_prefix below (List.prefix_append cut (.arg :: q)) with high | ⟨d,rfl⟩
  · exact high.trans (List.prefix_append ..)
  · cases d with
    | nil => simp
    | cons branch d =>
      have h : branch = .arg := (List.cons_prefix_cons.mp (by simpa using below : branch :: d <+: .arg :: q)).1
      subst branch
      have argB : markAt arg d = some b := (DynamicBinderPorts.under red (.arg :: d)).symm.trans ab
      have born := RepeatedLocalHistory.subtree_after_step fire
      simp only [RepeatedLocalHistory.contractumAt,red] at born
      have atCopy : markAt z (cut ++ (p ++ d)) = some (Lineage.inserted m b) := by
        rw [DynamicBinderPorts.under (b := Development.inst body arg) born,Development.mark_after_inst _ _ _ _ _ leaf atM,argB]
        rfl
      have post := present_before (safe.advance fire free) rest resident
      have reach' : Reach (initial t) z := by
        apply FiniteSourceHistory.reach_of_run (ps := ps ++ [cut])
        simp [FiniteSourceHistory.run_append,ran,run,fire]
      have cp : code (Lineage.inserted m b) = code m ++ code b := by simp [Lineage.inserted,code,List.append_assoc]
      have bigger := SourceSuffixWords.reachable reach' post (SourceMarkWords.word_mem atCopy)
        (cp ▸ List.suffix_append ..)
      have sz := congrArg List.length (bigger.trans cp)
      simp [code] at sz
      omega

def protects (b : Mark) : Tree → Bool
  | .source _ => true
  | .copy l r => (!(path b).isPrefixOf (path r.name) || (path b).isPrefixOf (path l.name)) &&
      protects b l && protects b r

/-- Every copy in a variable's realized tree respects every future
    resident ancestor. The paths and containment test use marks only. -/
theorem protects_of_occurs (real : Occurs t ps s tree) (rest : Reach s u) (live : code b ∈ words u) :
    protects b tree = true := by
  induction real with
  | source => rfl
  | keep h fire _ ih => exact ih (.cons fire rest)
  | @copy _ _ L R _ _ l r fire event il ir =>
    have scope := surviving_ancestor l.spine.runs fire event rest live
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,il (.cons fire rest)⟩,ir (.cons fire rest)⟩
    by_cases encl : path b <+: path R.name
    · exact Bool.or_eq_true_iff.mpr (.inr (List.isPrefixOf_iff_prefix.mpr (scope encl)))
    · simp [Bool.eq_false_iff.mpr (fun h => encl (List.isPrefixOf_iff_prefix.mp h))]

/-- Check the left subtree against the actual binder predicted by the
    right subtree, recursively at every copy. -/
def admissible (t : Term) : Tree → Bool
  | .source _ => true
  | .copy l r => (r.history.binding t).any (fun b => protects b l) && admissible t l && admissible t r

theorem admitted (ct : t.Closed) (real : Occurs t ps s tree) : admissible t tree = true := by
  induction real with
  | source => rfl
  | keep _ _ _ ih => exact ih
  | copy l r _ _ il ir =>
    obtain ⟨b,pred,edge⟩ := r.spine.sound ct
    obtain ⟨_,_,_,atB,_⟩ := (VariablePortReference.owner_iff r.spine.runs).mp edge
    simp [admissible,pred,protects_of_occurs l (.refl _) (SourceMarkWords.word_mem atB),il,ir]

def candidates (t : Term) (x : Mark) := ((OrderedCopyHistories.trees x.copies.length x).filter (admissible t)).filterMap
  (fun a => a.history.binding t)

theorem candidate (ct : t.Closed) (ran : run (initial t) ps = some s) (edge : VariablePortReference.owner s x = some b) :
    b ∈ candidates t x := by
  obtain ⟨a,inside,real,pred⟩ := (OrderedCopyHistories.exact_owner ct ran).mp edge
  exact List.mem_filterMap.mpr ⟨a,List.mem_filter.mpr ⟨inside,admitted ct real⟩,pred⟩

theorem early_candidates (i : Bool) :
    candidates HistoryWireExample.term (HistoryWireExample.early i).variable = [HistoryWireExample.binder i] := by
  cases i <;> decide +kernel

private theorem interval {h a b c : MarkedScopeOrder.Path}
    (lt : before a b = true) (gt : before b c = true) (one : h <+: a) (two : h <+: c) : h <+: b := by
  induction h generalizing a b c with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l,rfl⟩ := one
    obtain ⟨r,rfl⟩ := two
    cases b with
    | nil => contradiction
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        exact List.cons_prefix_cons.mpr ⟨rfl,ih (by simpa [before] using lt) (by simpa [before] using gt)
          (List.prefix_append ..) (List.prefix_append ..)⟩
      · simp [before,eq,Ne.symm eq] at lt gt
        simp_all

private theorem apart {a b : MarkedScopeOrder.Path} (lt : before a b = true) : ¬ a <+: b ∧ ¬ b <+: a := by
  induction a generalizing b with
  | nil => contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        simpa using ih (by simpa [before] using lt)
      · simp [eq,Ne.symm eq]

private theorem append_marks (u v x : Mark) :
    Lineage.inserted (Lineage.inserted u v) x = Lineage.inserted u (Lineage.inserted v x) := by
  simp [Lineage.inserted,List.append_assoc]

/-- Right association preserves the lexical owner of a realized left
    association whenever the middle mark precedes the last mark. This
    covers in particular any realized alternative right association. -/
theorem rotate (ct : t.Closed) (left : Occurs t ps s (.copy l m))
    (right : Occurs t ps s r) (order : before (path m.name) (path r.name) = true) :
    (Tree.copy (.copy l m) r).history.binding t = (Tree.copy l (.copy m r)).history.binding t := by
  obtain ⟨b,val,wire⟩ := right.spine.sound ct
  rw [OrderedCopyHistories.history_name] at wire
  obtain ⟨_,_,_,atB,_⟩ := (VariablePortReference.owner_iff right.spine.runs).mp wire
  have guard_ := protects_of_occurs left (.refl _) (SourceMarkWords.word_mem atB)
  have ab := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp left.order).1).1
  change before (path l.name) (path m.name) = true at ab
  have br := DirectSocketScope.ancestor right.spine.runs wire
  have lm : ¬ path l.name <+: path r.name := fun h => (apart ab).1 (interval ab order (List.prefix_refl _) h)
  have cm : path b <+: path m.name ↔ path b <+: path l.name := by
    refine ⟨fun incl => ?_,fun incl => interval ab order incl br⟩
    exact List.isPrefixOf_iff_prefix.mp (by
      simpa [protects,List.isPrefixOf_iff_prefix.mpr incl] using
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard_).1).1)
  have big : path b <+: path (Lineage.inserted l.name m.name) ↔ path b <+: path l.name := by
    rw [MarkedScopeOrder.inserted]
    refine ⟨fun incl => ?_,fun incl => incl.trans (List.prefix_append ..)⟩
    rcases List.prefix_or_prefix_of_prefix incl (List.prefix_append (path l.name) (path m.name)) with yes | no
    · exact yes
    · exact (lm (no.trans br)).elim
  have far : ¬ path (Lineage.inserted m.name b) <+: path l.name := by
    rw [MarkedScopeOrder.inserted]
    exact fun h => (apart ab).2 ((List.prefix_append ..).trans h)
  by_cases within : path b <+: path l.name
  · simp [Tree.history,Tree.name,SourceVariableHistory.History.binding,val,copiedOwner,within,cm.mpr within,big.mpr within]
  · simp [Tree.history,Tree.name,SourceVariableHistory.History.binding,val,copiedOwner,
      (mt cm.mp within),(mt big.mp within),far,append_marks]

private theorem children (real : Occurs t ps s a) (eq : a = .copy l r) :
    ∃ qs u, Occurs t qs u l ∧ Occurs t qs u r := by
  induction real with
  | source => contradiction
  | keep _ _ _ ih => exact ih eq
  | copy one two _ _ _ _ => cases eq; exact ⟨_,_,one,two⟩

/-- Different source scripts need only realize the two bracketings.
    The order required by the rotation is then forced by the right tree. -/
theorem rotation_binding (ct : t.Closed) (one : Occurs t ps s (.copy (.copy l m) r))
    (two : Occurs t qs u (.copy l (.copy m r))) :
    (Tree.copy (.copy l m) r).history.binding t = (Tree.copy l (.copy m r)).history.binding t := by
  obtain ⟨_,_,lft,rgt⟩ := children one rfl
  have ord := (Bool.and_eq_true_iff.mp two.order).2
  exact rotate ct lft rgt (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ord).1).1

private theorem actual {a : Tree} (ct : t.Closed) (real : Occurs t ps s a) :
    VariablePortReference.owner s a.name = a.history.binding t := by
  obtain ⟨_,bind,edge⟩ := real.spine.sound ct
  simpa only [OrderedCopyHistories.history_name] using edge.trans bind.symm

theorem rotation_owner (ct : t.Closed) (one : Occurs t ps s (.copy (.copy l m) r))
    (two : Occurs t qs u (.copy l (.copy m r))) :
    VariablePortReference.owner s (Tree.copy (.copy l m) r).name =
      VariablePortReference.owner u (Tree.copy (.copy l m) r).name := by
  have eq : (Tree.copy (.copy l m) r).name = (Tree.copy l (.copy m r)).name := append_marks ..
  exact (actual ct one).trans ((rotation_binding ct one two).trans ((actual ct two).symm.trans (congrArg _ eq.symm)))

private inductive Short : Tree → Prop where
  | atom : Short (.source p)
  | one : Short (.copy (.source p) (.source q))
  | left : Short (.copy (.copy (.source p) (.source q)) (.source r))
  | right : Short (.copy (.source p) (.copy (.source q) (.source r)))

private theorem short {a : Tree} (size : a.name.copies.length ≤ 2) : Short a := by
  match a with
  | .source _ => exact .atom
  | .copy (.source _) (.source _) => exact .one
  | .copy (.copy (.source _) (.source _)) (.source _) => exact .left
  | .copy (.source _) (.copy (.source _) (.source _)) => exact .right
  | .copy (.copy _ _) (.copy _ _) | .copy (.copy (.copy _ _) _) _ |
    .copy (.copy _ (.copy _ _)) _ | .copy _ (.copy (.copy _ _) _) | .copy _ (.copy _ (.copy _ _)) =>
    simp [Tree.name,Lineage.inserted] at size
    omega

private theorem short_binding (ct : t.Closed) (one : Occurs t ps s a) (two : Occurs t qs u b)
    (small : Short a) (tiny : Short b) (same : a.name = b.name) :
    a.history.binding t = b.history.binding t := by
  cases small <;> cases tiny <;> simp [Tree.name,Lineage.inserted] at same
  all_goals try (rcases same with ⟨_,_,_⟩)
  all_goals try (rcases same with ⟨_,_⟩)
  all_goals subst_vars
  all_goals first | rfl | exact rotation_binding ct one two | exact (rotation_binding ct two one).symm

/-- For all closed input terms, two genuine observations of the same
    variable with at most two copy addresses have the same exact owner.
    The two runs can be arbitrarily long, with no common checkpoint. -/
theorem short_owner (ct : t.Closed) (one : run (initial t) ps = some s) (two : run (initial t) qs = some u)
    (atL : VariableCopyBirth.Var s x) (atR : VariableCopyBirth.Var u x) (size : x.copies.length ≤ 2) :
    VariablePortReference.owner s x = VariablePortReference.owner u x := by
  obtain ⟨a,left,rfl⟩ := OrderedCopyHistories.realization one atL
  obtain ⟨b,right,eq⟩ := OrderedCopyHistories.realization two atR
  exact (actual ct left).trans ((short_binding ct left right (short size) (short (eq ▸ size)) eq.symm).trans
    ((actual ct right).symm.trans (congrArg _ eq)))

/-- Beyond two copy addresses use all surviving candidate owners. Several
    candidates are compatible with agreement on a particular requested binder. -/
def settled (t : Term) (x b : Mark) :=
  decide (x.copies.length ≤ 2) || !(candidates t x).contains b || (candidates t x).all (· == b)

theorem incidence (ct : t.Closed) (one : run (initial t) ps = some s) (two : run (initial t) qs = some u)
    (atL : (VariablePortReference.owner s x).isSome) (atR : (VariablePortReference.owner u x).isSome)
    (ok : settled t x b = true) :
    VariablePortReference.owner s x = some b ↔ VariablePortReference.owner u x = some b := by
  obtain ⟨l,le⟩ := Option.isSome_iff_exists.mp atL
  obtain ⟨r,re⟩ := Option.isSome_iff_exists.mp atR
  by_cases sz : x.copies.length ≤ 2
  · rw [short_owner ct one two (BinderBirthRectangle.live_of_owner one le) (BinderBirthRectangle.live_of_owner two re) sz]
  · by_cases member : b ∈ candidates t x
    · have all_ : (candidates t x).all (· == b) := by simpa [settled,sz,member] using ok
      have L := beq_iff_eq.mp (List.all_eq_true.mp all_ l (candidate ct one le))
      have R := beq_iff_eq.mp (List.all_eq_true.mp all_ r (candidate ct two re))
      simp [le,re,L,R]
    · exact ⟨fun e => (member (candidate ct one e)).elim,fun e => (member (candidate ct two e)).elim⟩

def settledArms (t : Term) (a : NativeBinderSocketRead.Arms) :=
  (a.variables.first ++ a.variables.second).all fun x => !a.accepts x ||
    (a.binders.first ++ a.binders.second).all (settled t x)

theorem short_arms (a : NativeBinderSocketRead.Arms)
    (short_ : ∀ x ∈ a.variables.first ++ a.variables.second, a.accepts x = true → x.copies.length ≤ 2) :
    settledArms t a = true := by
  apply List.all_eq_true.mpr
  intro x mem
  cases acc : a.accepts x with
  | false => simp
  | true => simp [settled,short_ x mem acc]

/-- The old direct reader has identical ordered tables on independent
    scripts once every accepted variable has at most two copy sites, or
    the longer parses agree on each tested binder. -/
theorem same_rows (dec : NativeBinderSocketRead.decode t g k = some a) (ok : settledArms t a = true)
    (one : NativeBinderSocketRead.computed t g k ps w) (two : NativeBinderSocketRead.computed t g k qs v) : w = v := by
  obtain ⟨ct,_,_,_,_,_⟩ := show NativeBinderSocketRead.computed t g k ps w from one
  obtain ⟨_,s,eq,ran,l⟩ := (NativeBinderSocketRead.reports_iff ct).mp one
  obtain ⟨_,u,eq',ran',r⟩ := (NativeBinderSocketRead.reports_iff ct).mp two
  cases Option.some.inj (eq.symm.trans dec)
  cases Option.some.inj (eq'.symm.trans dec)
  unfold NativeBinderSocketRead.observe at l r
  split at l <;> try contradiction
  rename_i left
  split at r <;> try contradiction
  rename_i right
  cases l
  cases r
  apply DirectSocketScope.table_congr (f := fun x b => VariablePortReference.owner s x == some b)
  intro b hb x hx accept
  have check := List.all_eq_true.mp ok x hx
  simp only [accept,Bool.not_true,Bool.false_or] at check
  have both := incidence ct ran ran' (List.all_eq_true.mp (Bool.and_eq_true_iff.mp left).2 x hx)
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp right).2 x hx) (List.all_eq_true.mp check b hb)
  exact Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using both)

def Conflict (t : Term) (x : Mark) : Prop :=
  ∃ ps qs s u, run (initial t) ps = some s ∧ run (initial t) qs = some u ∧
    VariableCopyBirth.Var s x ∧ VariableCopyBirth.Var u x ∧
    VariablePortReference.owner s x ≠ VariablePortReference.owner u x

private theorem root_split {l r m n : Tree}
    (same : (Tree.copy l r).name = (Tree.copy m n).name)
    (len : l.name.copies.length = m.name.copies.length) : l.name = m.name ∧ r.name = n.name := by
  have eq := congrArg code same
  have words_ : code l.name ++ code r.name = code m.name ++ code n.name := by
    simpa [Tree.name,Lineage.inserted,code,List.append_assoc] using eq
  have whole := congrArg List.length words_
  simp only [List.length_append,code,List.length_singleton] at whole
  obtain ⟨head,tail⟩ := List.append_inj' words_ (by simp [code]; omega)
  exact ⟨word_inj head,word_inj tail⟩

private theorem copy_of_nonempty (a : Tree) (more : a.name.copies ≠ []) :
    ∃ l r, a = .copy l r := by cases a with
  | source => exact (more rfl).elim
  | copy l r => exact ⟨l,r,rfl⟩

/-- Any disagreement, however long the scripts, entails one with at
    least three copy addresses and genuinely different outer split
    positions. Matching outer split positions reduce it to a shorter
    disagreement already visible before both corresponding births. -/
theorem conflict_reduction (ct : t.Closed) (bad : Conflict t x) :
    ∃ y, y.copies.length ≤ x.copies.length ∧ 3 ≤ y.copies.length ∧
      ∃ ps qs s u l r m n, Occurs t ps s (.copy l r) ∧ Occurs t qs u (.copy m n) ∧
        (Tree.copy l r).name = y ∧ (Tree.copy m n).name = y ∧ l.name.copies.length ≠ m.name.copies.length ∧
        VariablePortReference.owner s y ≠ VariablePortReference.owner u y := by
  generalize sz : x.copies.length = k at *
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    obtain ⟨ps,qs,s,u,left,right,liveL,liveR,diff⟩ := bad
    have lb : 3 ≤ k := by
      by_cases fail : x.copies.length ≤ 2
      · exact (diff (short_owner ct left right liveL liveR fail)).elim
      · omega
    obtain ⟨a,ea,an⟩ := OrderedCopyHistories.realization left liveL
    obtain ⟨b,eb,bn⟩ := OrderedCopyHistories.realization right liveR
    obtain ⟨l,r,rfl⟩ := copy_of_nonempty a (fun emp => by simp_all; omega)
    obtain ⟨m,n,rfl⟩ := copy_of_nonempty b (fun emp => by simp_all; omega)
    by_cases equal : l.name.copies.length = m.name.copies.length
    · obtain ⟨hm,hn⟩ := root_split (an.trans bn.symm) equal
      obtain ⟨lp,ls,ol,or_⟩ := children ea rfl
      obtain ⟨rp,rs,om,on_⟩ := children eb rfl
      have sub : r.name.copies.length < k := by
        rw [← sz,← an]
        simp [Tree.name,Lineage.inserted]
        omega
      have prior : Conflict t r.name := by
        have here {a : Tree} {t s ps} (ct : t.Closed) (real : Occurs t ps s a) : VariableCopyBirth.Var s a.name := by
          obtain ⟨_,_,edge⟩ := real.spine.sound ct
          exact BinderBirthRectangle.live_of_owner real.spine.runs (OrderedCopyHistories.history_name _ ▸ edge)
        refine ⟨lp,rp,ls,rs,or_.spine.runs,on_.spine.runs,here ct or_,hn ▸ here ct on_,fun eq => diff ?_⟩
        have predicted : r.history.binding t = n.history.binding t := (actual ct or_).symm.trans
          (eq.trans ((congrArg _ hn).trans (actual ct on_)))
        rw [← an,actual ct ea,an,← bn,actual ct eb]
        simp [Tree.history,SourceVariableHistory.History.binding,hm,predicted]
      obtain ⟨y,sy,all_⟩ := ih _ sub prior rfl
      exact ⟨y,by omega,all_⟩
    · exact ⟨x,by omega,by omega,ps,qs,s,u,l,r,m,n,ea,eb,an,bn,equal,diff⟩

end S8S10.PortOrigin.CopyParseAgreement
