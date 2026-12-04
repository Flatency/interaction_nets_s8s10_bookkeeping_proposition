import S8S10.CopiedNativeBinding
import S8S10.HistoryWireExample

namespace S8S10.PortOrigin.DirectHistoryAgreement

open Source (Addr binderAt)
open Development (Mark Marked)
open SourceMarkWords (words code)
open NativeBinderSocketRead (Arms available)
open FiniteSourceHistory (initial run)
open VariablePortReference (owner)
open SameCopyBinding (atOrigin)

/-- Every copy site in the flattened mark comes from within the original
    binder's scope. This includes the root binder on any copy history. -/
def enclosed (p : Addr) (x : Mark) := x.copies.all (p.isPrefixOf ·)

private theorem enclosing_path (all_ : ∀ u ∈ code m, p <+: u) :
    MarkedScopeOrder.path (⟨p,[]⟩ : Mark) <+: MarkedScopeOrder.path m := by
  obtain ⟨q,cp⟩ := m
  cases cp with
  | nil =>
    obtain ⟨r,rfl⟩ := all_ q (by simp [code])
    exact ⟨r.map some,by simp [MarkedScopeOrder.path,MarkedScopeOrder.pieces,code]⟩
  | cons a as_ =>
    obtain ⟨r,rfl⟩ := all_ a (by simp [code])
    exact ⟨r.map some ++ MarkedScopeOrder.pieces (as_ ++ [q]),by
      simp [MarkedScopeOrder.path,MarkedScopeOrder.pieces,code,List.append_assoc]⟩

private theorem enclosing_binding (h : SourceVariableHistory.History)
    (lex : binderAt t h.variable.origin = some p) (inside : enclosed p h.variable = true) :
    h.binding t = some ⟨p,[]⟩ := by
  induction h with
  | source q => exact Option.map_eq_some_iff.mpr ⟨p,lex,rfl⟩
  | copy m h ih =>
    have all_ : ∀ u ∈ code m ++ h.variable.copies, p <+: u := by
      intro u mem
      exact List.isPrefixOf_iff_prefix.mp (List.all_eq_true.mp inside u mem)
    have prev := ih lex (List.all_eq_true.mpr fun u mem =>
      List.isPrefixOf_iff_prefix.mpr (all_ u (List.mem_append_right _ mem)))
    have pref := enclosing_path fun u mem => all_ u (List.mem_append_left _ mem)
    simp [SourceVariableHistory.History.binding,prev,SourceCopyOwner.copiedOwner,pref]

/-- An enclosed variable has its original binder on every legal schedule,
    for arbitrary nesting of copied uses and without a resident-binder premise. -/
theorem enclosed_owner (ct : t.Closed) (ran : run (initial t) ps = some s)
    (live : VariableCopyBirth.Var s x) (lex : binderAt t x.origin = some p)
    (inside : enclosed p x = true) : owner s x = some ⟨p,[]⟩ := by
  obtain ⟨h,real,rfl⟩ := SourceVariableHistory.complete ran live
  obtain ⟨b,pred,edge⟩ := real.sound ct
  exact edge.trans (pred.symm.trans (enclosing_binding h lex inside))

theorem root_owner (ct : t.Closed) (ran : run (initial t) ps = some s)
    (live : VariableCopyBirth.Var s x) (lex : binderAt t x.origin = some []) :
    owner s x = some ⟨[],[]⟩ :=
  enclosed_owner ct ran live lex (List.all_eq_true.mpr fun _ _ => List.isPrefixOf_iff_prefix.mpr (by simp))

def binders (a : Arms) := a.binders.first ++ a.binders.second
def variables (a : Arms) := a.variables.first ++ a.variables.second
def names (a : Arms) := binders a ++ variables a

/-- Two different names present together have incomparable copy words
    under both the prefix and suffix relations. -/
def coexist (x y : Mark) := code x == code y ||
  !( (code x).isPrefixOf (code y) || (code y).isPrefixOf (code x) ||
     (code x).isSuffixOf (code y) || (code y).isSuffixOf (code x))

private theorem coexist_ok (ran : run (initial t) ps = some s)
    (one : code x ∈ words s) (two : code y ∈ words s) : coexist x y = true := by
  have r := FiniteSourceHistory.reach_of_run ran
  have free := SourceMarkWords.preserves r (SourceMarkWords.initial_free _)
  have sep := SourceSuffixWords.reachable r
  by_cases same : code x = code y
  · simp [coexist,same]
  · have p : ¬ code x <+: code y := fun h => same (SourceMarkWords.comparable_eq free one two h)
    have p' : ¬ code y <+: code x := fun h => same (SourceMarkWords.comparable_eq free two one h).symm
    have q : ¬ code x <:+ code y := fun h => same (sep one two h)
    have q' : ¬ code y <:+ code x := fun h => same (sep two one h).symm
    simp [coexist,same,Bool.eq_false_iff,List.isPrefixOf_iff_prefix,List.isSuffixOf_iff_suffix,p,p',q,q']

/-- Filter ordered source-copy parses using every name whose presence the
    native observation requires. A resident binder with the variable's
    whole copy trail fixes the owner, including when other parses disagree. -/
def candidates (t : Term) (a : Arms) (x : Mark) : List Mark :=
  (OrderedCopyHistories.candidates t x).filter fun b =>
    DirectSocketScope.possible t x b && (names a).all (coexist b) &&
      (binderAt t x.origin).all fun p => !(names a).contains (atOrigin x p) || b == atOrigin x p

private theorem residents (ready : available a s (owner s) = true) (inside : m ∈ names a) :
    code m ∈ words s := by
  obtain ⟨positive,negative⟩ := Bool.and_eq_true_iff.mp ready
  rcases List.mem_append.mp inside with bm | vm
  · have yes := List.all_eq_true.mp positive m bm
    change ((SourceMarkWords.address? s (code m)).bind _).any _ = true at yes
    apply SourceSuffixWords.address_mem
    cases h : SourceMarkWords.address? s (code m) <;> simp_all
  · obtain ⟨b,bound⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp negative _ vm)
    obtain ⟨_,atX,_⟩ := Option.bind_eq_some_iff.mp bound
    exact SourceSuffixWords.address_mem (Option.isSome_iff_exists.mpr ⟨_,atX⟩)

theorem member_of_resident (ct : t.Closed) (ran : run (initial t) ps = some s)
    (resident : ∀ m ∈ names a, code m ∈ words s) (edge : owner s x = some b) :
    b ∈ candidates t a x := by
  obtain ⟨_,_,_,loc,_⟩ := (VariablePortReference.owner_iff ran).mp edge
  have lexical := FirstForkUnused.original ct ran edge
  apply List.mem_filter.mpr
  refine ⟨OrderedCopyHistories.member ct ran edge,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨DirectSocketScope.necessary ct ran edge,List.all_eq_true.mpr fun _ mem =>
      coexist_ok ran (SourceMarkWords.word_mem loc) (resident _ mem)⟩,?_⟩⟩
  simp only [lexical,Option.all_some]
  by_cases live : atOrigin x b.origin ∈ names a
  · have actual := SameCopyBinding.owner ct ran (BinderBirthRectangle.live_of_owner ran edge) lexical (resident _ live)
    exact Bool.or_eq_true_iff.mpr (.inr (beq_iff_eq.mpr (Option.some.inj (edge.symm.trans actual))))
  · simp [live]

theorem member (ct : t.Closed) (ran : run (initial t) ps = some s)
    (ready : available a s (owner s) = true) (edge : owner s x = some b) :
    b ∈ candidates t a x := member_of_resident ct ran (fun _ => residents ready) edge

/-- A one-variable, one-binder query needs only two resident marks.
    No presence or agreement assumptions about other native arms enter. -/
def pair (x b : Mark) : Arms := ⟨⟨[b],[]⟩,⟨[x],[]⟩,none⟩

def pairStable (t : Term) (x b : Mark) :=
  let bs := candidates t (pair x b) x
  !bs.contains b || bs.all (· == b)

theorem pair_agrees (ct : t.Closed) (left : run (initial t) ps = some s) (right : run (initial t) qs = some u)
    (liveL : (owner s x).isSome) (liveR : (owner u x).isSome)
    (atL : code b ∈ words s) (atR : code b ∈ words u) (test : pairStable t x b = true) :
    owner s x = some b ↔ owner u x = some b := by
  have at_state {as_ : List Addr} {v} (ran : run (initial t) as_ = some v)
      (live : (owner v x).isSome) (atB : code b ∈ words v) :
      owner v x = some b ↔ b ∈ candidates t (pair x b) x := by
    obtain ⟨z,edge⟩ := Option.isSome_iff_exists.mp live
    obtain ⟨_,_,atX,_,_⟩ := (VariablePortReference.owner_iff ran).mp edge
    have present : ∀ m ∈ names (pair x b), code m ∈ words v := by
      intro m h
      rcases (show m = b ∨ m = x from by simpa [names,binders,variables,pair] using h) with rfl | rfl
      · exact atB
      · exact SourceMarkWords.word_mem atX
    refine ⟨member_of_resident ct ran present,fun mem => ?_⟩
    have all_ : (candidates t (pair x b) x).all (· == b) := by simpa [pairStable,mem] using test
    exact edge.trans (congrArg some (beq_iff_eq.mp (List.all_eq_true.mp all_ z (member_of_resident ct ran present edge))))
  exact (at_state left liveL atL).trans (at_state right liveR atR).symm

/-- Check only equality with binders actually queried on these arms.
    Several candidate owners are harmless when all of them lie outside
    the row, and a rejected variable cannot affect any cell. -/
def stable (t : Term) (a : Arms) :=
  (variables a).all fun x => !a.accepts x || (binders a).all fun b =>
    let bs := candidates t a x
    !bs.contains b || bs.all (· == b)

def table (t : Term) (a : Arms) :=
  DirectSocketScope.table a (fun x b => (candidates t a x).contains b)

theorem cell_owner (ct : t.Closed) (ran : run (initial t) ps = some s)
    (ready : available a s (owner s) = true) (ok : stable t a = true)
    (var : x ∈ variables a) (binder : b ∈ binders a) (accept : a.accepts x = true) :
    owner s x = some b ↔ b ∈ candidates t a x := by
  refine ⟨member ct ran ready,fun hb => ?_⟩
  obtain ⟨c,edge⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).2 _ var)
  have yes := List.all_eq_true.mp ok x var
  simp only [accept,Bool.not_true,Bool.false_or] at yes
  have all_ := List.all_eq_true.mp yes b binder
  simp only [List.contains_iff_mem.mpr hb,Bool.not_true,Bool.false_or] at all_
  exact edge.trans (congrArg some (beq_iff_eq.mp (List.all_eq_true.mp all_ c (member ct ran ready edge))))

theorem report (dec : NativeBinderSocketRead.decode t g k = some a) (ok : stable t a = true)
    (rd : NativeBinderSocketRead.computed t g k ps w) : w = table t a := by
  obtain ⟨ct,_,_,_,_,_⟩ := show NativeBinderSocketRead.computed t g k ps w from rd
  obtain ⟨other,s,found,ran,obs⟩ := (NativeBinderSocketRead.reports_iff ct).mp rd
  cases Option.some.inj (dec.symm.trans found)
  unfold NativeBinderSocketRead.observe at obs
  split at obs <;> try contradiction
  cases obs
  apply DirectSocketScope.table_congr (f := fun x b => owner s x == some b)
  intro b hb x hx accept
  apply Bool.eq_iff_iff.mpr
  simpa only [beq_iff_eq,List.contains_iff_mem] using cell_owner ct ran (by assumption) ok hx hb accept

theorem same_rows (dec : NativeBinderSocketRead.decode t g k = some a) (ok : stable t a = true)
    (one : NativeBinderSocketRead.computed t g k xs p) (two : NativeBinderSocketRead.computed t g k ys q) : p = q :=
  (report dec ok one).trans (report dec ok two).symm

/-- The earlier equal-trail test implies stability of every queried
    incidence. A negative candidate ruled out by original scope cannot bind. -/
theorem of_aligned (old : DirectSocketScope.aligned t a = true) : stable t a = true := by
  apply List.all_eq_true.mpr
  intro x hx
  cases acc : a.accepts x with
  | false => simp
  | true =>
    apply Bool.or_eq_true_iff.mpr ∘ Or.inr
    apply List.all_eq_true.mpr
    intro b hb
    by_cases mem : b ∈ candidates t a x
    · obtain ⟨_,test⟩ := List.mem_filter.mp mem
      have possible := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1
      have eq := List.all_eq_true.mp (List.all_eq_true.mp old b hb) x hx
      have cp : x.copies = b.copies := by simpa [acc,possible] using eq
      have lex := beq_iff_eq.mp (Bool.and_eq_true_iff.mp possible).1
      have same : atOrigin x b.origin = b := by simp [atOrigin,cp]
      have listed : b ∈ names a := List.mem_append_left _ hb
      apply Bool.or_eq_true_iff.mpr ∘ Or.inr
      apply List.all_eq_true.mpr
      intro c hc
      have force := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hc).2).2
      simpa [lex,listed,same] using force
    · simp [mem]

/-- Occupancy may be possible when some candidate belongs to the binder
    row. It is forced when all candidates of one accepted variable belong
    to the row. Owners do not have to be unique for occupancy to be fixed. -/
def may (t : Term) (a : Arms) (i j : Bool) :=
  (a.variables.get j).any fun x => a.accepts x && (candidates t a x).any (a.binders.get i).contains
def must (t : Term) (a : Arms) (i j : Bool) :=
  (a.variables.get j).any fun x => a.accepts x && (candidates t a x).all (a.binders.get i).contains

private theorem cell_of_edge {a : Arms} (hb : b ∈ a.binders.get i) (hx : x ∈ a.variables.get j)
    (accept : a.accepts x = true) (edge : owner s x = some b) :
    BindingChoice.binding (a.cells (owner s)) i j := by
  unfold BindingChoice.binding Arms.cells
  simp only [Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
  exact ⟨(x,b),List.mem_flatMap.mpr ⟨b,hb,List.mem_filterMap.mpr ⟨x,hx,by simp [accept,edge]⟩⟩⟩

theorem bounds (dec : NativeBinderSocketRead.decode t g k = some a)
    (rd : NativeBinderSocketRead.computed t g k ps w) (i j : Bool) :
    (must t a i j = true → BindingChoice.binding w i j) ∧ (BindingChoice.binding w i j → may t a i j = true) := by
  obtain ⟨ct,_,_,_,_,_⟩ := show NativeBinderSocketRead.computed t g k ps w from rd
  obtain ⟨other,s,found,ran,obs⟩ := (NativeBinderSocketRead.reports_iff ct).mp rd
  cases Option.some.inj (dec.symm.trans found)
  unfold NativeBinderSocketRead.observe at obs
  split at obs <;> try contradiction
  rename_i ready
  cases obs
  constructor
  · intro yes
    obtain ⟨x,hx,ok⟩ := List.any_eq_true.mp yes
    obtain ⟨acc,hit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨b,edge⟩ := Option.isSome_iff_exists.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).2 _ (DirectSocketScope.arm_mem hx))
    exact cell_of_edge (List.contains_iff_mem.mp (List.all_eq_true.mp hit b (member ct ran ready edge))) hx acc edge
  · intro yes
    obtain ⟨b,hb,x,hx,acc,edge⟩ := CopiedNativeBinding.occupied yes
    exact List.any_eq_true.mpr ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨acc,
      List.any_eq_true.mpr ⟨b,member ct ran ready edge,List.contains_iff_mem.mpr hb⟩⟩⟩

theorem same_support (dec : NativeBinderSocketRead.decode t g k = some a)
    (agrees : ∀ i j, may t a i j = true → must t a i j = true)
    (left : NativeBinderSocketRead.computed t g k xs l) (right : NativeBinderSocketRead.computed t g k ys r)
    (i j : Bool) : BindingChoice.binding l i j ↔ BindingChoice.binding r i j :=
  ⟨(bounds dec right i j).1 ∘ agrees i j ∘ (bounds dec left i j).2,
   (bounds dec left i j).1 ∘ agrees i j ∘ (bounds dec right i j).2⟩

/-- Two opposed direct decisions would make both off-diagonal cells
    possible and neither forced by the decoded source marks. -/
theorem conflict_requires (dec : NativeBinderSocketRead.decode t g k = some a)
    (ann : SourceReportSchedules.Selects NativeBinderSocketRead.computed t g k true)
    (comm : SourceReportSchedules.Selects NativeBinderSocketRead.computed t g k false) (i : Bool) :
    may t a i (!i) = true ∧ must t a i (!i) = false := by
  obtain ⟨_,w,left,pick⟩ := ann
  obtain ⟨_,v,right,other⟩ := comm
  have diag := (((BindingChoice.select_eq_some_iff ..).mp pick).2 true).mpr rfl i (!i)
  have full_ := (((BindingChoice.select_eq_some_iff ..).mp other).2 false).mpr rfl i (!i)
  refine ⟨(bounds dec right i (!i)).2 (full_.mp (Patch.supports_comm ..)),Bool.eq_false_iff.mpr ?_⟩
  intro both
  have bad := diag.mpr ((bounds dec left i (!i)).1 both)
  cases i <;> contradiction

theorem unique_choice (dec : NativeBinderSocketRead.decode t g k = some a)
    (certain : may t a i (!i) = false ∨ must t a i (!i) = true)
    (left : SourceReportSchedules.Selects NativeBinderSocketRead.computed t g k d)
    (right : SourceReportSchedules.Selects NativeBinderSocketRead.computed t g k e) : d = e := by
  have incompatible (ann : SourceReportSchedules.Selects NativeBinderSocketRead.computed t g k true)
      (comm : SourceReportSchedules.Selects NativeBinderSocketRead.computed t g k false) : False := by
    obtain ⟨p,q⟩ := conflict_requires dec ann comm i
    rcases certain with x | y
    · simp [p] at x
    · simp [q] at y
  cases d <;> cases e <;> first | rfl | exact (incompatible left right).elim | exact (incompatible right left).elim

namespace Example

open HistoryWireExample (term binder actual early orders)

private def arms (first : Bool) : Arms := ⟨⟨[binder false],[binder true]⟩,
  ⟨[(if first then early false else actual false).variable],
   [(if first then early true else actual true).variable]⟩,none⟩

/-- Two legal source orders expose both variables and both binders. The
    equal-trail test fails, while every queried incidence is fixed. This
    example uses raw arms and does not assert a native decoder for them. -/
theorem different_orders :
    DirectSocketScope.aligned term (arms false) = false ∧ stable term (arms false) = true ∧
    ∀ r : Bool, ∃ s, run (initial term) (orders r) = some s ∧
      (NativeBinderSocketRead.observe (arms false) s (owner s)).bind BindingChoice.select = some true := by
  refine ⟨by decide +kernel,by decide +kernel,fun r => ?_⟩
  let s := (run (initial term) (orders r)).get (by cases r <;> decide +kernel)
  exact ⟨s,(Option.some_get _).symm,by cases r <;> decide +kernel⟩

/-- Reducing beneath the argument before copying it gives a case where
    the off-diagonal tests settle the choice even though the full
    incidence test is inconclusive. The observed diagonal is populated. -/
theorem occupancy :
    stable term (arms true) = false ∧ (∀ i, may term (arms true) i (!i) = false) ∧
    ∃ s, run (initial term) [[.arg,.body],[]] = some s ∧
      (NativeBinderSocketRead.observe (arms true) s (owner s)).bind BindingChoice.select = some true := by
  let s := (run (initial term) [[.arg,.body],[]]).get (by decide +kernel)
  exact ⟨by decide +kernel,by decide +kernel,s,(Option.some_get _).symm,by decide +kernel⟩

end Example

end S8S10.PortOrigin.DirectHistoryAgreement
