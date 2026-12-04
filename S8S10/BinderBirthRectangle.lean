import S8S10.BinderSocketBirth
import S8S10.SameCopyBinding
import S8S10.FirstForkUnused

namespace S8S10.PortOrigin.BinderBirthRectangle

open Development (Mark Marked)
open BinderSocketBirth (Pins Window)
open SourceMarkWords (words code)
open FiniteSourceHistory (initial run step)
open VariablePortReference (owner)
open FanJointWitness (Cells)
open BindingChoice (select binding)
open Source (Addr)

private theorem inserted_right (m b c : Mark) : Lineage.inserted m b = Lineage.inserted m c ↔ b = c := by
  cases b; cases c; simp [Lineage.inserted]

private theorem copied_eq {m b c : Mark} (inside : ¬ MarkedScopeOrder.path c <+: MarkedScopeOrder.path m) :
    SourceCopyOwner.copiedOwner m b = Lineage.inserted m c ↔ b = c := by
  unfold SourceCopyOwner.copiedOwner
  split
  next keep =>
    constructor
    · intro eq
      rw [eq,MarkedScopeOrder.inserted] at keep
      have len := keep.length_le
      simp [MarkedScopeOrder.path,MarkedScopeOrder.pieces,code] at len
      omega
    · rintro rfl; exact (inside keep).elim
  next => exact inserted_right .. 

private theorem arm (a : Branches (List Mark)) (h : x ∈ a.get i) : x ∈ a.first ++ a.second := by
  cases i <;> simp_all [Branches.get]

private theorem inside (start : run (initial t) ps = some s) (w : Window p s cut) (row : m ∈ p.rows) :
    ¬ MarkedScopeOrder.path p.object <+: MarkedScopeOrder.path m := by
  obtain ⟨v,_,atM⟩ := w.rows _ row
  obtain ⟨q,_,atB,_⟩ := w.binder
  rw [MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable (FiniteSourceHistory.reach_of_run start))
    ((DynamicBinderPorts.under w.redex (.arg :: q)).trans atB)
    ((DynamicBinderPorts.under w.redex (.fn :: .body :: v)).trans atM)]
  simp

/-- Keep the order of each native arm. The predicate depends on the old
    variable only. Several uses on an arm yield several distinct wires. -/
def table (p : Pins) (eligible : Mark → Bool) : Cells := fun i j => some <|
  (p.uses.get i).flatMap fun m => ((p.vars.get j).filter eligible).map fun x =>
    (Lineage.inserted m x, Lineage.inserted m p.object)

def qualifies (p : Pins) (s : Marked) (x : Mark) := p.accepts x && owner s x == some p.object

private theorem expand {l : List α} {vs : List β} {f : α → β → Option γ}
    {ok : β → Bool} {out : α → β → γ}
    (law : ∀ m ∈ l, ∀ x ∈ vs, f m x = (if ok x then some (out m x) else none)) :
    l.flatMap (fun m => vs.filterMap (f m)) = l.flatMap (fun m => (vs.filter ok).map (out m)) := by
  induction l with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.flatMap_cons,ih (fun n hn => law n (.tail _ hn))]
    congr 1
    have h := law m (.head _)
    clear ih law
    induction vs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons,h x (.head _),List.filter_cons]
      cases ok x <;> simp_all

theorem factor (start : run (initial t) ps = some s) (w : Window p s cut) (fire : step s cut = some u) :
    p.after (owner u) = table p (qualifies p s) := by
  rw [BinderSocketBirth.table_eq start w fire]
  funext i j
  apply congrArg some
  apply expand
  intro m hm x hx
  obtain ⟨_,_,_,_,bound⟩ := w.cols x (arm _ hx)
  obtain ⟨b,old⟩ := Option.isSome_iff_exists.mp bound
  have test : (SourceCopyOwner.copiedOwner m b == Lineage.inserted m p.object) = (b == p.object) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,copied_eq (inside start w (arm _ hm))]
  simp only [qualifies,old,Option.map_some,Option.some_beq_some,test]

theorem occupancy (p : Pins) (ok : Mark → Bool) (i j : Bool) :
    binding (table p ok) i j ↔ (p.uses.get i ≠ [] ∧ ∃ x ∈ p.vars.get j, ok x = true) := by
  unfold binding table
  simp only [Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
  have has {l : List Mark} : l ≠ [] ↔ ∃ x, x ∈ l := by cases l <;> simp
  rw [has]
  simp only [List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨_,m,hm,x,⟨hx,h⟩,_⟩; exact ⟨⟨m,hm⟩,x,hx,h⟩
  · rintro ⟨⟨m,hm⟩,x,hx,h⟩; exact ⟨_,m,hm,x,⟨hx,h⟩,rfl⟩

/-- An inhabited diagonal forces the opposite cross cell. Missing rows or
    columns give no legal decision; they do not justify annihilation. -/
theorem selection (p : Pins) (ok : Mark → Bool) :
    select (table p ok) = some d ↔ d = false ∧
      (∀ i, p.uses.get i ≠ []) ∧ (∀ j, ∃ x ∈ p.vars.get j, ok x = true) := by
  constructor
  · intro hit
    have fits := ((BindingChoice.select_eq_some_iff ..).mp hit).2 d |>.mpr rfl
    have diag (i : Bool) := (occupancy p ok i i).mp ((fits i i).mp
      (by cases d <;> cases i <;> decide))
    have cross := (fits false true).mpr ((occupancy ..).mpr ⟨(diag false).1,(diag true).2⟩)
    exact ⟨by cases d <;> simp_all [Patch.supports_ann],fun i => (diag i).1,fun j => (diag j).2⟩
  · rintro ⟨rfl,rows,cols⟩
    exact BindingChoice.select_by_occupancy false (fun _ _ => rfl) (fun i j => by
      simp only [Patch.supports_comm,iff_true]; exact (occupancy ..).mpr ⟨rows i,cols j⟩)

/-- Universally, a successful decision on a validated source birth can only
    be COMM. No hypothesis on binder candidates, exposure completeness or NF. -/
theorem decision (rd : BinderSocketBirth.reports t g k xs w) (pick : select w = some d) : d = false := by
  obtain ⟨p,_,_,_,_,_,_,start,⟨win⟩,fire,rfl⟩ := rd
  rw [factor start win fire] at pick
  exact ((selection ..).mp pick).1

theorem consistent : SourceReportSchedules.Consistent BinderSocketBirth.reports := by
  rintro _ _ _ _ _ ⟨_,_,rd,pick⟩ ⟨_,_,rd',pick'⟩
  exact (decision rd pick).trans (decision rd' pick').symm

def lexical (p : Pins) (t : Term) (x : Mark) := p.accepts x && Source.binderAt t x.origin == some p.object.origin

/-- Only variables that can match the object's source address need the
    same trail. All other original binding addresses can be ruled out. -/
def aligned (p : Pins) (t : Term) := p.cols.all fun x => !(lexical p t x) || x.copies == p.object.copies

theorem live_of_owner (start : run (initial t) ps = some s) (edge : owner s x = some b) :
    VariableCopyBirth.Var s x := by
  obtain ⟨v,a,atX,_,lex⟩ := (VariablePortReference.owner_iff start).mp edge
  obtain ⟨_,q,rfl,lam,leaf⟩ := LexicalSubterm.binder_iff.mp lex
  exact VariableCopyBirth.var_iff.mpr ⟨_,_,atX,(LampingProjection.descend lam (.body :: q)).trans leaf⟩

theorem eligible (ct : t.Closed) (start : run (initial t) ps = some s) (w : Window p s cut)
    (same : aligned p t = true) (col : x ∈ p.cols) : qualifies p s x = lexical p t x := by
  apply Bool.eq_iff_iff.mpr
  simp only [qualifies,lexical,Bool.and_eq_true,beq_iff_eq]
  refine and_congr_right (fun accepts => ⟨FirstForkUnused.original ct start,fun lex => ?_⟩)
  have yes : lexical p t x = true := by simp [lexical,accepts,lex]
  have cp := List.all_eq_true.mp same x col
  obtain copies : x.copies = p.object.copies := by simpa [yes] using cp
  obtain ⟨q,_,atO,_⟩ := w.binder
  have seen := SourceMarkWords.word_mem ((DynamicBinderPorts.under w.redex (.arg :: q)).trans atO)
  obtain ⟨_,_,_,_,bound⟩ := w.cols _ col
  obtain ⟨_,edge⟩ := Option.isSome_iff_exists.mp bound
  have peer : SameCopyBinding.atOrigin x p.object.origin = p.object := by
    simp [SameCopyBinding.atOrigin,copies]
  rw [← peer] at seen
  exact peer ▸ SameCopyBinding.owner ct start (live_of_owner start edge) lex seen

private theorem filters {xs : List Mark} (h : ∀ x ∈ xs, f x = g x) : xs.filter f = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.filter_cons,h _ (.head _),ih (fun y hy => h y (.tail _ hy))]

/-- With native trails aligned, syntax alone computes every ordered pair in
    the report, not just its decision. No candidate trees or script search. -/
theorem exact (ct : t.Closed) (dec : BinderSocketBirth.decode t g k = some p)
    (same : aligned p t = true) (read : BinderSocketBirth.reports t g k xs w) :
    w = table p (lexical p t) := by
  obtain ⟨_,_,_,s,_,hit,_,start,⟨win⟩,fire,rfl⟩ := read
  cases Option.some.inj (hit.symm.trans dec)
  rw [factor start win fire]
  funext i j
  unfold table
  rw [filters (xs := p.vars.get j) (fun x hx => eligible ct start win same (arm _ hx))]

theorem selects_iff (ct : t.Closed) :
    SourceReportSchedules.Selects BinderSocketBirth.computed t g k d ↔ d = false ∧
      ∃ p pre cut s, BinderSocketBirth.decode t g k = some p ∧ run (initial t) pre = some s ∧
        Nonempty (Window p s cut) ∧ (∀ i, p.uses.get i ≠ []) ∧
        ∀ j, ∃ x ∈ p.vars.get j, qualifies p s x = true := by
  constructor
  · rintro ⟨_,_,rd,pick⟩
    obtain ⟨p,pre,cut,s,u,dec,_,start,⟨win⟩,fire,rfl⟩ := (BinderSocketBirth.computed_iff ct).mp rd
    rw [factor start win fire] at pick
    obtain ⟨bit,rows,cols⟩ := (selection ..).mp pick
    exact ⟨bit,p,pre,cut,s,dec,start,⟨win⟩,rows,cols⟩
  · rintro ⟨rfl,p,pre,cut,s,dec,start,⟨win⟩,rows,cols⟩
    obtain ⟨u,fire⟩ := CompiledForkBeta.step_here win.redex
    refine ⟨pre ++ [cut],p.after (owner u),(BinderSocketBirth.computed_iff ct).mpr
      ⟨p,pre,cut,s,u,dec,rfl,start,⟨win⟩,fire,rfl⟩,?_⟩
    rw [factor start win fire]
    exact (selection ..).mpr ⟨rfl,rows,cols⟩

theorem computed_consistent : SourceReportSchedules.Consistent BinderSocketBirth.computed := by
  rintro t g k l r ⟨_,_,rd,pick⟩ ⟨_,_,rd',pick'⟩
  obtain ⟨ct,_⟩ := (show BinderSocketBirth.computed .. from rd)
  exact (decision ((BinderSocketBirth.computed_iff ct).mp rd) pick).trans
    (decision ((BinderSocketBirth.computed_iff ct).mp rd') pick').symm

open SourceReportSchedules (Selects Consistent)

/-- A genuine birth whose two rows and columns have witnesses. Neither the
    source script nor the geometry is required to be unique. -/
def Full (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) : Prop :=
  ∃ p pre cut s, BinderSocketBirth.decode t g k = some p ∧ run (initial t) pre = some s ∧
    Nonempty (Window p s cut) ∧ (∀ i, p.uses.get i ≠ []) ∧
    ∀ j, ∃ x ∈ p.vars.get j, qualifies p s x = true

theorem combined_selects (ct : t.Closed) :
    Selects BinderSocketBirth.combined t g k d ↔
      Selects NativeBinderSocketRead.computed t g k d ∨ (d = false ∧ Full t g k) := by
  constructor
  · rintro ⟨xs,w,direct|born,pick⟩
    · exact Or.inl ⟨xs,w,direct,pick⟩
    · exact Or.inr ((selects_iff ct).mp ⟨xs,w,born,pick⟩)
  · rintro (⟨xs,w,direct,pick⟩|born)
    · exact ⟨xs,w,Or.inl direct,pick⟩
    · obtain ⟨xs,w,rd,pick⟩ := (selects_iff ct).mpr born
      exact ⟨xs,w,Or.inr rd,pick⟩

/-- For the two existing readers together, the mixed agreement obligation
    is exactly exclusion of a direct ANN at a full birth. -/
theorem combined_consistent_iff :
    Consistent BinderSocketBirth.combined ↔ Consistent NativeBinderSocketRead.computed ∧
      ∀ {t g k}, t.Closed → Full t g k → ¬ Selects NativeBinderSocketRead.computed t g k true := by
  have lift {t g k d} : Selects NativeBinderSocketRead.computed t g k d → Selects BinderSocketBirth.combined t g k d :=
    fun ⟨xs,w,rd,pick⟩ => ⟨xs,w,Or.inl rd,pick⟩
  constructor
  · intro con
    refine ⟨fun a b => con (lift a) (lift b),?_⟩
    intro t g k ct full ann
    exact Bool.noConfusion (con (lift ann) ((combined_selects ct).mpr (Or.inr ⟨rfl,full⟩)))
  · rintro ⟨direct,cross⟩ t g k a b l r
    have ct : t.Closed := by
      obtain ⟨_,_,rd|rd,_⟩ := l <;> exact rd.choose
    rcases (combined_selects ct).mp l with l|⟨rfl,hl⟩ <;> rcases (combined_selects ct).mp r with r|⟨rfl,hr⟩
    · exact direct l r
    · cases a <;> first | rfl | exact (cross ct hr l).elim
    · cases b <;> first | rfl | exact (cross ct hl r).elim
    · rfl

end S8S10.PortOrigin.BinderBirthRectangle
