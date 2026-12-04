import S8S10.ReturnGroupedCutWires
import S8S10.ReturnCutExposure
import S8S10.UniqueSourceUse

namespace S8S10.PortOrigin.InitialBinderCutSupport

open Source (Addr subtermAt binderAt)
open Development (Marked)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open FiniteSourceHistory (initial step)
open PropagatedSocket (Socket wires)
open CopiedSubtreeWires (Copy)
open LampingSocketAccess (sourceCut)

/-- Renaming the free indices of a subterm preserves every binder lookup
    made within that subterm, including failures. -/
theorem rename_binder (t : Term) (ρ : Nat → Nat) (v : Addr) :
    binderAt (t.rename ρ) v = binderAt t v := by
  unfold binderAt
  have stable : ∀ i : Nat, ([] : List Addr)[ρ i]? = ([] : List Addr)[i]? := by simp
  generalize ([] : Addr) = here
  generalize ([] : List Addr) = env at stable ⊢
  induction v generalizing t ρ here env with
  | nil => cases t <;> first | exact stable _ | rfl
  | cons d v ih =>
    cases t <;> cases d <;> try rfl
    case lam.body b =>
      apply ih b (Term.liftRename ρ)
      intro i
      cases i with
      | zero => rfl
      | succ i => exact stable i
    case app.fn f a => exact ih f ρ _ _ stable
    case app.arg f a => exact ih a ρ _ _ stable

private theorem image (b : Term) (σ : Nat → Term) (v : Addr) (k : Nat)
    (use : subtermAt b v = some (.var (k + v.count .body))) :
    ∃ part, subtermAt (b.substitute σ) v = some part ∧ binderAt part = binderAt (σ k) := by
  induction v generalizing b σ k with
  | nil =>
    obtain rfl : b = .var k := by simpa [subtermAt] using use
    exact ⟨_,by simp [Term.substitute,subtermAt],rfl⟩
  | cons d v ih =>
    cases b <;> cases d <;> try contradiction
    case lam.body b =>
      obtain ⟨part,sub,eq⟩ := ih b (Term.liftSubst σ) (k+1)
        (by simpa [subtermAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using use)
      exact ⟨part,sub,eq.trans (funext (rename_binder (σ k) Nat.succ))⟩
    case app.fn f a => exact ih f σ k (by simpa [subtermAt] using use)
    case app.arg f a => exact ih a σ k (by simpa [subtermAt] using use)

/-- Compare arbitrary relative addresses in the copied argument, in either
    direction. This covers invalid paths as well as variables and candidates
    whose binders lie outside the selected negative focus. -/
theorem copied_binding_iff (fire : step s cut = some u)
    (redex : subtree s cut = some (.app am (.lam lm body) arg))
    (use : subtermAt body.erase path = some (.var (path.count .body))) :
    binderAt u.erase ((cut ++ path) ++ v) = some ((cut ++ path) ++ b) ↔
      binderAt s.erase ((cut ++ [.arg]) ++ v) = some ((cut ++ [.arg]) ++ b) := by
  have born := RepeatedLocalHistory.subtree_after_step fire
  simp only [RepeatedLocalHistory.contractumAt,redex] at born
  have base : subtermAt u.erase cut = some (Development.inst body arg).erase := by
    rw [CompiledIdentityWindows.erased_subtree,born]; rfl
  let σ : Nat → Term := fun | 0 => arg.erase | i+1 => .var i
  obtain ⟨part,atUse,edge⟩ := image body.erase σ path 0 (by simpa using use)
  rw [Development.erase_inst] at base
  have inserted : subtermAt u.erase (cut ++ path) = some part :=
    (LampingProjection.descend base path).trans atUse
  have atArg : subtermAt s.erase (cut ++ [.arg]) = some arg.erase := by
    rw [CompiledIdentityWindows.erased_subtree,CompiledIdentityWindows.subtree_append,redex]
    cases arg <;> rfl
  rw [LexicalSubterm.under_iff inserted,LexicalSubterm.under_iff atArg,edge]

open CompiledForkBeta (stamp)

/-- An actual argument focus and an actual use give the relative coordinates
    of the corresponding initial copy. Both projections also give back the
    original absolute source addresses. -/
theorem first_copy (redex : subtermAt t cut = some (.app (.lam body) arg))
    (bound : binderAt t a = some (cut ++ [.fn])) (under : (cut ++ [Branch.arg]).isPrefixOf x = true)
    (valid : (subtermAt t x).isSome = true) :
    ∃ c : Copy (stamp ((cut ++ [.fn]) ++ [.body]) body) (stamp (cut ++ [.arg]) arg),
      a = cut ++ .fn :: .body :: c.use ∧ x = (cut ++ [.arg]) ++ c.object := by
  obtain ⟨part,atPart⟩ := Option.isSome_iff_exists.mp valid
  have fn : subtermAt t (cut ++ [.fn]) = some (.lam body) := LampingProjection.descend redex [.fn]
  have actual : subtermAt t (cut ++ [.arg]) = some arg := by
    rw [LampingProjection.descend redex]; cases arg <;> rfl
  obtain ⟨b,use',site,atBinder,atUse⟩ := LexicalSubterm.binder_iff.mp bound
  cases Term.lam.inj (Option.some.inj (atBinder.symm.trans fn))
  obtain ⟨tail,address⟩ := List.isPrefixOf_iff_prefix.mp under
  have atObj : subtermAt arg tail = some part := (LampingProjection.descend actual tail).symm.trans (address ▸ atPart)
  exact ⟨⟨use',tail,_,_,by simpa only [CompiledForkBeta.stamp_erase] using atUse,
    CompiledForkBeta.mark_stamp _ _ _ atUse,CompiledForkBeta.mark_stamp _ _ _ atObj⟩,by simpa using site,address.symm⟩

def Edge (t : Term) (p q : Socket) : Prop :=
  ∃ owner ∈ p.focus, ∃ x ∈ q.focus, ∃ z, x <+: z ∧ binderAt t z = some owner

def Cell (t : Term) (u : Marked) (p q : Socket) : Prop :=
  ∃ v b, (v,b) ∈ wires (initial t) u q ∧ ∃ a ∈ p.uses, ∃ o ∈ p.focus,
    SourceEventOrigins.read (initial t) u b = some [a,o]

private theorem marked_redex (redex : subtermAt t cut = some (.app (.lam body) arg)) :
    subtree (initial t) cut = some (.app ⟨cut,[]⟩ (.lam ⟨cut ++ [.fn],[]⟩
      (stamp ((cut ++ [.fn]) ++ [.body]) body)) (stamp (cut ++ [.arg]) arg)) :=
  (CompiledForkBeta.initial_subtree t cut).trans (congrArg _ redex)

private theorem valid_prefix (below : x <+: z) (valid : (subtermAt t z).isSome = true) :
    (subtermAt t x).isSome = true := by
  obtain ⟨tail,rfl⟩ := below
  induction x generalizing t with
  | nil => cases t <;> rfl
  | cons d x ih => cases t <;> cases d <;> first | exact ih valid | contradiction

/-- Binder-port occupancy factors into a common copying use and an original
    lexical edge. The negative focus can sit strictly inside the positive
    binder's body, so the binder need not belong to the negative subtree. -/
theorem cell_iff {p q : Socket} (cp : sourceCut t p = some cut) (cq : sourceCut t q = some cut)
    (fire : step (initial t) cut = some u) :
    Cell t u p q ↔ (∃ a ∈ p.uses, a ∈ q.uses) ∧ Edge t p q := by
  obtain ⟨⟨body,arg,redex⟩,_,pu,_,pf⟩ := LampingSocketAccess.cut_lexical cp
  obtain ⟨_,_,qu,_,qf⟩ := LampingSocketAccess.cut_lexical cq
  have marked := marked_redex redex
  constructor
  · rintro ⟨v,b,wire,a,pa,o,po,readOwner⟩
    obtain ⟨d,qd,x,qx,wn⟩ := ReturnGroupedCutWires.mem_singletons.mp wire
    obtain ⟨lex,atV,_⟩ := PropagatedSocket.mem_wires.mp wn
    obtain ⟨_,trail,below,_,_⟩ := LexicalSubterm.binder_iff.mp lex
    obtain ⟨_,atB,_⟩ := Option.bind_eq_some_iff.mp readOwner
    have wp : (v,b) ∈ wires (initial t) u ⟨[o],[a]⟩ := PropagatedSocket.mem_wires.mpr
      ⟨lex,atV,b,SourceMarkWords.address_mem atB,List.isPrefixOf_iff_prefix.mpr ⟨.body :: trail,below.symm⟩,
       a,List.mem_singleton_self _,o,List.mem_singleton_self _,readOwner⟩
    have vo := ReturnCutWires.focus_valid (.refl _) (.cons fire (.refl _)) rfl wp
    have vx := ReturnCutWires.focus_valid (.refl _) (.cons fire (.refl _)) rfl wn
    rw [FiniteSourceHistory.initial_erase] at vo vx
    obtain ⟨pos,rfl,rfl⟩ := first_copy redex (pu _ pa) (pf _ po) vo
    obtain ⟨neg,rfl,rfl⟩ := first_copy redex (qu _ qd) (qf _ qx) vx
    have wp' : (v,b) ∈ wires (initial t) u (pos.socket cut) := by simpa [Copy.socket] using wp
    have wn' : (v,b) ∈ wires (initial t) u (neg.socket cut) := by simpa [Copy.socket] using wn
    have same := CopiedSubtreeWires.same_use_of_wire (.refl _) fire marked pos neg
      (List.mem_filter.mpr ⟨wp',List.contains_iff_mem.mpr wn'⟩)
    have atBinder := (CopiedSubtreeWires.root_iff (.refl _) fire marked pos).mp (by simpa using readOwner)
    obtain ⟨_,_,root⟩ := (CopiedSubtreeWires.wire_iff (.refl _) fire marked neg).mp wn'
    obtain ⟨tail,where_⟩ := List.isPrefixOf_iff_prefix.mp root
    have point : binderAt u.erase ((cut ++ pos.use) ++ (neg.object ++ tail)) = some ((cut ++ pos.use) ++ pos.object) := by
      simpa only [← where_,atBinder,Copy.root,same,List.append_assoc] using lex
    have src := (copied_binding_iff fire marked pos.bound).mp point
    rw [FiniteSourceHistory.initial_erase] at src
    exact ⟨⟨_,pa,by simpa only [same] using qd⟩,_,po,_,qx,_,⟨tail,by simp [List.append_assoc]⟩,src⟩
  · rintro ⟨⟨a,pa,qa⟩,o,po,x,qx,z,⟨tail,rfl⟩,source⟩
    obtain ⟨_,scope,split,lam,leaf⟩ := LexicalSubterm.binder_iff.mp source
    have validLeaf := (LampingProjection.descend lam (.body :: scope)).trans leaf
    rw [← split] at validLeaf
    obtain ⟨pos,rfl,rfl⟩ := first_copy redex (pu _ pa) (pf _ po) (Option.isSome_iff_exists.mpr ⟨_,lam⟩)
    obtain ⟨neg,sites,rfl⟩ := first_copy redex (qu _ qa) (qf _ qx)
      (valid_prefix (List.prefix_append x tail) (Option.isSome_iff_exists.mpr ⟨_,validLeaf⟩))
    have same : pos.use = neg.use := by simpa using sites
    have lex := (copied_binding_iff (v := neg.object ++ tail) (b := pos.object) fire marked pos.bound).mpr
      (by simpa only [FiniteSourceHistory.initial_erase,List.append_assoc] using source)
    obtain ⟨_,atV⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total u lex).1
    have wn := (CopiedSubtreeWires.wire_iff (.refl _) fire marked neg).mpr
      ⟨lex,SourceMarkWords.address_mem atV,List.isPrefixOf_iff_prefix.mpr
        ⟨tail,by simp [Copy.root,same,List.append_assoc]⟩⟩
    have parents := (CopiedSubtreeWires.root_iff (.refl _) fire marked pos).mpr rfl
    refine ⟨(cut ++ pos.use) ++ (neg.object ++ tail),(cut ++ pos.use) ++ pos.object,
      ReturnGroupedCutWires.mem_singletons.mpr ⟨_,qa,_,qx,?_⟩,_,pa,_,po,?_⟩
    · simpa only [Copy.socket,sites,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using wn
    · simpa only [Copy.root,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using parents

/-- Read the input's binder uses and test whether a negative focus contains
    one of them. No syntax from the reduct is consulted. -/
def support (t : Term) (p q : Socket) : Bool :=
  p.uses.any q.uses.contains && p.focus.any fun o => q.focus.any fun x =>
    (Source.usesOf t o).any (fun z => x.isPrefixOf z)

theorem support_iff : support t p q = true ↔ (∃ a ∈ p.uses, a ∈ q.uses) ∧ Edge t p q := by
  simp only [support,Edge,Bool.and_eq_true,List.any_eq_true,List.contains_iff_mem,
    List.isPrefixOf_iff_prefix,fun o z => (UniqueSourceUse.uses t o).2 z]
  constructor
  · rintro ⟨uses,o,po,x,qx,z,lex,below⟩
    exact ⟨uses,o,po,x,qx,z,below,lex⟩
  · rintro ⟨uses,o,po,x,qx,z,below,lex⟩
    exact ⟨uses,o,po,x,qx,z,lex,below⟩

private theorem rows_cell (w : LampingBinderCut.Window) (role : w.positive = .binder) :
    BindingChoice.binding (w.rows t u) i j ↔ Cell t u (w.pins.pos.get i) (w.pins.neg.get j) := by
  rcases w with ⟨pins,role'⟩
  cases role
  let p := pins.pos.get i
  let q := pins.neg.get j
  change (some ((wires (initial t) u q).filter fun e => p.uses.any fun a => p.focus.any fun o =>
    SourceEventOrigins.read (initial t) u e.2 == some [a,o])).any (fun ws => !ws.isEmpty) = true ↔ Cell t u p q
  simp only [Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,List.mem_filter,
    List.any_eq_true,beq_iff_eq,Cell,Prod.exists]

/-- Exact support of each concrete binder row, for arbitrary focus lists
    and any successful common source cut. -/
theorem rows_iff (w : LampingBinderCut.Window) (role : w.positive = .binder)
    (common : w.pins.commonCut t = some cut) (fire : step (initial t) cut = some u) (i j : Bool) :
    BindingChoice.binding (w.rows t u) i j ↔
      (∃ a ∈ (w.pins.pos.get i).uses, a ∈ (w.pins.neg.get j).uses) ∧ Edge t (w.pins.pos.get i) (w.pins.neg.get j) :=
  (rows_cell w role).trans (cell_iff (((ReturnCutExposure.common_iff _).mp common i).1)
    (((ReturnCutExposure.common_iff _).mp common j).2) fire)

theorem support_iff_rows (w : LampingBinderCut.Window) (role : w.positive = .binder)
    (common : w.pins.commonCut t = some cut) (fire : step (initial t) cut = some u) (i j : Bool) :
    support t (w.pins.pos.get i) (w.pins.neg.get j) = true ↔ BindingChoice.binding (w.rows t u) i j :=
  support_iff.trans (rows_iff w role common fire i j).symm

/-- Run the binder selector on the input term and its four pins. -/
def select (t : Term) (left right : Bool → Socket) : Option Bool :=
  BindingChoice.select fun i j => some (if support t (left i) (right j) then [()] else [])

/-- The source-only selector returns exactly the patch selected by the
    post-step binder window, including an unresolved choice. -/
theorem select_eq (w : LampingBinderCut.Window) (role : w.positive = .binder)
    (common : w.pins.commonCut t = some cut) (fire : step (initial t) cut = some u) :
    select t w.pins.pos.get w.pins.neg.get = BindingChoice.select (w.rows t u) := by
  have bit (i j : Bool) : BindingChoice.binding (fun i j =>
      some (if support t (w.pins.pos.get i) (w.pins.neg.get j) then [()] else [])) i j ↔
      BindingChoice.binding (w.rows t u) i j := by
    rw [← support_iff_rows w role common fire]
    simp only [BindingChoice.binding,Option.any_some]
    cases support t (w.pins.pos.get i) (w.pins.neg.get j) <;> decide
  have total (i j : Bool) : (w.rows t u i j).isSome = true := by rcases w with ⟨_,_ | _⟩ <;> rfl
  apply Option.ext
  intro d
  simp only [select,BindingChoice.select_eq_some_iff,PreservesBinding,bit,Option.isSome_some,total]

end S8S10.PortOrigin.InitialBinderCutSupport
