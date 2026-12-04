import S8S10.ReturnCutWires
import S8S10.LampingSourceRealization

namespace S8S10.PortOrigin.ReturnGroupedCutWires

open Source (Addr subtermAt binderAt)
open Development (Marked)
open FiniteSourceHistory (initial step)
open PropagatedSocket (Socket wires)
open CopiedSubtreeWires (Copy)
open CompiledForkBeta (stamp)
open LampingSocketAccess (sourceCut)

def FocusOverlap (t : Term) (left right : List Addr) : Prop :=
  ∃ a ∈ left, ∃ b ∈ right, ∃ z, a <+: z ∧ b <+: z ∧ (subtermAt t z).isSome = true

private theorem ancestor_valid (under : a <+: z) (actual : (subtermAt t z).isSome = true) :
    (subtermAt t a).isSome = true := by
  obtain ⟨tail,rfl⟩ := under
  induction a generalizing t with
  | nil => cases t <;> rfl
  | cons d a ih => cases t <;> cases d <;> first | exact ih actual | contradiction

/-- Every prefix of one address is comparable with every other prefix. The
    longer focus can therefore serve as the common syntax node. -/
theorem focusOverlap_iff :
    FocusOverlap t xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys,
      (subtermAt t x).isSome = true ∧ (subtermAt t y).isSome = true ∧ (x <+: y ∨ y <+: x) := by
  constructor
  · rintro ⟨x,hx,y,hy,_,px,py,found⟩
    exact ⟨x,hx,y,hy,ancestor_valid px found,ancestor_valid py found,List.prefix_or_prefix_of_prefix px py⟩
  · rintro ⟨x,hx,y,hy,vx,vy,xy | yx⟩
    · exact ⟨x,hx,y,hy,y,xy,List.prefix_refl _,vy⟩
    · exact ⟨x,hx,y,hy,x,List.prefix_refl _,yx,vx⟩

/-- Every individual wire can select one focus and one use independently,
    even when the pin repeats addresses on either list. -/
theorem mem_singletons {pin : Socket} {w : PropagatedSocket.Wire} :
    w ∈ wires s u pin ↔ ∃ a ∈ pin.uses, ∃ x ∈ pin.focus, w ∈ wires s u ⟨[x],[a]⟩ := by
  obtain ⟨v,b⟩ := w
  constructor
  · intro mem
    obtain ⟨lex,atV,root,atRoot,below,a,ha,x,hx,parents⟩ := PropagatedSocket.mem_wires.mp mem
    exact ⟨a,ha,x,hx,PropagatedSocket.mem_wires.mpr
      ⟨lex,atV,root,atRoot,below,a,List.mem_singleton_self _,x,List.mem_singleton_self _,parents⟩⟩
  · rintro ⟨a,ha,x,hx,mem⟩
    obtain ⟨lex,atV,root,atRoot,below,a',ha',x',hx',parents⟩ := PropagatedSocket.mem_wires.mp mem
    obtain rfl : a' = a := List.mem_singleton.mp ha'
    obtain rfl : x' = x := List.mem_singleton.mp hx'
    exact PropagatedSocket.mem_wires.mpr ⟨lex,atV,root,atRoot,below,_,ha,_,hx,parents⟩

private theorem coordinates (redex : subtermAt t cut = some (.app (.lam body) arg))
    (bound : binderAt t v = some (cut ++ [.fn]))
    (under : (cut ++ [Branch.arg]).isPrefixOf obj = true) (valid : (subtermAt t obj).isSome = true) :
    ∃ c : Copy (stamp ((cut ++ [.fn]) ++ [.body]) body) (stamp (cut ++ [.arg]) arg),
      v = cut ++ .fn :: .body :: c.use ∧ obj = cut ++ .arg :: c.object := by
  obtain ⟨part,atPart⟩ := Option.isSome_iff_exists.mp valid
  have fn : subtermAt t (cut ++ [.fn]) = some (.lam body) := LampingProjection.descend redex [.fn]
  have actual : subtermAt t (cut ++ [.arg]) = some arg := by
    rw [LampingProjection.descend redex]; cases arg <;> rfl
  obtain ⟨b,use',site,atBinder,atUse⟩ := LexicalSubterm.binder_iff.mp bound
  cases Term.lam.inj (Option.some.inj (atBinder.symm.trans fn))
  obtain ⟨tail,address⟩ := List.isPrefixOf_iff_prefix.mp under
  have atObj : subtermAt arg tail = some part := (LampingProjection.descend actual tail).symm.trans (address ▸ atPart)
  exact ⟨⟨use',tail,_,_,by simpa only [CompiledForkBeta.stamp_erase] using atUse,
    CompiledForkBeta.mark_stamp _ _ _ atUse,CompiledForkBeta.mark_stamp _ _ _ atObj⟩,
    by simpa using site,by simpa using address.symm⟩

private theorem root_prefix (cut : Addr) (x y : Copy body arg) (same : x.use = y.use) :
    x.root cut <+: y.root cut ↔ cut ++ .arg :: x.object <+: cut ++ .arg :: y.object := by
  simp [Copy.root,same,List.cons_prefix_cons]

private theorem singleton_cell (closed : t.Closed) (fire : step (initial t) cut = some u)
    (redex : subtermAt t cut = some (.app (.lam body) arg))
    (ha : binderAt t a = some (cut ++ [.fn])) (hb : binderAt t b = some (cut ++ [.fn]))
    (hx : (cut ++ [Branch.arg]).isPrefixOf x = true) (hy : (cut ++ [Branch.arg]).isPrefixOf y = true) :
    (∃ w, w ∈ wires (initial t) u ⟨[x],[a]⟩ ∧ w ∈ wires (initial t) u ⟨[y],[b]⟩) ↔
      a = b ∧ (subtermAt t x).isSome = true ∧ (subtermAt t y).isSome = true ∧ (x <+: y ∨ y <+: x) := by
  have marked := (CompiledForkBeta.initial_subtree t cut).trans (congrArg _ redex)
  change RepeatedLocalHistory.subtree (initial t) cut = some (.app _ (.lam _
    (stamp ((cut ++ [.fn]) ++ [.body]) body)) (stamp (cut ++ [.arg]) arg)) at marked
  have cl := (FiniteSourceHistory.step_beta fire).scoped
    (by rwa [FiniteSourceHistory.initial_erase] : (initial t).erase.Closed)
  constructor
  · rintro ⟨⟨v,l⟩,wa,wb⟩
    have vx := ReturnCutWires.focus_valid (.refl _) (.cons fire (.refl _)) rfl wa
    have vy := ReturnCutWires.focus_valid (.refl _) (.cons fire (.refl _)) rfl wb
    rw [FiniteSourceHistory.initial_erase] at vx vy
    obtain ⟨left,rfl,rfl⟩ := coordinates redex ha hx vx
    obtain ⟨right,rfl,rfl⟩ := coordinates redex hb hy vy
    have shared := List.mem_filter.mpr ⟨wa,List.contains_iff_mem.mpr wb⟩
    have eq := CopiedSubtreeWires.same_use_of_wire (.refl _) fire marked left right shared
    obtain ⟨_,_,pr,qr⟩ := (CopiedSubtreeWires.cell_iff (.refl _) fire marked left right).mp shared
    have cmp := List.prefix_or_prefix_of_prefix (List.isPrefixOf_iff_prefix.mp pr) (List.isPrefixOf_iff_prefix.mp qr)
    exact ⟨by rw [eq],vx,vy,cmp.imp (root_prefix cut left right eq).mp (root_prefix cut right left eq.symm).mp⟩
  · rintro ⟨rfl,vx,vy,cmp⟩
    obtain ⟨left,rfl,rfl⟩ := coordinates redex hb hx vx
    obtain ⟨right,sites,rfl⟩ := coordinates redex hb hy vy
    have eq : left.use = right.use := by simpa using sites
    have liftWire (s d : Copy (stamp ((cut ++ [.fn]) ++ [.body]) body) (stamp (cut ++ [.arg]) arg))
        (pref : s.root cut <+: d.root cut) :
        ∃ w, w ∈ wires (initial t) u (s.socket cut) ∧ w ∈ wires (initial t) u (d.socket cut) := by
      obtain ⟨⟨v,l⟩,wd⟩ := ReturnCutWires.copy_inhabited cl (.refl _) fire marked d
      obtain ⟨owner,atV,below⟩ := (CopiedSubtreeWires.wire_iff (.refl _) fire marked d).mp wd
      exact ⟨(v,l),(CopiedSubtreeWires.wire_iff (.refl _) fire marked s).mpr
        ⟨owner,atV,List.isPrefixOf_iff_prefix.mpr (pref.trans (List.isPrefixOf_iff_prefix.mp below))⟩,wd⟩
    rcases cmp with xy | yx
    · obtain ⟨w,wl,wr⟩ := liftWire left right ((root_prefix cut left right eq).mpr xy)
      exact ⟨w,wl,by simpa [Copy.socket,← sites] using wr⟩
    · obtain ⟨w,wr,wl⟩ := liftWire right left ((root_prefix cut right left eq.symm).mpr yx)
      exact ⟨w,wl,by simpa [Copy.socket,← sites] using wr⟩

/-- A shared lexical wire factors into two independent source tests. The
    whole term is closed, so a common focus may contain only captured variables. -/
theorem occupied_iff {p q : Socket} (closed : t.Closed)
    (cp : sourceCut t p = some cut) (cq : sourceCut t q = some cut)
    (fire : step (initial t) cut = some u) :
    (∃ w, w ∈ (wires (initial t) u p).filter (wires (initial t) u q).contains) ↔
      (∃ a ∈ p.uses, a ∈ q.uses) ∧ FocusOverlap t p.focus q.focus := by
  obtain ⟨⟨body,arg,redex⟩,_,pu,_,pf⟩ := LampingSocketAccess.cut_lexical cp
  obtain ⟨_,_,qu,_,qf⟩ := LampingSocketAccess.cut_lexical cq
  rw [focusOverlap_iff]
  constructor
  · rintro ⟨w,both⟩
    obtain ⟨wl,wr⟩ := List.mem_filter.mp both
    obtain ⟨a,pa,x,px,wx⟩ := mem_singletons.mp wl
    obtain ⟨b,qb,y,qy,wy⟩ := mem_singletons.mp (List.contains_iff_mem.mp wr)
    obtain ⟨rfl,rest⟩ := (singleton_cell closed fire redex (pu _ pa) (qu _ qb) (pf _ px) (qf _ qy)).mp ⟨w,wx,wy⟩
    exact ⟨⟨_,pa,qb⟩,x,px,y,qy,rest⟩
  · rintro ⟨⟨a,pa,qa⟩,x,px,y,qy,rest⟩
    obtain ⟨w,wx,wy⟩ := (singleton_cell closed fire redex (pu _ pa) (qu _ qa) (pf _ px) (qf _ qy)).mpr ⟨rfl,rest⟩
    exact ⟨w,List.mem_filter.mpr ⟨mem_singletons.mpr ⟨a,pa,x,px,wx⟩,
      List.contains_iff_mem.mpr (mem_singletons.mpr ⟨a,qa,y,qy,wy⟩)⟩⟩

/-- Test the source addresses directly. This computation never enumerates
    the reduct's wires and handles nonexistent focus addresses. -/
def support (t : Term) (p q : Socket) : Bool :=
  p.uses.any q.uses.contains && p.focus.any fun a => q.focus.any fun b =>
    (subtermAt t a).isSome && (subtermAt t b).isSome && (a.isPrefixOf b || b.isPrefixOf a)

theorem support_iff :
    support t p q = true ↔ (∃ a ∈ p.uses, a ∈ q.uses) ∧ FocusOverlap t p.focus q.focus := by
  simp only [support,Bool.and_eq_true,List.any_eq_true,List.contains_iff_mem,Bool.or_eq_true,
    List.isPrefixOf_iff_prefix,focusOverlap_iff,and_assoc]

theorem support_iff_occupied {p q : Socket} (closed : t.Closed)
    (cp : sourceCut t p = some cut) (cq : sourceCut t q = some cut)
    (fire : step (initial t) cut = some u) :
    support t p q = true ↔ ∃ w, w ∈ (wires (initial t) u p).filter (wires (initial t) u q).contains :=
  support_iff.trans (occupied_iff closed cp cq fire).symm

/-- Compute the patch from the four source support bits alone. -/
def select (t : Term) (left right : Bool → Socket) : Option Bool :=
  BindingChoice.select fun i j => some (if support t (left i) (right j) then [()] else [])

/-- The full four-cell selector also agrees on an ambiguous or incompatible
    pattern, where it returns no patch. -/
theorem select_eq (closed : t.Closed) (left right : Bool → Socket)
    (cl : ∀ i, sourceCut t (left i) = some cut) (cr : ∀ j, sourceCut t (right j) = some cut)
    (fire : step (initial t) cut = some u) :
    select t left right = BindingChoice.select (fun i j =>
      some ((wires (initial t) u (left i)).filter (wires (initial t) u (right j)).contains)) := by
  have bit (i j : Bool) : BindingChoice.binding
      (fun i j => some (if support t (left i) (right j) then [()] else [])) i j ↔
      BindingChoice.binding (fun i j =>
        some ((wires (initial t) u (left i)).filter (wires (initial t) u (right j)).contains)) i j := by
    simp only [BindingChoice.binding,Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
    rw [← support_iff_occupied closed (cl i) (cr j) fire]
    cases support t (left i) (right j) <;> simp
  apply Option.ext
  intro d
  simp only [select,BindingChoice.select_eq_some_iff,PreservesBinding,bit,Option.isSome_some]

open Lamping
open LampingProjection (encode AccessBinds)
open LampingSocketAccess (Selects)

/-- One reachable upstream graph tests all pairs of pins at this cut. Its
    lexical binding observations give exactly the executable source test. -/
theorem graph_support (closed : t.Closed) (fire : step (initial t) cut = some u) :
    ∃ (g : AG.ActualNet (AG.Boundary (encode t))) (schemas : List AG.Schema),
      AG.GraphTrace (AG.ActualNet.initial (encode t)) g schemas ∧
      LampingProjection.FirstExposure (encode t) (cut.map LampingProjection.direction) g schemas ∧
      ∀ (p q : Socket), sourceCut t p = some cut → sourceCut t q = some cut →
        (support t p q = true ↔ ∃ v b, Selects p (initial t) u v ∧ Selects q (initial t) u v ∧
          AccessBinds g.net (.inl ()) v b) := by
  obtain ⟨g,schemas,exposed,path,matching⟩ := LampingProjection.realize_first closed fire
  refine ⟨g,schemas,path,exposed,?_⟩
  intro p q cp cq
  rw [support_iff_occupied closed cp cq fire]
  have side (pin : Socket) (v b : Addr) : (v,b) ∈ wires (initial t) u pin ↔
      binderAt u.erase v = some b ∧ Selects pin (initial t) u v := PropagatedSocket.mem_wires
  constructor
  · rintro ⟨⟨v,b⟩,both⟩
    obtain ⟨wl,wr⟩ := List.mem_filter.mp both
    obtain ⟨lex,left⟩ := (side p v b).mp wl
    exact ⟨v,b,left,((side q v b).mp (List.contains_iff_mem.mp wr)).2,
      (LampingProjection.accessBinds_iff _ _ matching).mpr lex⟩
  · rintro ⟨v,b,left,right,access⟩
    have lex := (LampingProjection.accessBinds_iff _ _ matching).mp access
    exact ⟨(v,b),List.mem_filter.mpr ⟨(side p v b).mpr ⟨lex,left⟩,
      List.contains_iff_mem.mpr ((side q v b).mpr ⟨lex,right⟩)⟩⟩

end S8S10.PortOrigin.ReturnGroupedCutWires
