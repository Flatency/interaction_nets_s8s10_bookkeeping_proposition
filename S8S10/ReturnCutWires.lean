import S8S10.GroupedSubtreeWires
import S8S10.LampingSocketAccess
import S8S10.SourceVariableHistory

namespace S8S10.PortOrigin.ReturnCutWires

open Source (Addr subtermAt binderAt)
open Development (Marked)
open FiniteSourceHistory (initial step)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open PropagatedSocket (Socket wires)
open CopiedSubtreeWires (Copy)
open CompiledForkBeta (stamp)
open LampingSocketAccess (sourceCut)

private theorem mark_domain (s : Marked) (p : Addr) :
    (markAt s p).isSome = (subtermAt s.erase p).isSome := by
  induction p generalizing s with
  | nil => cases s <;> rfl
  | cons d p ih => cases s <;> cases d <;> first | exact ih _ | rfl

private theorem leaf_below (s : Term) : ∃ (p : Addr) (k : Nat), subtermAt s p = some (.var k) := by
  induction s with
  | var k => exact ⟨[],k,rfl⟩
  | lam _ ih => obtain ⟨p,k,leaf⟩ := ih; exact ⟨.body :: p,k,leaf⟩
  | app _ _ ih _ => obtain ⟨p,k,leaf⟩ := ih; exact ⟨.fn :: p,k,leaf⟩

/-- Every copied focus contains a bound variable after a closed step.
    The binder can be outside the focus and outside the copied argument. -/
theorem copy_inhabited (closed : u.erase.Closed)
    (reachable : FiniteSourceHistory.Reach (initial t) s) (fire : step s cut = some u)
    (redex : subtree s cut = some (.app am (.lam lm body) arg)) (c : Copy body arg) :
    ∃ w, w ∈ wires s u (c.socket cut) := by
  obtain ⟨m,root,_⟩ := Option.bind_eq_some_iff.mp
    ((CopiedSubtreeWires.root_iff reachable fire redex c).mpr rfl)
  obtain ⟨part,atPart⟩ := Option.isSome_iff_exists.mp
    ((mark_domain u _).symm ▸ Option.isSome_iff_exists.mpr ⟨m,root⟩ :
      (subtermAt u.erase (c.root cut)).isSome)
  obtain ⟨suffix_,k,leaf⟩ := leaf_below part
  have atVar := (LampingProjection.descend atPart suffix_).trans leaf
  obtain ⟨_,hasBinder,_⟩ := SourceVariableHistory.Realized.sound closed (.source atVar)
  obtain ⟨b,bound,_⟩ := Option.map_eq_some_iff.mp hasBinder
  obtain ⟨_,pv⟩ := Option.isSome_iff_exists.mp
    ((mark_domain u _).symm ▸ Option.isSome_iff_exists.mpr ⟨_,atVar⟩ :
      (markAt u (c.root cut ++ suffix_)).isSome)
  exact ⟨(_,b),(CopiedSubtreeWires.wire_iff reachable fire redex c).mpr
    ⟨bound,SourceMarkWords.address_mem pv,List.isPrefixOf_iff_prefix.mpr ⟨suffix_,rfl⟩⟩⟩

private theorem single_copy (redex : subtermAt t cut = some (.app (.lam body) arg))
    (bound : binderAt t v = some (cut ++ [.fn]))
    (under : (cut ++ [Branch.arg]).isPrefixOf obj = true) (valid : subtermAt t obj = some part) :
    ∃ c : Copy (stamp ((cut ++ [.fn]) ++ [.body]) body) (stamp (cut ++ [.arg]) arg),
      c.socket cut = ⟨[obj],[v]⟩ := by
  have fn : subtermAt t (cut ++ [.fn]) = some (.lam body) := LampingProjection.descend redex [.fn]
  have actual : subtermAt t (cut ++ [.arg]) = some arg := by
    rw [LampingProjection.descend redex]; cases arg <;> rfl
  obtain ⟨b,use',split,atBinder,atUse⟩ := LexicalSubterm.binder_iff.mp bound
  cases Term.lam.inj (Option.some.inj (atBinder.symm.trans fn))
  obtain ⟨tail,where_⟩ := List.isPrefixOf_iff_prefix.mp under
  have inside : subtermAt arg tail = some part := (LampingProjection.descend actual tail).symm.trans (where_ ▸ valid)
  refine ⟨⟨use',tail,_,_,by simpa only [CompiledForkBeta.stamp_erase] using atUse,
    CompiledForkBeta.mark_stamp _ _ _ atUse,CompiledForkBeta.mark_stamp _ _ _ inside⟩,?_⟩
  simp [Copy.socket,← where_,split,List.append_assoc]

/-- For two groups selecting the same source occurrence at one initial cut,
    a lexical wire is shared precisely when their use lists overlap. -/
theorem occupied_iff {p q : Socket} (closed : t.Closed)
    (fp : p.focus = [obj]) (fq : q.focus = [obj])
    (cp : sourceCut t p = some cut) (cq : sourceCut t q = some cut)
    (fire : step (initial t) cut = some u) (valid : subtermAt t obj = some part) :
    (∃ w, w ∈ (wires (initial t) u p).filter (wires (initial t) u q).contains) ↔
      ∃ a ∈ p.uses, a ∈ q.uses := by
  obtain ⟨⟨body,arg,redex⟩,_,hp,_,pref⟩ := LampingSocketAccess.cut_lexical cp
  obtain ⟨_,_,hq,_,_⟩ := LampingSocketAccess.cut_lexical cq
  have marked := (CompiledForkBeta.initial_subtree t cut).trans (congrArg _ redex)
  change subtree (initial t) cut = some (.app _ (.lam _ (stamp ((cut ++ [.fn]) ++ [.body]) body))
    (stamp (cut ++ [.arg]) arg)) at marked
  have under := pref obj (fp ▸ List.mem_singleton_self _)
  have split (pin : Socket) (focus : pin.focus = [obj]) (w) :
      w ∈ wires (initial t) u pin ↔ ∃ a ∈ pin.uses, w ∈ wires (initial t) u ⟨[obj],[a]⟩ := by
    simpa only [← focus] using (GroupedSubtreeWires.mem_split (before := initial t) (after_ := u) pin.focus pin.uses w)
  constructor
  · rintro ⟨⟨v,l⟩,both⟩
    obtain ⟨left,right⟩ := List.mem_filter.mp both
    obtain ⟨a,pa,wa⟩ := (split p fp _).mp left
    obtain ⟨b,qb,wb⟩ := (split q fq _).mp (List.contains_iff_mem.mp right)
    obtain ⟨x,hx⟩ := single_copy redex (hp a pa) under valid
    obtain ⟨y,hy⟩ := single_copy redex (hq b qb) under valid
    rw [← hx] at wa
    rw [← hy] at wb
    have eq := CopiedSubtreeWires.same_use_of_wire (.refl _) fire marked x y
      (List.mem_filter.mpr ⟨wa,List.contains_iff_mem.mpr wb⟩)
    have ab : a = b := by
      have xa := congrArg Socket.uses hx
      have yb := congrArg Socket.uses hy
      simp only [Copy.socket,List.cons.injEq,and_true] at xa yb
      exact xa.symm.trans ((congrArg (fun z => cut ++ .fn :: .body :: z) eq).trans yb)
    exact ⟨a,pa,ab ▸ qb⟩
  · rintro ⟨a,pa,qa⟩
    obtain ⟨x,hx⟩ := single_copy redex (hp a pa) under valid
    have cl := (FiniteSourceHistory.step_beta fire).scoped
      (by rwa [FiniteSourceHistory.initial_erase] : (initial t).erase.Closed)
    obtain ⟨w,hw⟩ := copy_inhabited cl (.refl _) fire marked x
    rw [hx] at hw
    exact ⟨w,List.mem_filter.mpr ⟨(split p fp w).mpr ⟨a,pa,hw⟩,
      List.contains_iff_mem.mpr ((split q fq w).mpr ⟨a,qa,hw⟩)⟩⟩

/-- Reading a wire certifies that its singleton focus really occurred in the
    earlier syntax. This uses only the decoded parents of the wire's root. -/
theorem focus_valid {pin : Socket} (reachable : FiniteSourceHistory.Reach (initial t) s)
    (later : FiniteSourceHistory.Reach s u) (onlyFocus : pin.focus = [obj])
    (wire : (v,l) ∈ wires s u pin) : (subtermAt s.erase obj).isSome = true := by
  obtain ⟨_,_,_,_,_,a,_,o,ho,seen⟩ := PropagatedSocket.mem_wires.mp wire
  obtain rfl : o = obj := List.mem_singleton.mp (onlyFocus ▸ ho)
  obtain ⟨_,atRoot,parents⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,sites,_,_,_,result,old⟩ := SourceMarkWords.total reachable later atRoot
  obtain rfl : sites = [a,o] := Option.some.inj (result.symm.trans parents)
  rw [← mark_domain]
  cases h : markAt s o with
  | some => rfl
  | none =>
    cases ha : markAt s a <;>
      simp [SourceMarkWords.wordsAt,List.mapM_cons,h,ha] at old

/-- Without assuming a valid focus, its existence is precisely the extra
    condition needed alongside overlap of the use lists. -/
theorem occupied_iff_valid {p q : Socket} (closed : t.Closed)
    (fp : p.focus = [obj]) (fq : q.focus = [obj])
    (cp : sourceCut t p = some cut) (cq : sourceCut t q = some cut)
    (fire : step (initial t) cut = some u) :
    (∃ w, w ∈ (wires (initial t) u p).filter (wires (initial t) u q).contains) ↔
      (subtermAt t obj).isSome = true ∧ ∃ a ∈ p.uses, a ∈ q.uses := by
  constructor
  · intro found
    obtain ⟨⟨v,l⟩,both⟩ := found
    have actual := focus_valid (.refl _) (.cons fire (.refl _)) fp (List.mem_filter.mp both).1
    rw [FiniteSourceHistory.initial_erase] at actual
    obtain ⟨_,valid⟩ := Option.isSome_iff_exists.mp actual
    exact ⟨actual,(occupied_iff closed fp fq cp cq fire valid).mp ⟨_,both⟩⟩
  · rintro ⟨actual,shared⟩
    obtain ⟨_,valid⟩ := Option.isSome_iff_exists.mp actual
    exact (occupied_iff closed fp fq cp cq fire valid).mpr shared

/-- In the closed redex I I, an address extending the argument's variable
    passes the prefix check for the cut, yet even two identical pins have no
    wires. -/
theorem prefix_only_counterexample :
    ∃ (t : Term) (p : Socket) (cut obj : Addr) (u : Marked),
      t.Closed ∧ p.focus = [obj] ∧ sourceCut t p = some cut ∧
      step (initial t) cut = some u ∧ subtermAt t obj = none ∧
      (∃ a ∈ p.uses, a ∈ p.uses) ∧ (wires (initial t) u p).filter (wires (initial t) u p).contains = [] := by
  let t := Term.app Source.idTerm Source.idTerm
  let obj : Addr := [.arg,.body,.body]
  let p : Socket := ⟨[obj],[[.fn,.body]]⟩
  exact ⟨t,p,[],obj,_,⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,rfl,rfl,rfl,rfl,
    ⟨_,List.mem_singleton_self _,List.mem_singleton_self _⟩,rfl⟩

end S8S10.PortOrigin.ReturnCutWires
