import S8S10.SparseGroupedSource
import S8S10.OldGroupedCutAgreement

namespace S8S10.PortOrigin.SparseForkSeparation

open Development (Mark Marked)
open Source (Addr binderAt)
open GroupedLambdaSockets (Sockets Shell accepts)
open FiniteSourceHistory (run initial)
open SparseGroupedSource (CellWire wires)

/-- Two distinct uses of the same input lambda are required by the two tickets. -/
def clash (t : Term) (p n : Mark) : Bool :=
  p.copies.any fun u => n.copies.any fun v =>
    u != v && (binderAt t u).any (fun owner => binderAt t v == some owner)

/-- Every choice of tickets in these two arms contains a conflict. -/
def separated (t : Term) (k : Sockets) (i j : Bool) : Bool :=
  (k.positive.get i).all fun p => (k.negative.get j).all (clash t p)

def Compatible (t : Term) (p n : Mark) : Prop :=
  ∀ u ∈ p.copies, ∀ v ∈ n.copies, ∀ owner, binderAt t u = some owner → binderAt t v = some owner → u = v

theorem clash_iff : clash t p n = true ↔ ¬ Compatible t p n := by
  simp only [clash,List.any_eq_true,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · rintro ⟨u,hu,v,hv,ne,b,ub,vb⟩ compat
    exact ne (compat u hu v hv b ub vb)
  · classical
    intro bad
    unfold Compatible at bad
    simp only [Classical.not_forall] at bad
    obtain ⟨u,hu,v,hv,b,ub,vb,ne⟩ := bad
    exact ⟨u,hu,v,hv,ne,b,ub,vb⟩

/-- The fixed ticket pair is responsible for this particular wire at this
    snapshot. This includes the concrete shell and variable addresses. -/
def Carries (t : Term) (s : Marked) (pt nt : Mark) (w : SparseGroupedSource.Wire) : Prop :=
  ∃ p ∈ GroupedLambdaSockets.shells t s pt [], ∃ n ∈ GroupedLambdaSockets.shells t s nt [],
    w.2 = p.2.1 ∧ ∃ v, (v,w.1) ∈ LambdaSocketRows.leaves (n.1 ++ [.body]) n.2.2 ∧
      binderAt s.erase v = some p.1

theorem mem_iff : w ∈ wires t s k i j ↔
    ∃ p ∈ k.positive.get i, ∃ n ∈ k.negative.get j, Carries t s p n w := by
  cases w
  exact SparseGroupedSource.mem_wires

private theorem root_mark {sh : Shell} (at_ : RepeatedLocalHistory.subtree s sh.1 = some (.lam sh.2.1 sh.2.2)) :
    RepeatedSource.markAt s sh.1 = some sh.2.1 := by
  simpa using (DynamicBinderPorts.under at_ []).trans (show RepeatedSource.markAt (.lam sh.2.1 sh.2.2) [] = some sh.2.1 from rfl)

private theorem unique_use (ok : accepts t req actual = true) (mem : u ∈ req.copies)
    (bound : binderAt t u = some b) :
    (Source.usesOf t b).filter (fun z => z ∈ actual.copies) = [u] := by
  obtain ⟨_,atU,only⟩ := GroupedLambdaSockets.fork_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 u mem)
  cases Option.some.inj (bound.symm.trans atU)
  exact only

private theorem singleton_mono {xs ys zs : List Addr} (one : xs.filter (fun z => z ∈ ys) = [u])
    (two : xs.filter (fun z => z ∈ zs) = [v]) (incl : ys <+: zs) : u = v := by
  have hit : u ∈ xs.filter (fun z => z ∈ ys) := one ▸ List.mem_cons_self
  obtain ⟨ux,uy⟩ := List.mem_filter.mp hit
  apply List.mem_singleton.mp
  rw [← two]
  exact List.mem_filter.mpr ⟨ux,by simpa using incl.subset (of_decide_eq_true uy)⟩

/-- A common descendant places any two marked syntax occurrences in scope
    order. This applies equally to lambda bodies and application operands. -/
theorem comparable (ran : run (initial t) ps = some s)
    (pos : RepeatedSource.markAt s a = some am) (neg : RepeatedSource.markAt s b = some bm)
    (pa : accepts t pt am = true) (na : accepts t nt bm = true) (ppre : a <+: v) (npre : b <+: v) :
    Compatible t pt nt := by
  have ordered := MarkedScopeOrder.reachable (FiniteSourceHistory.reach_of_run ran)
  intro u hu x hx b ub xb
  have pu := unique_use pa hu ub
  have nx := unique_use na hx xb
  rcases List.prefix_or_prefix_of_prefix ppre npre with h | h
  · exact singleton_mono pu nx (OldGroupedCutAgreement.copies_prefix
      ((MarkedScopeOrder.prefix_iff ordered pos neg).mpr h))
  · exact (singleton_mono nx pu (OldGroupedCutAgreement.copies_prefix
      ((MarkedScopeOrder.prefix_iff ordered neg pos).mpr h))).symm

/-- Both shell addresses are prefixes of the same variable address. Their
    marked copy histories are therefore comparable. The longer history
    cannot contain two different accepted uses of the same source binder. -/
theorem compatible (ran : run (initial t) ps = some s) (actual : Carries t s pt nt w) : Compatible t pt nt := by
  obtain ⟨p,pm,n,nm,_,v,leaf,lex⟩ := actual
  obtain ⟨_,pos,pa⟩ := GroupedSocketDomain.shell_iff.mp pm
  obtain ⟨_,neg,na⟩ := GroupedSocketDomain.shell_iff.mp nm
  obtain ⟨q,_,vpath,_⟩ := (LambdaSocketGeometry.leaf_iff _).mp leaf
  obtain ⟨_,r,ownerPath,_,_⟩ := LexicalSubterm.binder_iff.mp lex
  have ppre : p.1 <+: v := ⟨.body :: r,ownerPath.symm⟩
  have npre : n.1 <+: v := ⟨.body :: q,by simpa using vpath.symm⟩
  exact comparable ran (root_mark pos) (root_mark neg) pa na ppre npre

/-- Actual sparse incidence imposes this ticket constraint on every legal
    finite source history, without assuming termination or total exposure. -/
theorem necessary (seen : CellWire t k i j w) :
    ∃ ps s, run (initial t) ps = some s ∧ ∃ p ∈ k.positive.get i, ∃ n ∈ k.negative.get j,
      Carries t s p n w ∧ Compatible t p n := by
  obtain ⟨ps,s,ran,mem⟩ := seen
  obtain ⟨p,pm,n,nm,actual⟩ := mem_iff.mp mem
  exact ⟨ps,s,ran,p,pm,n,nm,actual,compatible ran actual⟩

theorem no_wire (apart : separated t k i j = true) (w : SparseGroupedSource.Wire) : ¬ CellWire t k i j w := by
  intro seen
  obtain ⟨_,_,_,p,pm,n,nm,_,ok⟩ := necessary seen
  exact (clash_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp apart p pm) n nm)) ok

/-- The static test excludes every future or past wire. A readable cell on
    one specified script supplies the separate joint-exposure requirement. -/
theorem certified (apart : separated t k i j = true) (ran : run (initial t) ps = some s)
    (ready : (SparseGroupedSource.observe t s k i j).isSome = true) : SparseGroupedSource.CertifiedEmpty t k i j := by
  obtain ⟨ws,ok⟩ := Option.isSome_iff_exists.mp ready
  refine ⟨⟨ps,s,ran,?_⟩,no_wire apart⟩
  cases ws with
  | nil => exact ok
  | cons w rest =>
    have mem : w ∈ wires t s k i j := (SparseGroupedSource.observe_some.mp ok).2.2 ▸ List.mem_cons_self
    exact (no_wire apart w ⟨ps,s,ran,mem⟩).elim

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

theorem frozen_separated (side i j : Bool) (off : i ≠ j) :
    separated GroupedSelfLive.src (GroupedConservativeGap.sockets side) i j = true := by
  cases side <;> cases i <;> cases j <;> first | contradiction | decide +kernel

theorem repeated_separated (call i j : Bool) (off : i ≠ j) :
    separated RepeatedSource.source (GroupedSocketSingleton.lift (BinaryCopyExamples.repTickets call)) i j = true := by
  cases call <;> cases i <;> cases j <;> first | contradiction | decide +kernel

open GroupedConservativeAudit (g)
open GroupedConservativeGap (pair)

def nestedTickets : Sockets :=
  (GroupedLambdaSockets.fromKey g (pair .nested)).get (by decide +kernel)

theorem nested_decoded : GroupedLambdaSockets.fromKey g (pair .nested) = some nestedTickets :=
  (Option.some_get _).symm

theorem nested_separated (i j : Bool) (off : i ≠ j) :
    separated GroupedSelfLive.src nestedTickets i j = true := by
  cases i <;> cases j <;> first | contradiction | decide +kernel

theorem frozen_off_wire (side : Bool) (off : i ≠ j) (w : SparseGroupedSource.Wire) :
    ¬ CellWire GroupedSelfLive.src (GroupedConservativeGap.sockets side) i j w :=
  no_wire (frozen_separated side i j off) w

theorem repeated_off_wire (call : Bool) (off : i ≠ j) (w : SparseGroupedSource.Wire) :
    ¬ CellWire RepeatedSource.source (GroupedSocketSingleton.lift (BinaryCopyExamples.repTickets call)) i j w :=
  no_wire (repeated_separated call i j off) w

theorem nested_off_wire (off : i ≠ j) (w : SparseGroupedSource.Wire) :
    ¬ CellWire GroupedSelfLive.src nestedTickets i j w :=
  no_wire (nested_separated i j off) w

theorem frozen_certified (side : Bool) (off : i ≠ j) :
    SparseGroupedSource.CertifiedEmpty GroupedSelfLive.src (GroupedConservativeGap.sockets side) i j := by
  apply certified (frozen_separated side i j off) SparseGroupedSource.ran
  have size := SparseGroupedSource.size side i j
  obtain ⟨xs,ok,_⟩ := Option.map_eq_some_iff.mp size
  exact Option.isSome_iff_exists.mpr ⟨xs,ok⟩

end S8S10.PortOrigin.SparseForkSeparation
