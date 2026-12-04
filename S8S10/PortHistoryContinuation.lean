import S8S10.PortHistoryMeaning
import S8S10.UniqueSourceUse

namespace S8S10.PortOrigin.PortHistoryContinuation

open Source (Addr binderAt usesOf)
open Development (Mark Marked)
open GroupedLambdaSockets (accepts fork)
open FiniteSourceHistory (initial run reach_of_run)
open RepeatedSource (markAt)
open PortHistory (Window History Wire sourceRead)
open PortHistoryDecoder (window current Reads)
open GroupedSocketBirth (axis)
open GroupedResidualPins (OriginalFork)
open SourceMarkWords (code)
open CheckpointPortDescendants (edge ancestor)

/-- Any extra insertion at a different use of the same input binder
    invalidates a previously accepted ticket. Other insertions, including
    another insertion at the originally selected use, leave it accepted. -/
theorem ticket_after (old : accepts t p b = true) (added : List Addr) :
    accepts t p ⟨b.origin, added ++ b.copies⟩ = true ↔
      ∀ u ∈ p.copies, ∀ v ∈ added, ∀ a, binderAt t u = some a → binderAt t v = some a → v = u := by
  obtain ⟨same,uses⟩ := Bool.and_eq_true_iff.mp old
  simp only [accepts,same,Bool.true_and,List.all_eq_true]
  constructor
  · intro h u hu v hv a owner other
    obtain ⟨a',owner',only⟩ := GroupedLambdaSockets.fork_iff.mp (h u hu)
    cases Option.some.inj (owner'.symm.trans owner)
    apply List.mem_singleton.mp
    rw [← only]
    exact List.mem_filter.mpr ⟨((UniqueSourceUse.uses t a).2 _).mpr other,by simp [hv]⟩
  · intro no u hu
    obtain ⟨a,bound,only⟩ := GroupedLambdaSockets.fork_iff.mp (List.all_eq_true.mp uses u hu)
    have keep : u ∈ (usesOf t a).filter (fun v => v ∈ b.copies) := only ▸ List.mem_cons_self
    obtain ⟨valid,occ⟩ := List.mem_filter.mp keep
    apply GroupedLambdaSockets.fork_iff.mpr
    refine ⟨a,bound,UniqueSourceUse.only_one ((UniqueSourceUse.uses t a).1.sublist List.filter_sublist)
      (List.mem_filter.mpr ⟨valid,by simp [of_decide_eq_true occ]⟩) ?_⟩
    intro v hv
    obtain ⟨lex,member⟩ := List.mem_filter.mp hv
    cases List.mem_append.mp (of_decide_eq_true member) with
    | inl newUse => exact no u hu v newUse a bound (((UniqueSourceUse.uses t a).2 _).mp lex)
    | inr saved =>
      apply List.mem_singleton.mp
      rw [← only]
      exact List.mem_filter.mpr ⟨lex,by simp [saved]⟩

private theorem split_word {b c : Mark} (h : code b <:+ code c) :
    ∃ more, c = ⟨b.origin,more ++ b.copies⟩ := by
  obtain ⟨more,eq⟩ := h
  cases b with | mk b bs =>
    cases c with | mk c cs =>
      change more ++ (bs ++ [b]) = cs ++ [c] at eq
      rw [← List.append_assoc] at eq
      obtain ⟨hc,hb⟩ := List.append_inj' eq (by simp)
      obtain rfl := List.singleton_inj.mp hb
      exact ⟨more,by rw [hc]⟩

/-- Both marks of a lexical residual have the old mark as a suffix of
    their own word. The two added insertion lists can differ. -/
theorem edge_words (start : run (initial t) pre = some s) (leg : run s ds = some u)
    (res : edge s ds x b v a) (leaf : markAt u v = some y) (lam : markAt u a = some c) :
    (∃ more, y = ⟨x.origin,more ++ x.copies⟩) ∧ (∃ more, c = ⟨b.origin,more ++ b.copies⟩) := by
  obtain ⟨_,vAnc,bAnc⟩ := (CheckpointPortDescendants.edge_iff leg).mp res
  have suffix {p m n} (pos : markAt u p = some m) (old : ancestor s ds p = some n) :=
    ((CheckpointAncestorComposition.ancestor_iff (reach_of_run start) (reach_of_run leg) pos).mp
      ((CheckpointCopyWords.same_ancestor start leg pos).trans old)).2
  exact ⟨split_word (suffix leaf vAnc),split_word (suffix lam bAnc)⟩

private theorem anchor_front (got : window g (p,n) = some w) :
    ∃ h q, FrozenSocketOrigins.locate g p = some (.front (.node .lam h) 0 q) ∧
      w.tickets.positive = axis q h := by
  cases gate : GateOperandFront.decode g (p,n) with
  | some k =>
    cases Option.some.inj ((PortHistoryDecoder.operand_window gate).symm.trans got)
    obtain ⟨d,geo,rfl⟩ := GateOperandFront.decode_iff.mp gate
    exact ⟨_,_,(GateOperandFront.geometry_iff.mp geo).1.2,rfl⟩
  | none =>
    cases body : GroupedLambdaSockets.fromKey g (p,n) with
    | none => simp [window,gate,body] at got
    | some k =>
      cases Option.some.inj ((PortHistoryDecoder.body_window body).symm.trans got)
      obtain ⟨pos,hp,rest⟩ := Option.bind_eq_some_iff.mp body
      obtain ⟨neg,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      unfold GroupedLambdaSockets.front at hp
      obtain ⟨orig,atP,tail⟩ := Option.bind_eq_some_iff.mp hp
      split at tail <;> try contradiction
      obtain ⟨_,aux,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      simp only [guard,beq_iff_eq] at aux
      split at aux <;> try contradiction
      subst_vars
      exact ⟨_,_,atP,rfl⟩

private theorem last_front (read : Reads window current g k p q) :
    ∃ h req, FrozenSocketOrigins.locate g p = some (.front (.node .lam h) 0 req) ∧
      q.last.tickets.positive = axis req h := by
  cases read with
  | start _ read => exact anchor_front read
  | cross _ _ read => exact anchor_front read

private theorem distinct_use (orig : OriginalFork g t req) (hu : u ∈ req.uses.get i)
    (hv : v ∈ req.uses.get j) (different : i ≠ j) : u ≠ v := by
  obtain ⟨_,id,d,order,lookup,onto,arms⟩ := orig
  have perm : order i ≠ order j := by
    intro eq
    have a := onto false
    have b := onto true
    obtain ⟨l,hl⟩ := a
    obtain ⟨r,hr⟩ := b
    cases l <;> cases r <;> cases i <;> cases j <;> simp_all
  rw [arms] at hu hv
  intro eq
  subst v
  apply ReturnForkPartition.ordered_forks lookup lookup rfl
  cases left : order i <;> cases right : order j <;> simp_all [ReturnForkPartition.Common] <;> grind

private theorem no_switch {q : GroupedRequestOrigins.Request} (orig : OriginalFork g t q)
    (present : p ∈ (axis q h).get i) (wanted : r ∈ (axis q h).get j)
    (old : accepts t p b = true) (new_ : accepts t r ⟨b.origin,more ++ b.copies⟩ = true) : i = j := by
  obtain ⟨o,_,u,hu,z,_,rfl⟩ := (GroupedSocketBirth.members ..).mp present
  obtain ⟨o',_,v,hv,z',_,rfl⟩ := (GroupedSocketBirth.members ..).mp wanted
  have bound := orig.1 i u hu
  have bound' := orig.1 j v hv
  have forkOld := List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).2 u (by simp [Lineage.inserted])
  have forkNew := List.all_eq_true.mp (Bool.and_eq_true_iff.mp new_).2 v (by simp [Lineage.inserted])
  obtain ⟨a,atU,only⟩ := GroupedLambdaSockets.fork_iff.mp forkOld
  obtain ⟨a',atV,only'⟩ := GroupedLambdaSockets.fork_iff.mp forkNew
  cases Option.some.inj (atU.symm.trans bound)
  cases Option.some.inj (atV.symm.trans bound')
  have mem : u ∈ (usesOf t _).filter (fun v => v ∈ b.copies) := only ▸ List.mem_cons_self
  obtain ⟨lex,kept⟩ := List.mem_filter.mp mem
  have both : u ∈ [v] := only' ▸ List.mem_filter.mpr ⟨lex,by simp [of_decide_eq_true kept]⟩
  exact Classical.byContradiction fun ne => distinct_use orig hu hv ne (List.mem_singleton.mp both)

private theorem row_ticket (w : Window) (mem : (x,b) ∈ (w.source t s).wires i j) :
    ∃ p ∈ w.tickets.positive.get i, accepts t p b = true := by
  cases w with
  | body k =>
    obtain ⟨p,hp,_,_,pos,found,_,_,rfl,_⟩ := SparseGroupedSource.mem_wires.mp mem
    exact ⟨p,hp,(GroupedSocketDomain.shell_iff.mp found).2.2⟩
  | operand k =>
    obtain ⟨p,hp,_,_,pos,found,_,_,rfl,_⟩ := GateOperandSource.mem_wires.mp mem
    exact ⟨p,hp,(GroupedSocketDomain.shell_iff.mp found).2.2⟩

/-- Independent reads of two native windows sharing a positive producer.
    If the old variable and binder have a residual in the new window,
    the independently inferred positive row equals the old one. The
    new read is a raw source window and need not belong to the history. -/
theorem residual_row (input : Readback.graphInput? (graphOf g) = some t)
    (decoded : Reads window current g k anchor q) (next : window g (anchor,n) = some w)
    (hist : History t q ps s) (seen : (x,b) ∈ (hist.read (sourceRead t)).wires i j)
    (leg : run s ds = some u) (res : edge s ds x b v a)
    (leaf : markAt u v = some y) (lam : markAt u a = some c)
    (again : (y,c) ∈ (w.source t u).wires i' j') : i = i' := by
  obtain ⟨h,req,atP,first⟩ := last_front decoded
  obtain ⟨h',req',atP',last⟩ := anchor_front next
  cases Option.some.inj (atP.symm.trans atP')
  have original : OriginalFork g t req :=
    ⟨(FrozenRequestBinding.located input atP).2,ReturnForkPartition.request_origin input atP rfl⟩
  obtain ⟨p,hp,ok⟩ := row_ticket q.last ((hist.wire_iff i j _).mp seen).1
  obtain ⟨r,hr,pass⟩ := row_ticket w again
  obtain ⟨more,rfl⟩ := (edge_words hist.legal leg res leaf lam).2
  exact no_switch original (first ▸ hp) (last ▸ hr) ok pass

open RepeatedLocalHistory (subtree)
open GroupedLambdaSockets (Shell shells)

private def regions (w : Window) (t : Term) (s : Marked) (ticket : Mark) : List Shell :=
  match w with
  | .body _ => shells t s ticket []
  | .operand _ => GateOperandSource.applications t s ticket

private def pin : Window → Branch
  | .body _ => .body
  | .operand _ => .arg

/-- The negative port tests only whether its accepted lambda body or
    application operand encloses this address. No lexical edge is tested. -/
def Covers (w : Window) (t : Term) (s : Marked) (j : Bool) (v : Addr) : Prop :=
  ∃ nt ∈ w.tickets.negative.get j, ∃ sh ∈ regions w t s nt, sh.1 ++ [pin w] <+: v

private theorem wire_form (w : Window) :
    (x,b) ∈ (w.source t s).wires i j ↔
    ∃ pt ∈ w.tickets.positive.get i, ∃ nt ∈ w.tickets.negative.get j,
    ∃ p ∈ shells t s pt [], ∃ n ∈ regions w t s nt, b = p.2.1 ∧
    ∃ v, (v,x) ∈ LambdaSocketRows.leaves (n.1 ++ [pin w]) n.2.2 ∧ binderAt s.erase v = some p.1 := by
  cases w with
  | body => exact SparseGroupedSource.mem_wires
  | operand => exact GateOperandSource.mem_wires

private theorem at_pin (w : Window) {sh : Shell} (found : sh ∈ regions w t s nt) :
    subtree s (sh.1 ++ [pin w]) = some sh.2.2 := by
  cases w with
  | body k =>
    rw [CompiledIdentityWindows.subtree_append,(GroupedSocketDomain.shell_iff.mp found).2.1]
    change subtree sh.2.2 [] = some _
    cases sh.2.2 <;> rfl
  | operand k =>
    obtain ⟨f,h⟩ := (GateOperandSource.application_iff.mp found).1
    rw [CompiledIdentityWindows.subtree_append,h]
    change subtree sh.2.2 [] = some _
    cases sh.2.2 <;> rfl

private theorem marked_var (pos : Source.subtermAt s.erase v = some (.var k))
    (atV : markAt s v = some x) : subtree s v = some (.var x k) := by
  rw [CompiledIdentityWindows.erased_subtree] at pos
  obtain ⟨nd,got,h⟩ := Option.map_eq_some_iff.mp pos
  have eq := (DynamicBinderPorts.under got []).symm
  cases nd with
  | lam | app => cases h
  | var m n =>
    cases h
    have same : m = x := Option.some.inj ((by simpa using eq : some m = markAt s v).trans atV)
    exact same ▸ got

private theorem binder_shell (bound : binderAt s.erase v = some a) (atA : markAt s a = some b) :
    ∃ obj, subtree s a = some (.lam b obj) := by
  obtain ⟨body,_,_,ha,_⟩ := LexicalSubterm.binder_iff.mp bound
  rw [CompiledIdentityWindows.erased_subtree] at ha
  obtain ⟨nd,got,eq⟩ := Option.map_eq_some_iff.mp ha
  cases nd with
  | var | app => cases eq
  | lam m obj =>
    have hit := (DynamicBinderPorts.under got []).symm
    have same : m = b := Option.some.inj ((by simpa using hit : some m = markAt s a).trans atA)
    exact ⟨obj,same ▸ got⟩

/-- Membership of a known lexical residual factors into a ticket test at
    its current binder and enclosure of its variable by a negative socket. -/
theorem window_at (w : Window) (ran : run (initial t) ps = some s)
    (bound : binderAt s.erase v = some a) (leaf : markAt s v = some x) (lam : markAt s a = some b) :
    (x,b) ∈ (w.source t s).wires i j ↔
      (∃ pt ∈ w.tickets.positive.get i, accepts t pt b = true) ∧ Covers w t s j v := by
  rw [wire_form]
  constructor
  · rintro ⟨pt,hp,nt,hn,p,hP,n,hN,rfl,z,atZ,_⟩
    obtain ⟨rel,k,eq,sub⟩ := (LambdaSocketGeometry.leaf_iff _).mp atZ
    have root := at_pin w hN
    have hit : subtree s z = some (.var x k) := by
      rw [eq,CompiledIdentityWindows.subtree_append,root]
      exact sub
    have mark : markAt s z = some x := by simpa using DynamicBinderPorts.under hit []
    have free := SourceMarkWords.preserves (reach_of_run ran) (SourceMarkWords.initial_free _)
    have same := SourceMarkWords.path_eq_of_prefix free mark leaf (List.prefix_refl _)
    exact ⟨⟨pt,hp,(GroupedSocketDomain.shell_iff.mp hP).2.2⟩,nt,hn,n,hN,rel,eq.symm.trans same⟩
  · rintro ⟨⟨pt,hp,ok⟩,nt,hn,n,hN,rel,hv⟩
    obtain ⟨obj,atA⟩ := binder_shell bound lam
    obtain ⟨body,r,path,atLam,atV⟩ := LexicalSubterm.binder_iff.mp bound
    have varAt : Source.subtermAt s.erase v = some (.var (r.count .body)) := by
      rw [path,LampingProjection.descend atLam]; exact atV
    have actual := marked_var varAt leaf
    rw [← hv,CompiledIdentityWindows.subtree_append,at_pin w hN] at actual
    refine ⟨pt,hp,nt,hn,(a,b,obj),GroupedSocketDomain.shell_iff.mpr ⟨by simp,atA,ok⟩,n,hN,rfl,v,?_,bound⟩
    exact (LambdaSocketGeometry.leaf_iff _).mpr ⟨rel,_,hv.symm,actual⟩

/-- For one residual of an already checked wire, the next checked cell
    accepts precisely when the binder passes a row ticket and the variable
    is inside a matching negative socket. Applies across any finite beta
    suffix and any number of previous checked windows. -/
theorem checked_residual (hist : History t q ps s) (leg : run s ds = some u)
    (seen : (x,b) ∈ (hist.read (sourceRead t)).wires i side) (res : edge s ds x b v a)
    (leaf : markAt u v = some y) (lam : markAt u a = some c) (w : Window) :
    ((hist.cross side w leg).read (sourceRead t)).atBinding u i j v a ↔
      (∃ pt ∈ w.tickets.positive.get i, accepts t pt c = true) ∧ Covers w t u j v := by
  have bound := ((CheckpointPortDescendants.edge_iff leg).mp res).1
  have reached := (hist.cross side w leg).legal
  rw [hist.crossed leg]
  have old : hist.carried ds i side v a := ⟨x,b,seen,res⟩
  simp only [old,and_true,PortHistory.Table.atBinding,bound,true_and,leaf,lam,Option.some.injEq]
  rw [← window_at w reached bound leaf lam]
  exact ⟨fun ⟨_,_,rfl,rfl,m⟩ => m, fun m => ⟨_,_,rfl,rfl,m⟩⟩

theorem closed_owner {t : Term} (cl : t.Closed) (leaf : Source.subtermAt t v = some (.var k)) :
    ∃ a, binderAt t v = some a := by
  have depth {n : Nat} {t : Term} {v : Addr} (sc : t.Scoped n)
      (atV : Source.subtermAt t v = some (.var k)) : k < n + v.count .body := by
    induction v generalizing n t with
    | nil => cases t <;> cases atV; simpa using sc
    | cons d v ih =>
      cases d <;> cases t <;> try contradiction
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (n := n+1) (t := _) (show Term.Scoped (n+1) _ from sc) (show Source.subtermAt _ v = _ from atV)
      · simpa using ih sc.1 atV
      · simpa using ih sc.2 atV
  have split {v : Addr} (h : k < v.count .body) :
      ∃ a r : Addr, v = a ++ .body :: r ∧ r.count .body = k := by
    induction v with
    | nil => simp at h
    | cons d v ih =>
      by_cases less : k < v.count .body
      · obtain ⟨a,r,path,n⟩ := ih less
        exact ⟨d::a,r,congrArg (d::·) path,n⟩
      · cases d <;> simp at h <;> try contradiction
        exact ⟨[],v,rfl,by omega⟩
  obtain ⟨a,r,p,n⟩ := split (by simpa using depth cl leaf)
  exact ⟨a,(LampingProjection.variable_owner leaf).mpr ⟨r,p,n⟩⟩

/-- Forward transport from a variable residual alone. Its current binder
    exists, is unique, and descends from the *specific* binder observed
    earlier. Column acceptance for every subsequent body or operand window
    is decided by two separate endpoint tests. -/
theorem surviving_variable (closed : t.Closed) (hist : History t q ps s)
    (seen : (x,b) ∈ (hist.read (sourceRead t)).wires i side) (leg : run s ds = some u)
    (varAt : Source.subtermAt u.erase v = some (.var k)) (fromVar : ancestor s ds v = some x) :
    ∃ a y c, binderAt u.erase v = some a ∧ markAt u v = some y ∧ markAt u a = some c ∧
      edge s ds x b v a ∧ (∀ a', edge s ds x b v a' → a' = a) ∧
      ∀ (w : Window) j, ((hist.cross side w leg).read (sourceRead t)).atBinding u i j v a ↔
        (∃ pt ∈ w.tickets.positive.get i, accepts t pt c = true) ∧ Covers w t u j v := by
  have start : (initial t).erase.Closed := (FiniteSourceHistory.initial_erase t).symm ▸ closed
  have atEnd := (reach_of_run leg).erase.scoped ((reach_of_run hist.legal).erase.scoped start)
  obtain ⟨a,bound⟩ := closed_owner atEnd varAt
  have total := LexicalWireMarks.total u bound
  obtain ⟨y,leaf⟩ := Option.isSome_iff_exists.mp total.1
  obtain ⟨c,lam⟩ := Option.isSome_iff_exists.mp total.2
  have prior := q.last.located ((hist.wire_iff i side _).mp seen).1
  have pair := (CheckpointPortDescendants.selected hist.legal leg bound fromVar).mpr
    ((VariablePortReference.owner_iff hist.legal).mpr prior)
  exact ⟨a,y,c,bound,leaf,lam,pair,fun _ other =>
    Option.some.inj (((CheckpointPortDescendants.edge_iff leg).mp other).1.symm.trans bound),
    fun w _ => checked_residual hist leg seen pair leaf lam w⟩

private theorem negative_fork (input : Readback.graphInput? (graphOf g) = some t)
    (got : window g (p,n) = some w) :
    ∃ h req, w.tickets.negative = axis req h ∧ OriginalFork g t req := by
  cases gate : GateOperandFront.decode g (p,n) with
  | some k =>
    cases Option.some.inj ((PortHistoryDecoder.operand_window gate).symm.trans got)
    obtain ⟨d,geo,rfl⟩ := GateOperandFront.decode_iff.mp gate
    exact ⟨_,_,rfl,(GateOperandFront.original input geo).2⟩
  | none =>
    cases body : GroupedLambdaSockets.fromKey g (p,n) with
    | none => simp [window,gate,body] at got
    | some k =>
      cases Option.some.inj ((PortHistoryDecoder.body_window body).symm.trans got)
      obtain ⟨pos,_,rest⟩ := Option.bind_eq_some_iff.mp body
      obtain ⟨neg,hn,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      unfold GroupedLambdaSockets.front at hn
      obtain ⟨orig,found,tail⟩ := Option.bind_eq_some_iff.mp hn
      split at tail <;> try contradiction
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      exact ⟨_,_,rfl,(FrozenRequestBinding.located input found).2,
        ReturnForkPartition.request_origin input found rfl⟩

private theorem region_mark (w : Window) {sh : Shell} (found : sh ∈ regions w t s nt) :
    markAt s sh.1 = some sh.2.1 ∧ accepts t nt sh.2.1 = true := by
  cases w with
  | body k =>
    obtain ⟨_,pos,ok⟩ := GroupedSocketDomain.shell_iff.mp found
    exact ⟨by simpa using DynamicBinderPorts.under pos [],ok⟩
  | operand k =>
    obtain ⟨⟨_,pos⟩,ok⟩ := GateOperandSource.application_iff.mp found
    exact ⟨by simpa using DynamicBinderPorts.under pos [],ok⟩

/-- For a genuine decoded negative producer, the variable cannot be
    covered by both arms even if several selected bodies or operands nest. -/
theorem column_unique (input : Readback.graphInput? (graphOf g) = some t)
    (got : window g (p,n) = some w) (ran : run (initial t) ps = some s)
    (left : Covers w t s i v) (right : Covers w t s j v) : i = j := by
  obtain ⟨h,q,ax,orig⟩ := negative_fork input got
  obtain ⟨m,hm,sh,loc,inside⟩ := left
  obtain ⟨m',hm',sh',loc',inside'⟩ := right
  obtain ⟨atM,pass⟩ := region_mark w loc
  obtain ⟨atN,pass'⟩ := region_mark w loc'
  have comp := SparseForkSeparation.comparable ran atM atN pass pass'
    ((List.prefix_append ..).trans inside) ((List.prefix_append ..).trans inside')
  rw [ax] at hm hm'
  obtain ⟨o,_,u,hu,z,_,rfl⟩ := (GroupedSocketBirth.members ..).mp hm
  obtain ⟨o',_,u',hu',z',_,rfl⟩ := (GroupedSocketBirth.members ..).mp hm'
  have eq := comp u (by simp [Lineage.inserted]) u' (by simp [Lineage.inserted]) _
    (orig.1 i u hu) (orig.1 j u' hu')
  exact Classical.byContradiction fun ne => distinct_use orig hu hu' ne eq

/-- Inspect the binder of a current address and compare its mark with the
    positive tickets. This test does not consult any old table. -/
def rowAt (w : Window) (t : Term) (s : Marked) (i : Bool) (v : Addr) : Bool :=
  ((binderAt s.erase v).bind (markAt s)).any fun b =>
    (w.tickets.positive.get i).any fun pt => accepts t pt b

private theorem rowAt_iff :
    rowAt w t s i v = true ↔ ∃ a b, binderAt s.erase v = some a ∧ markAt s a = some b ∧
      ∃ pt ∈ w.tickets.positive.get i, accepts t pt b = true := by
  simp only [rowAt,Option.any_eq_true,Option.bind_eq_some_iff,List.any_eq_true]
  exact ⟨fun ⟨b,⟨a,atV,atB⟩,ok⟩ => ⟨a,b,atV,atB,ok⟩,fun ⟨a,b,atV,atB,ok⟩ => ⟨b,⟨a,atV,atB⟩,ok⟩⟩

/-- Exact cell support after a checked continuation, including for open
    terms. Search just descendants of the saved variables. The current
    row test reads their lexical binder, and the column test checks
    enclosure by a body or operand. Thus failure in all descendants is
    necessary and sufficient for this cell to disappear. -/
theorem occupied_iff (hist : History t q ps s) (leg : run s ds = some u) (w : Window) :
    PortHistoryMeaning.Incidence (hist.cross side w leg) i j ↔
      ∃ x b, (x,b) ∈ (hist.read (sourceRead t)).wires i side ∧
        ∃ v, ancestor s ds v = some x ∧ rowAt w t u i v = true ∧ Covers w t u j v := by
  let h := hist.cross side w leg
  rw [PortHistoryMeaning.incidence_iff]
  constructor
  · rintro ⟨⟨y,c⟩,seen⟩
    obtain ⟨now_,_⟩ := PortHistory.Table.extend_mem.mp seen
    obtain ⟨v,a,atV,atA,bound⟩ := w.located now_
    have here : (h.read (sourceRead t)).atBinding u i j v a := ⟨bound,y,c,atV,atA,seen⟩
    obtain ⟨_,x,b,old,res⟩ := (hist.crossed leg).mp here
    obtain ⟨pos,neg⟩ := (window_at w h.legal bound atV atA).mp now_
    exact ⟨x,b,old,v,((CheckpointPortDescendants.edge_iff leg).mp res).2.1,
      rowAt_iff.mpr ⟨a,c,bound,atA,pos⟩,neg⟩
  · rintro ⟨x,b,old,v,orig,ok,inside⟩
    obtain ⟨a,c,bound,lam,positive⟩ := rowAt_iff.mp ok
    obtain ⟨y,leaf⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total u bound).1
    have owner := (VariablePortReference.owner_iff hist.legal).mpr
      (q.last.located ((hist.wire_iff i side _).mp old).1)
    have res := (CheckpointPortDescendants.selected hist.legal leg bound orig).mpr owner
    obtain ⟨_,z,d,_,_,wire⟩ := (checked_residual hist leg old res leaf lam w).mpr ⟨positive,inside⟩
    exact ⟨(z,d),wire⟩

namespace GateExample

open GroupedSelfLive (src cut)
open GateOperandSource (row tickets operandVar snapshot)
open GroupedResidualSource (captured colPath rowPath)

private abbrev cuts := [cut false false,cut true true,cut false true,cut true false]
private abbrev old := History.start (.operand tickets) SparseGroupedSource.ran
private abbrev newWindow := Window.body (GateChildOrigin.twins tickets)

set_option maxRecDepth 100000 in
private theorem leg : run snapshot cuts = some GroupedResidualSource.snapshot := by decide +kernel

set_option maxRecDepth 100000 in
/-- A real decoder crossing changes the column of a surviving occurrence.
    The old operand occupies (true,false). After four gate betas its copy
    occupies (true,true) and the new (true,false) cell is exposed and empty.
    The last conjunct traces both endpoints back to their original addresses. -/
theorem changed_column :
    PortHistoryDecoder.decode (compileRoot BodyPlacementGap.place src) GateOperandSchedules.child =
      some (.cross (.start (.operand tickets)) false newWindow) ∧
    (old.read (sourceRead src)).visible true false = some [(operandVar true false,row true)] ∧
    ((old.cross false newWindow leg).read (sourceRead src)).visible true true =
      some [(captured false true,row true)] ∧
    ((old.cross false newWindow leg).read (sourceRead src)).visible true false = some [] ∧
    LampingResidualOrigins.wire snapshot cuts (colPath false true ++ [.body]) (rowPath true) =
      some ((GateOperandSource.operandPath true false,operandVar true false),(rowPath true,row true)) := by
  refine ⟨PortHistoryDecoder.at_child BodyPlacementGap.place (by decide +kernel),GateOperandSource.exact_cells true false,?_,?_,?_⟩
  · exact GateChildOrigin.after_open false true true
  · exact GateChildOrigin.after_open false true false
  · decide +kernel

end GateExample

end S8S10.PortOrigin.PortHistoryContinuation

