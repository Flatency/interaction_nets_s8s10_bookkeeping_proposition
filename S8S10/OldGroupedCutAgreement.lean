import S8S10.CopiedInitialCutAgreement
import S8S10.ReturnForkIdentity
import S8S10.GroupedSocketDomain

namespace S8S10.PortOrigin.OldGroupedCutAgreement

open Source (Addr)
open SocketCausality (groups Tree)
open Compiler.CompiledForks (rootLookup)
open GroupedRequestMachine (absoluteUses)
open ReturnForkPartition (Common)

/-- A successful causal group comes from one actual compiler split. All
    propagated fronts permute its two arms, even when the frozen reader fails. -/
theorem group_origin (read : groups g tree b = some us) :
    ∃ t id d, ∃ order : Bool → Bool, Readback.graphInput? (graphOf g) = some t ∧
      rootLookup (SourcePlacementRecovery.fromGraph g) t id = some d ∧ Function.Surjective order ∧
      ∀ i, groups g tree i = some (absoluteUses d (order i)) := by
  induction tree generalizing b us with
  | input obj =>
    cases obj with
    | application | lambda => contradiction
    | fork owner cut =>
      have arm (a : Bool) : groups g (.input (.fork owner cut)) a = (do
          let (i,_) ← SocketCausality.resolve g (.fork owner cut)
          let d ← (Readback.graphInput? (graphOf g)).bind fun t => rootLookup (SourcePlacementRecovery.fromGraph g) t i
          return absoluteUses d a) := rfl
      rw [arm] at read
      obtain ⟨⟨id,tag⟩,res,h⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,input,lookup⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨_,id,_,fun x => x,input,lookup,fun x => ⟨x,rfl⟩,fun a => by simp [arm,res,input,lookup]⟩
  | output a slot p n ih ij =>
    obtain ⟨⟨left,k,bs⟩,layout,h⟩ := Option.bind_eq_some_iff.mp read
    have d := CopiedPinOrigins.layout_distinct layout
    have onto : Function.Surjective bs.get := by
      rcases bs with ⟨x,y⟩; cases x <;> cases y <;> simp_all [Function.Surjective,Bool.forall_bool,Bool.exists_bool,Branches.get]
    have parent : groups g (if left then p else n) (bs.get b) = some us := by cases left <;> exact h
    obtain ⟨t,id,d,order,input,lookup,surj,arm⟩ :=
      (show ∃ t id d, ∃ order : Bool → Bool, Readback.graphInput? (graphOf g) = some t ∧
          rootLookup (SourcePlacementRecovery.fromGraph g) t id = some d ∧ Function.Surjective order ∧
          ∀ i, groups g (if left then p else n) i = some (absoluteUses d (order i)) by
        cases left
        · exact ij parent
        · exact ih parent)
    refine ⟨t,id,d,order ∘ bs.get,input,lookup,fun x => ?_,fun i => ?_⟩
    · obtain ⟨j,rfl⟩ := surj x
      obtain ⟨i,rfl⟩ := onto j
      exact ⟨i,rfl⟩
    · cases left <;> simpa only [groups,layout,bind,Option.bind,Function.comp_apply,Bool.false_eq_true,if_false,if_true] using arm (bs.get i)

private theorem bound (found : rootLookup A t i = some d) (atUse : x ∈ absoluteUses d b) :
    Source.binderAt t x = some d.owner := by
  have live := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,found⟩)
  obtain ⟨_,hit,v⟩ := Compiler.CompiledForks.compileRoot_fork A t i live
  cases Option.some.inj (hit.symm.trans found)
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp atUse
  apply v.absolute_binder
  apply List.mem_map_of_mem
  cases b
  · exact List.mem_append_left _ mem
  · exact List.mem_append_right _ mem

/-- A common-cut window always reads the ordered arm lists of two
    physical forks of the same reconstructed input graph. -/
theorem window_origins (win : LampingBinderCut.window g k = some w) :
    ∃ t p n d e, ∃ lr cr : Bool → Bool, Readback.graphInput? (graphOf g) = some t ∧
      rootLookup (SourcePlacementRecovery.fromGraph g) t p = some d ∧
      rootLookup (SourcePlacementRecovery.fromGraph g) t n = some e ∧
      Function.Surjective lr ∧ Function.Surjective cr ∧
      ∀ b, (w.pins.pos.get b).uses = absoluteUses d (lr b) ∧
        (w.pins.neg.get b).uses = absoluteUses e (cr b) := by
  have both := CopiedInitialCutAgreement.window_groups win
  obtain ⟨t,p,d,lr,input,pos,lonto,rows⟩ := group_origin (both false).1
  obtain ⟨_,n,e,cr,input',neg,conto,cols⟩ := group_origin (both false).2
  cases Option.some.inj (input'.symm.trans input)
  exact ⟨_,p,n,d,e,lr,cr,input,pos,neg,lonto,conto,fun b =>
    ⟨Option.some.inj ((both b).1.symm.trans (rows b)),Option.some.inj ((both b).2.symm.trans (cols b))⟩⟩

/-- At least one pair of the native use groups is disjoint in every common-cut
    window. This statement does not inspect its source cut or its selector. -/
theorem window_missing (win : LampingBinderCut.window g k = some w) :
    ∃ i j, ¬ Common (w.pins.pos.get i).uses (w.pins.neg.get j).uses := by
  classical
  by_cases yes : ∃ i j, ¬ Common (w.pins.pos.get i).uses (w.pins.neg.get j).uses
  · exact yes
  exfalso
  have all (i j : Bool) : Common (w.pins.pos.get i).uses (w.pins.neg.get j).uses := by
    by_cases shared : Common (w.pins.pos.get i).uses (w.pins.neg.get j).uses
    · exact shared
    · exact False.elim (yes ⟨i,j,shared⟩)
  obtain ⟨src,p,n,d,e,lr,cr,_,one,two,lonto,conto,arms⟩ := window_origins win
  have cell (i j : Bool) : Common (absoluteUses d (lr i)) (absoluteUses e (cr j)) := by
    rw [← (arms i).1,← (arms j).2]
    exact all i j
  obtain ⟨i,hi⟩ := lonto false
  obtain ⟨j,hj⟩ := conto true
  obtain ⟨i',hi'⟩ := lonto true
  obtain ⟨j',hj'⟩ := conto false
  have cross := cell i j
  have other := cell i' j'
  rw [hi,hj] at cross
  rw [hi',hj'] at other
  obtain ⟨s,x,y⟩ := cross
  have owner := Option.some.inj ((bound one x).symm.trans (bound two y))
  exact ReturnForkPartition.ordered_forks one two owner ⟨⟨s,x,y⟩,other⟩

/-- Neither the ordinary subtree window nor the binder window can select
    COMM. Four nonempty intersections would cross two cuts in lexical order. -/
theorem initial_no_comm (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) :
    InitialCutDecision.query t g k ≠ some false := by
  intro old
  obtain ⟨w,win,all⟩ := CopiedInitialCutAgreement.initial_comm_uses old
  obtain ⟨i,j,absent⟩ := window_missing win
  exact absent (all i j)

open MarkedScopeOrder (path pieces)
open Development (Mark Marked)

private theorem encoded_head (xs : List Addr) (p : Addr) : ∃ tail, pieces (xs ++ [p]) = none :: tail := by
  cases xs <;> exact ⟨_,rfl⟩

private theorem delim {a b : Addr} {x y : List (Option Branch)}
    (pref : a.map some ++ none :: x <+: b.map some ++ none :: y) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons d a ih =>
    cases b with
    | nil => simp at pref
    | cons e b =>
      simp only [List.map_cons,List.cons_append,List.cons_prefix_cons,Option.some.injEq] at pref
      rw [pref.1,ih pref.2]

private theorem copy_prefix_aux (xs ys : List Addr) (p q : Addr)
    (pref : pieces (xs ++ [p]) <+: pieces (ys ++ [q])) : xs <+: ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨tail,h⟩ := encoded_head xs p
    cases ys with
    | nil =>
      change none :: (a.map some ++ pieces (xs ++ [p])) <+: none :: q.map some ++ [] at pref
      simp only [List.append_nil,List.cons_prefix_cons,true_and] at pref
      have no : none ∈ q.map some := pref.subset (List.mem_append_right _ (h ▸ List.mem_cons_self))
      simp at no
    | cons b ys =>
      change none :: (a.map some ++ pieces (xs ++ [p])) <+: none :: (b.map some ++ pieces (ys ++ [q])) at pref
      have sub := (List.cons_prefix_cons.mp pref).2
      obtain ⟨z,hh⟩ := encoded_head ys q
      have same : a = b := delim (by simpa only [h,hh] using sub)
      subst b
      obtain ⟨more,eq⟩ := sub
      have inner : pieces (xs ++ [p]) <+: pieces (ys ++ [q]) := ⟨more,List.append_cancel_left
        (by simpa only [List.append_assoc] using eq :
          a.map some ++ (pieces (xs ++ [p]) ++ more) = a.map some ++ pieces (ys ++ [q]))⟩
      exact List.cons_prefix_cons.mpr ⟨rfl,ih ys inner⟩

/-- Prefix comparison of two reachable mark addresses also compares their
    complete copy histories. The final syntax address is allowed to be partial. -/
theorem copies_prefix (pref : path m <+: path n) : m.copies <+: n.copies :=
  copy_prefix_aux _ _ m.origin n.origin pref

open GroupedLambdaSockets (Shell Sockets unique accepts)
open FiniteSourceHistory (initial run)
open GroupedSocketDomain (Wire)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)

private theorem unique_shell {sh : Shell} (found : unique t s ticket region = some sh) :
    subtree s sh.1 = some (.lam sh.2.1 sh.2.2) ∧ accepts t ticket sh.2.1 = true := by
  have member := (GroupedSocketDomain.unique_iff.mp found).symm ▸ (List.mem_cons_self (a := sh) (l := []))
  exact (GroupedSocketDomain.shell_iff.mp member).2

private theorem at_lam (sh : subtree s p = some (.lam m u)) : markAt s p = some m := by
  simpa using (DynamicBinderPorts.under sh []).trans (show markAt (.lam m u) [] = some m from rfl)

private theorem comparable (ran : run (initial t) ps = some s)
    (pos : subtree s p = some (.lam b u)) (neg : subtree s n = some (.lam c v))
    (leaf : subtree v q = some (.var x idx)) (bound : VariablePortReference.owner s x = some b) :
    b.copies <+: c.copies ∨ c.copies <+: b.copies := by
  have atB := at_lam pos
  have atC := at_lam neg
  have atV : markAt s (n ++ .body :: q) = some x :=
    (DynamicBinderPorts.under neg (.body :: q)).trans
      (by simpa using (DynamicBinderPorts.under leaf []).trans (show markAt (.var x idx) [] = some x from rfl))
  obtain ⟨vp,bp,vpM,bpM,edge⟩ := (VariablePortReference.owner_iff ran).mp bound
  have reach := FiniteSourceHistory.reach_of_run ran
  have free := SourceMarkWords.preserves reach (SourceMarkWords.initial_free _)
  have vb := Option.some.inj ((SourceMarkWords.address_of_read free vpM).symm.trans (SourceMarkWords.address_of_read free atV))
  have bb := Option.some.inj ((SourceMarkWords.address_of_read free bpM).symm.trans (SourceMarkWords.address_of_read free atB))
  obtain ⟨_,inside,eq,_,_⟩ := LexicalSubterm.binder_iff.mp edge
  have below : p <+: n ++ .body :: q := ⟨.body :: inside,by simpa only [vb,bb] using eq.symm⟩
  rcases List.prefix_or_prefix_of_prefix below (List.prefix_append n (.body :: q)) with less | more
  · exact Or.inl (copies_prefix ((MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable reach) atB atC).mpr less))
  · exact Or.inr (copies_prefix ((MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable reach) atC atB).mpr more))

private theorem same_use (cp : u ∈ p.copies) (cn : v ∈ n.copies)
    (pOk : accepts t p a = true) (nOk : accepts t n z = true)
    (comparable : a.copies <+: z.copies ∨ z.copies <+: a.copies)
    (pu : Source.binderAt t u = some owner) (nv : Source.binderAt t v = some owner) : u = v := by
  have checks {p a : Mark} {u : Addr} (ok : accepts t p a = true) (incl : u ∈ p.copies)
      (atU : Source.binderAt t u = some owner) :
      (Source.usesOf t owner).filter (fun r => r ∈ a.copies) = [u] := by
    obtain ⟨_,found,only⟩ := GroupedLambdaSockets.fork_iff.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 u incl)
    cases Option.some.inj (found.symm.trans atU)
    exact only
  have ux := checks pOk cp pu
  have vz := checks nOk cn nv
  have included {u : Addr} {s : List Addr} {trail : List Addr}
      (yes : s.filter (fun x => x ∈ trail) = [u]) : u ∈ s ∧ u ∈ trail := by
    have mem := yes ▸ (List.mem_cons_self (a := u) (l := []))
    simpa using (List.mem_filter.mp mem)
  have one := included ux
  have two := included (u := v) vz
  rcases comparable with pre | pre
  · exact List.mem_singleton.mp (vz ▸ List.mem_filter.mpr ⟨one.1,by simpa using pre.subset one.2⟩)
  · exact (List.mem_singleton.mp (ux ▸ List.mem_filter.mpr ⟨two.1,by simpa using pre.subset two.2⟩)).symm

private theorem front_use (found : GroupedLambdaSockets.front g tree aux = some ts)
    (group : groups g tree b = some us) (member : ticket ∈ ts.get b) : ∃ use ∈ us, use ∈ ticket.copies := by
  obtain ⟨o,hl,h⟩ := Option.bind_eq_some_iff.mp found
  cases o with
  | object => contradiction
  | front obj out q =>
    cases obj with
    | splitter => contradiction
    | node tag hist =>
      cases tag <;> try contradiction
      obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp h
      cases last
      have ordered := ReturnRequestGroups.request_groups hl (q := q) rfl group
      obtain ⟨caller,_,use,here,base,_,rfl⟩ := (GroupedSocketBirth.members q hist).mp member
      exact ⟨use,ordered ▸ here,by simp [Lineage.inserted]⟩

/-- A grouped wire identifies one shared use whenever its two arm groups
    have the same original lexical binder. -/
theorem grouped_wire_of_owners (win : LampingBinderCut.window g k = some w)
    (owners : ∀ u ∈ (w.pins.pos.get i).uses, ∀ v ∈ (w.pins.neg.get j).uses, ∃ owner,
      Source.binderAt t u = some owner ∧ Source.binderAt t v = some owner)
    (native : GroupedLambdaSockets.fromKey g k = some sockets) (ran : run (initial t) ps = some s)
    (wire : GroupedSocketDomain.Wire t s sockets i j hit) : Common (w.pins.pos.get i).uses (w.pins.neg.get j).uses := by
  obtain ⟨left,foundL,h⟩ := Option.bind_eq_some_iff.mp native
  obtain ⟨right,foundR,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨p,pm,root,pos,n,nm,sh,neg,⟨q,idx,_,leaf⟩,same,edge⟩ := wire
  obtain ⟨u,pu,part⟩ := front_use foundL (CopiedInitialCutAgreement.window_groups win i).1 pm
  obtain ⟨v,nv,part'⟩ := front_use foundR (CopiedInitialCutAgreement.window_groups win j).2 nm
  obtain ⟨atP,checkP⟩ := unique_shell pos
  obtain ⟨atN,checkN⟩ := unique_shell neg
  obtain ⟨_,atU,atV⟩ := owners _ pu _ nv
  have order := comparable ran atP atN leaf (same ▸ edge)
  exact ⟨u,pu,(same_use part part' checkP checkN order atU atV).symm ▸ nv⟩

/-- At any later checkpoint a grouped wire in a common-cut window requires
    a shared original use. Both shells contain the same variable occurrence,
    so their copy histories are comparable. Their tickets can admit only
    one use apiece from the original redex binder. -/
theorem grouped_wire (win : LampingBinderCut.window g k = some w) (cut : w.pins.commonCut t = some c)
    (native : GroupedLambdaSockets.fromKey g k = some sockets) (ran : run (initial t) ps = some s)
    (wire : GroupedSocketDomain.Wire t s sockets i j hit) : Common (w.pins.pos.get i).uses (w.pins.neg.get j).uses := by
  have pair := (ReturnCutExposure.common_iff _).mp cut
  exact grouped_wire_of_owners win (fun u pu v nv =>
    ⟨_,(LampingSocketAccess.cut_lexical (pair i).1).2.2.1 u pu,
      (LampingSocketAccess.cut_lexical (pair j).2).2.2.1 v nv⟩) native ran wire

/-- Once the four initial sockets locate a common cut, even a grouped row that
    observes its lambdas much later cannot support COMM. The row observations
    may use distinct checkpoints along their shared script. -/
theorem grouped_no_comm (win : LampingBinderCut.window g k = some w) (cut : w.pins.commonCut t = some c) :
    ¬ SourceReportSchedules.Selects BinderSubtreeReference.sourceRows t g k false := by
  rintro ⟨xs,table,⟨sockets,ans,_,found,_,seen,rfl⟩,pick⟩
  obtain ⟨i,j,missing⟩ := window_missing win
  obtain ⟨pre,_,s,rs,_,ran,loc,read⟩ := seen i
  have full_ := (((BindingChoice.select_eq_some_iff _ _).mp pick).2 false).mpr rfl i j
  have present := full_.mp (Patch.supports_comm i j)
  obtain ⟨hit,wire⟩ := (FirstForkCertificate.cell_iff loc read).mp present
  exact missing (grouped_wire win cut found ran wire)

/-- Either order of disagreement is impossible whenever both readers select
    a bit. Selection of the initial cut always yields ANN. -/
theorem agree (initialRead : InitialCutDecision.query t g k = some d)
    (groupedRead : SourceReportSchedules.Selects BinderSubtreeReference.sourceRows t g k b) : d = b := by
  cases d with
  | false => exact False.elim (initial_no_comm _ _ _ initialRead)
  | true =>
    cases b with
    | true => rfl
    | false =>
      obtain ⟨w,win,h⟩ := Option.bind_eq_some_iff.mp initialRead
      obtain ⟨_,cut,_⟩ := Option.bind_eq_some_iff.mp h
      exact False.elim (grouped_no_comm win cut groupedRead)

end S8S10.PortOrigin.OldGroupedCutAgreement
