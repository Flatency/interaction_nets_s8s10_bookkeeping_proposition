import S8S10.SparseBindingEvidence
import S8S10.SparseForkSeparation
import S8S10.BodyReportRegression

namespace S8S10.PortOrigin.SparseCallBindings

open BinaryCopyExamples (openKey repKey openTickets repTickets)
open SourceReportSchedules (Selects reader)
open SourceTableSemantics (Justifies)
open FiniteSourceHistory (initial run)
open GroupedSocketSingleton (lift)
open SparseGroupedSource (CellWire wires observe)
open SparseBindingEvidence (allRows)

abbrev meaning := PositiveReportSupport.confirmed
  (DescendantWindowSpec.add BodyReportExtension.raw allRows)

private theorem open_dec : GroupedLambdaSockets.fromKey Trace.openStart.net openKey = some (lift openTickets) := by
  decide +kernel

private theorem rep_dec (c : Bool) : GroupedLambdaSockets.fromKey RepeatedTrace.initial.net (repKey c) =
    some (lift (repTickets c)) := by cases c <;> decide +kernel

private theorem rep_off (c : Bool) : ¬ PositiveReportSupport.OffDiagonal allRows RepeatedSource.source
    RepeatedTrace.initial.net (repKey c) := by
  intro pos
  obtain ⟨i,j,ne,w,edge⟩ := (SparseBindingEvidence.off_iff (rep_dec c)).mp pos
  exact SparseForkSeparation.repeated_off_wire c ne w edge

theorem open_choice : Selects meaning Source.openSource Trace.openStart.net openKey d ↔ d = false := by
  obtain ⟨w,rd⟩ := SocketRowExposures.staggered.1
  have old : Selects BodyReportExtension.meaning Source.openSource Trace.openStart.net openKey false :=
    ⟨_,w,BodyReportRegression.open_rows.mpr rd,BinaryCopyExamples.open_select rd⟩
  have comm : Selects meaning Source.openSource Trace.openStart.net openKey false :=
    ReportUnionTrace.comm_iff.mpr (.inl old)
  exact ⟨fun h => PositiveReportSupport.consistent _ h comm,fun eq => eq ▸ comm⟩

theorem repeated_choice (c : Bool) : Selects meaning RepeatedSource.source RepeatedTrace.initial.net (repKey c) d ↔
    d = true := by
  obtain ⟨w,rd⟩ := SocketRowExposures.repeated_reports true c
  have old : Selects BodyReportExtension.meaning RepeatedSource.source RepeatedTrace.initial.net (repKey c) true :=
    ⟨_,w,(BodyReportRegression.repeated_rows c).mpr rd,BinaryCopyExamples.repeated_select c rd⟩
  have ann : Selects meaning RepeatedSource.source RepeatedTrace.initial.net (repKey c) true :=
    ReportUnionTrace.ann_iff.mpr (.inl ⟨old,rep_off c⟩)
  exact ⟨fun h => PositiveReportSupport.consistent _ h ann,fun eq => eq ▸ ann⟩

theorem open_first (pre : Schedule.Steps (RefStep o) k Trace.openStart r) (first : Trace.NoEarlierFan r)
    (live : HistoryOracle.LiveFan r p n) : Justifies (reader meaning) Source.openSource r p n d ↔ d = false := by
  obtain ⟨_,base,_,⟨_,id,canonical⟩,_,_⟩ := OpenSourceTable.first_read pre first live OpenLocalHistory.orders_expose.1
  have key : ProducerBindingTransport.key r p n = some openKey := id.trans (canonical.symm.trans (Option.some_get _).symm)
  rw [SharedInputGraphSpec.named _ key,base]
  exact open_choice

theorem repeated_site (c : Bool) (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (named : RepeatedAllScheduleContacts.classify r p n = some (if c then 4 else 5)) :
    Justifies (reader meaning) RepeatedSource.source r p n d ↔ d = true := by
  have key : ProducerBindingTransport.key r p n = some (repKey c) :=
    (RepeatedAllScheduleContacts.classify_iff (i := if c then 4 else 5)).mp named
  rw [SharedInputGraphSpec.named _ key,RefState.initialNet_of_steps pre]
  exact repeated_choice c

/-- A member of any sparse report points to an actual lexical wire from
    its own cell, including for the one-cell report. -/
theorem sparse_member (dec : GroupedLambdaSockets.fromKey g key = some tickets)
    (rd : allRows t g key ps rows) (seen : rows i j = some ws) (mem : w ∈ ws) : CellWire t tickets i j w := by
  rcases rd with ⟨_,s,d,go,rfl,_⟩ | ⟨_,s,r,c,d,go,_,rfl⟩ <;> cases Option.some.inj (d.symm.trans dec)
  · exact ⟨ps,s,go,(SparseGroupedSource.observe_some.mp seen).2.2 ▸ mem⟩
  · unfold SparseBindingEvidence.single at seen
    split at seen <;> try contradiction
    obtain ⟨rfl,rfl⟩ := (by assumption : i = r ∧ j = c)
    cases seen
    exact ⟨ps,s,go,mem⟩

private theorem lam_mark {sh : GroupedLambdaSockets.Shell}
    (sub : RepeatedLocalHistory.subtree s sh.1 = some (.lam sh.2.1 sh.2.2)) :
    RepeatedSource.markAt s sh.1 = some sh.2.1 := by
  simpa using (DynamicBinderPorts.under sub []).trans (show RepeatedSource.markAt (.lam sh.2.1 sh.2.2) [] = _ from rfl)

/-- Every wire inherits the required positive and negative uses. Its
    variable origin was lexically bound to the original positive lambda. -/
theorem source_names (ct : t.Closed) (edge : CellWire t k i j (x,b)) :
    ∃ pt ∈ k.positive.get i, ∃ nt ∈ k.negative.get j,
      b.origin = pt.origin ∧ Source.binderAt t x.origin = some b.origin ∧
        (∀ u ∈ pt.copies, u ∈ b.copies) ∧ (∀ u ∈ nt.copies, u ∈ x.copies) := by
  obtain ⟨ps,s,go,mem⟩ := edge
  obtain ⟨pt,pm,nt,nm,p,pin,n,nin,rfl,v,leaf,lex⟩ := SparseGroupedSource.mem_wires.mp mem
  obtain ⟨_,atP,yesP⟩ := GroupedSocketDomain.shell_iff.mp pin
  obtain ⟨_,atN,yesN⟩ := GroupedSocketDomain.shell_iff.mp nin
  obtain ⟨q,idx,path,atX⟩ := (LambdaSocketGeometry.leaf_iff _).mp leaf
  have atV : RepeatedSource.markAt s v = some x := by
    rw [path,show (n.1 ++ [.body]) ++ q = n.1 ++ .body :: q by simp,DynamicBinderPorts.under atN]
    change RepeatedSource.markAt n.2.2 q = some x
    simpa using (DynamicBinderPorts.under atX []).trans (show RepeatedSource.markAt (.var x idx) [] = some x from rfl)
  have owner := (VariablePortReference.owner_iff go).mpr ⟨v,p.1,atV,lam_mark atP,lex⟩
  have pref := OldGroupedCutAgreement.copies_prefix
    ((MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable (FiniteSourceHistory.reach_of_run go)) (lam_mark atN) atV).mpr
      ⟨.body :: q,by simpa using path.symm⟩)
  have inherited {a m : Development.Mark} (ok : GroupedLambdaSockets.accepts t a m = true) :
      ∀ u ∈ a.copies, u ∈ m.copies := by
    intro u hu
    obtain ⟨own,_,only⟩ := GroupedLambdaSockets.fork_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 u hu)
    have uin : u ∈ (Source.usesOf t own).filter (fun v => v ∈ m.copies) := only ▸ List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp uin).2
  exact ⟨pt,pm,nt,nm,(beq_iff_eq.mp (Bool.and_eq_true_iff.mp yesP).1).symm,
    FirstForkUnused.original ct go owner,inherited yesP,fun u hu => pref.subset (inherited yesN u hu)⟩

private theorem member_cases (dec : GroupedLambdaSockets.fromKey g key = some k)
    (rd : meaning t g key ps rows) (seen : rows i j = some ws) (mem : w ∈ ws) :
    BodyReportExtension.meaning t g key ps rows ∨ CellWire t k i j w := by
  rcases rd.1 with old | extra
  · exact .inl ⟨old,fun ys z h => rd.2 ys z (.inl h)⟩
  · exact .inr (sparse_member dec extra seen mem)

private theorem old_member (dec : SocketRowHistory.fromKey g key = some k)
    (ok : FiniteSourceHistory.check (SocketRowBindings.inspect t k expected) fuel (initial t) = true)
    (rd : BinderReferenceCalls.rows t g key ps rows) (seen : rows i j = some ws) (mem : w ∈ ws) :
    w ∈ expected i j := by
  obtain ⟨k',a,_,id,_,each,rfl⟩ := rd
  cases Option.some.inj (id.symm.trans dec)
  change some (LambdaSocketRows.marks (a i) j) = some ws at seen
  cases seen
  obtain ⟨h,m,rfl⟩ := List.mem_map.mp mem
  rcases (SocketRowBindings.bindings ok (each i) j).2 with ⟨empty,_⟩ | ⟨h',one,_,in_⟩
  · simp [empty] at m
  · rw [one] at m
    exact List.mem_singleton.mp m ▸ in_

def OpenNames (i j : Bool) (w : SparseGroupedSource.Wire) : Prop :=
  w.1.origin = Source.originalZ ++ [.body] ∧ w.2.origin = Source.originalY ∧
    Source.outerSite i ∈ w.2.copies ∧ Source.innerSite j ∈ w.1.copies

def RepeatedNames (c i j : Bool) (w : SparseGroupedSource.Wire) : Prop :=
  i = j ∧ w.1.origin = RepeatedSource.inputI ++ [.body] ∧ w.2.origin = RepeatedSource.inputI ∧
    RepeatedSource.siteF c ∈ w.2.copies ∧ RepeatedSource.siteX i ∈ w.2.copies ∧
    RepeatedSource.siteF c ∈ w.1.copies ∧ RepeatedSource.siteX j ∈ w.1.copies

private theorem open_sparse (edge : CellWire Source.openSource (lift openTickets) i j w) : OpenNames i j w := by
  obtain ⟨x,b⟩ := w
  have ct := (no_unresolved_iff_closed Source.openPlace Source.openSource).mp (by decide +kernel)
  obtain ⟨p,pm,n,nm,bname,lex,px,nx⟩ := source_names ct edge
  have pval : p = ⟨Source.originalY,[Source.outerSite i]⟩ := by
    cases i <;> exact List.mem_singleton.mp pm
  have nval : n = ⟨Source.originalZ,[Source.innerSite j]⟩ := by
    cases j <;> exact List.mem_singleton.mp nm
  subst p n
  rw [bname] at lex
  have bound := ((UniqueSourceUse.uses Source.openSource Source.originalY).2 x.origin).mpr lex
  rw [Source.sourceUseOrder.2.2] at bound
  exact ⟨List.mem_singleton.mp bound,bname,px _ (.head _),nx _ (.head _)⟩

private theorem rep_sparse (c : Bool) (edge : CellWire RepeatedSource.source (lift (repTickets c)) i j w) :
    RepeatedNames c i j w := by
  have eq : i = j := Classical.byContradiction fun ne => SparseForkSeparation.repeated_off_wire c ne w edge
  subst j
  obtain ⟨x,b⟩ := w
  obtain ⟨p,pm,n,nm,bname,lex,px,nx⟩ := source_names RepeatedCoverageFrontier.closed edge
  have pval : p = ⟨RepeatedSource.inputI,[RepeatedSource.siteF c,RepeatedSource.siteX i,RepeatedSource.siteF c]⟩ := by
    cases c <;> cases i <;> exact List.mem_singleton.mp pm
  have nval : n = ⟨RepeatedSource.inputI,[RepeatedSource.siteF c,RepeatedSource.siteX i,RepeatedSource.siteF c]⟩ := by
    cases c <;> cases i <;> exact List.mem_singleton.mp nm
  subst p n
  rw [bname] at lex
  have bound := ((UniqueSourceUse.uses RepeatedSource.source RepeatedSource.inputI).2 x.origin).mpr lex
  have uses : Source.usesOf RepeatedSource.source RepeatedSource.inputI = [RepeatedSource.inputI ++ [.body]] := by decide
  rw [uses] at bound
  exact ⟨rfl,List.mem_singleton.mp bound,bname,px _ (.head _),px _ (.tail _ (.head _)),nx _ (.head _),nx _ (.tail _ (.head _))⟩

/-- Every actual entry of a confirmed union table retains the two source
    origins and the outer and inner branch tickets. No assumption that the
    table was itself selected, or that its other cells exist, is used. -/
theorem open_names (rd : meaning Source.openSource Trace.openStart.net openKey ps rows)
    (seen : rows i j = some ws) (mem : w ∈ ws) : OpenNames i j w := by
  rcases member_cases open_dec rd seen mem with old | sparse
  · have h := old_member BinaryCopyExamples.open_native SocketRowBindings.open_check (BodyReportRegression.open_rows.mp old) seen mem
    obtain ⟨word,shape,rfl⟩ := List.mem_map.mp h
    simp only [SocketRowBindings.shortLong,List.mem_cons,List.not_mem_nil,or_false] at shape
    rcases shape with rfl | rfl <;> simp [OpenNames]
  · exact open_sparse sparse

theorem repeated_names (c : Bool) (rd : meaning RepeatedSource.source RepeatedTrace.initial.net (repKey c) ps rows)
    (seen : rows i j = some ws) (mem : w ∈ ws) : RepeatedNames c i j w := by
  rcases member_cases (rep_dec c) rd seen mem with old | sparse
  · have h := old_member (BinaryCopyExamples.repeated_native c) (SocketRowBindings.repeated_check c)
      ((BodyReportRegression.repeated_rows c).mp old) seen mem
    by_cases eq : i = j
    · subst j
      simp only [SocketRowBindings.repeatedWires,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,List.mem_map] at h
      obtain ⟨word,shape,rfl⟩ := h
      simp only [SocketRowBindings.shortLong,List.mem_cons,List.not_mem_nil,or_false] at shape
      rcases shape with rfl | rfl <;> simp [RepeatedNames]
    · simp [SocketRowBindings.repeatedWires,eq] at h
  · exact rep_sparse c sparse

def sample (t : Term) (k : GroupedLambdaSockets.Sockets) (ps : List Source.Addr) (i j : Bool) :=
  (run (initial t) ps).bind fun s => SparseGroupedSource.observe t s k i j

def copyWord (early : Bool) (outer inner : Source.Addr) :=
  if early then [outer,inner] else [outer,inner,outer]

/-- At each of these two particular endpoints the old row and the new
    simultaneous table give literally the same complete list in every cell.
    The two orders produce different copy words. -/
theorem open_orders (early i j : Bool) :
    let ps := if early then OpenLocalHistory.innerFirst else OpenLocalHistory.outerFirst
    let ws : List SparseGroupedSource.Wire :=
      [(⟨Source.originalZ ++ [.body],copyWord early (Source.outerSite i) (Source.innerSite j)⟩,
        ⟨Source.originalY,[Source.outerSite i]⟩)]
    sample Source.openSource (lift openTickets) ps i j = some ws ∧
      (SocketRowExposures.lastRow Source.openSource openTickets ps i).map (LambdaSocketRows.marks · j) = some ws := by
  cases early <;> cases i <;> cases j <;> decide +kernel

theorem repeated_orders (early c i j : Bool) :
    let ps := SocketRowExposures.order early
    let word := copyWord early (RepeatedSource.siteF c) (RepeatedSource.siteX i)
    let ws : List SparseGroupedSource.Wire := if i = j then
      [(⟨RepeatedSource.inputI ++ [.body],word⟩,⟨RepeatedSource.inputI,word⟩)] else []
    sample RepeatedSource.source (lift (repTickets c)) ps i j = some ws ∧
      (SocketRowExposures.lastRow RepeatedSource.source (repTickets c) ps i).map (LambdaSocketRows.marks · j) = some ws := by
  cases early <;> cases c <;> cases i <;> cases j <;> decide +kernel

/-- On the staggered history the two old rows occur at different times.
    The union keeps that report. No single endpoint of any prefix supplies
    an all-four simultaneous sparse COMM reading on this particular history. -/
theorem staggered : (∃ w, meaning Source.openSource Trace.openStart.net openKey OpenLocalHistory.staggered w ∧
      BindingChoice.select w = some false) ∧ ∀ n : Fin (OpenLocalHistory.staggered.length + 1),
    ((run (initial Source.openSource) (OpenLocalHistory.staggered.take n.val)).bind fun s =>
      BindingChoice.select (SparseGroupedSource.observe Source.openSource s (lift openTickets))) ≠ some false := by
  obtain ⟨w,old⟩ := SocketRowExposures.staggered.1
  have pick := BinaryCopyExamples.open_select old
  refine ⟨⟨w,⟨.inl (BodyReportRegression.open_rows.mpr old).1,fun _ _ _ i j _ => ?_⟩,pick⟩,?_⟩
  · exact (((BindingChoice.select_eq_some_iff ..).mp pick).2 false |>.mpr rfl i j).mp (Patch.supports_comm ..)
  · decide +kernel

end S8S10.PortOrigin.SparseCallBindings
