import S8S10.CopiedProducerReports
import S8S10.CopiedSubtreeWires

namespace S8S10.PortOrigin.CopiedPinSeparation

open Source (Addr subtermAt binderAt)
open Development (Marked Mark)
open FiniteSourceHistory (initial step Reach)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open SourceMarkWords (address? code)
open CopiedSubtreeWires (Copy)
open DynamicCopySockets (Pin pin root cells)
open CopiedProducerReports (reports)
open SourceReportSchedules (Selects)

private theorem lookup (h : address? s (code x) = some v) : markAt s v = some x := by
  have ok := List.find?_some (p := fun p => (markAt s p).map code == some (code x)) h
  obtain ⟨y,atY,eq⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp ok)
  cases x with | mk origin copies =>
    cases y with | mk other past =>
      have eq' := congrArg List.reverse eq
      simp [code] at eq'
      obtain ⟨rfl,rfl⟩ := eq'
      exact atY

private theorem guard_true {b : Bool} (h : (guard (b = true) : Option Unit) = some z) : b = true := by
  cases b <;> simp_all [guard]

private theorem redex_of_step (fire : step s cut = some u) :
    ∃ am lm body arg, subtree s cut = some (.app am (.lam lm body) arg) := by
  obtain ⟨body,arg,atCut,_⟩ := LampingProjection.beta_at fire
  rw [LampingProjection.lookup,CompiledIdentityWindows.erased_subtree] at atCut
  cases h : subtree s cut with
  | none => simp [h] at atCut
  | some node =>
    cases node with
    | var | lam => simp [h,Marked.erase,LampingProjection.encode] at atCut
    | app am f a =>
      cases f with
      | var | app => simp [h,Marked.erase,LampingProjection.encode] at atCut
      | lam lm b => exact ⟨am,lm,b,a,rfl⟩

/-- A resolved dynamic pin identifies a substituted variable leaf of this
    very cut, its mark, and the exact copy root under that leaf. -/
theorem resolved_copy (before : Reach (initial t) s) (fire : step s cut = some u)
    (redex : subtree s cut = some (.app am (.lam lm body) arg)) (d : Pin)
    (hit : d.resolve s u cut = some loc) :
    ∃ c : Copy body arg, c.variableMark = d.use ∧ c.root cut = loc := by
  unfold Pin.resolve at hit
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨site,atUse,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,bound,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨base,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,under,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,obj,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,parents,e⟩ := Option.bind_eq_some_iff.mp h
  cases e
  have lex := beq_iff_eq.mp (guard_true bound)
  have rd := beq_iff_eq.mp (guard_true parents)
  obtain ⟨piece,use',siteEq,atLam,leaf⟩ := LexicalSubterm.binder_iff.mp lex
  have fn : subtermAt s.erase (cut ++ [.fn]) = some (.lam body.erase) := by
    rw [CompiledIdentityWindows.erased_subtree,CompiledIdentityWindows.subtree_append,redex]; rfl
  cases Term.lam.inj (Option.some.inj (atLam.symm.trans fn))
  obtain ⟨rel,objEq⟩ := List.isPrefixOf_iff_prefix.mp (guard_true under)
  have useMark : markAt body use' = some d.use := (DynamicBinderPorts.under redex (.fn :: .body :: use')).symm.trans
    (by simpa [siteEq] using lookup atUse)
  have objectMark : markAt arg rel = some m := (DynamicBinderPorts.under redex (.arg :: rel)).symm.trans
    (by simpa [← objEq] using obj)
  let c : Copy body arg := ⟨use',rel,d.use,m,leaf,useMark,objectMark⟩
  refine ⟨c,rfl,((CopiedSubtreeWires.root_iff before fire redex c).mp ?_).symm⟩
  simpa [c,siteEq,← objEq] using rd

/-- At any reachable predecessor, a lexical edge below two resolved copy
    roots must descend from the very same marked substitution use. -/
theorem use_eq {p q : Pin} (before : Reach (initial t) s) (fire : step s cut = some u)
    (left : p.resolve s u cut = some a) (right : q.resolve s u cut = some b)
    (lex : binderAt u.erase v = some owner) (ha : a.isPrefixOf v = true) (hb : b.isPrefixOf v = true) :
    p.use = q.use := by
  obtain ⟨am,lm,body,arg,redex⟩ := redex_of_step fire
  obtain ⟨x,px,rfl⟩ := resolved_copy before fire redex p left
  obtain ⟨y,qy,rfl⟩ := resolved_copy before fire redex q right
  obtain ⟨_,atV⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total u lex).1
  have shared := (CopiedSubtreeWires.cell_iff before fire redex x y).mpr
    ⟨lex,SourceMarkWords.address_mem atV,ha,hb⟩
  have eq := CopiedSubtreeWires.same_use_of_wire before fire redex x y shared
  have marks := x.atUse
  rw [eq,y.atUse] at marks
  exact px.symm.trans ((Option.some.inj marks).symm.trans qy)

private theorem entry_of_binding {rows : Bool → Bool → Option (List α)} (yes : BindingChoice.binding rows i j) :
    ∃ w, LampingMarkedWireCheck.Entry rows i j w := by
  cases got : rows i j with
  | none => simp [BindingChoice.binding,got] at yes
  | some ws =>
    obtain ⟨w,mem⟩ := List.exists_mem_of_ne_nil ws (by simpa [BindingChoice.binding,got] using yes)
    exact ⟨w,ws,got,mem⟩

/-- Completeness of the reported table requires both pins to resolve even
    when the selected cell is empty. -/
theorem pins_defined (read : reports t g k ps rows) (i j : Bool) :
    (pin g k.1 i).isSome = true ∧ (pin g k.2 j).isSome = true := by
  obtain ⟨pre,s,cut,u,_,_,_,_,defined,_⟩ := read
  obtain ⟨ws,got⟩ := Option.isSome_iff_exists.mp (defined i j)
  obtain ⟨_,left,tail⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,right,_⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨p,hp,_⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨q,hq,_⟩ := Option.bind_eq_some_iff.mp right
  exact ⟨Option.isSome_iff_exists.mpr ⟨p,hp⟩,Option.isSome_iff_exists.mpr ⟨q,hq⟩⟩

/-- A populated marked cell yields the two actual decoded pins and equality
    of their copying uses. The marked predecessor may follow any source
    history. Closedness of the input is unnecessary. -/
theorem occupied (read : reports t g k ps rows) (yes : BindingChoice.binding rows i j) :
    ∃ p q : Pin, pin g k.1 i = some p ∧ pin g k.2 j = some q ∧ p.use = q.use := by
  obtain ⟨pre,s,cut,u,ran,event,_,_,defined,rfl⟩ := read
  obtain ⟨ws,got⟩ := Option.isSome_iff_exists.mp (defined i j)
  obtain ⟨a,pa,tail⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨b,pb,_⟩ := Option.bind_eq_some_iff.mp tail
  have row : cells g k s u cut i j = some (LampingJoinedPorts.boundRows u.erase
      (fun v _ => a.isPrefixOf v && b.isPrefixOf v)) := by simp [cells,pa,pb]
  obtain ⟨w,entry⟩ := entry_of_binding yes
  obtain ⟨v,owner,_,lex,below⟩ := (DynamicCopySockets.marked_bound_rows row).mp entry
  obtain ⟨p,hp,left⟩ := Option.bind_eq_some_iff.mp pa
  obtain ⟨q,hq,right⟩ := Option.bind_eq_some_iff.mp pb
  exact ⟨p,q,hp,hq,use_eq (FiniteSourceHistory.reach_of_run ran) (DynamicCopySockets.event_step event)
    left right lex (Bool.and_eq_true_iff.mp below).1 (Bool.and_eq_true_iff.mp below).2⟩

/-- A COMM report occupies every cell. Consequently all four native pins
    exist and carry a single common use mark. -/
theorem comm_pins (hit : Selects reports t g k false) :
    ∃ m, ∀ i, (pin g k.1 i).map Pin.use = some m ∧ (pin g k.2 i).map Pin.use = some m := by
  obtain ⟨ps,rows,read,sel⟩ := hit
  have allCells := (((BindingChoice.select_eq_some_iff ..).mp sel).2 false).mpr rfl
  have both (i j : Bool) := occupied read ((allCells i j).mp (Patch.supports_comm i j))
  obtain ⟨p,q,hp,hq,eq⟩ := both false false
  refine ⟨p.use,fun i => ?_⟩
  obtain ⟨l,r,hl,hr,lr⟩ := both i false
  cases Option.some.inj (hr.symm.trans hq)
  obtain ⟨l',r',hl',hr',lr'⟩ := both false i
  cases Option.some.inj (hl'.symm.trans hp)
  exact ⟨by simp [hl,lr,eq],by simp [hr',lr']⟩

theorem no_comm (apart : (pin g k.1 false).map Pin.use ≠ (pin g k.1 true).map Pin.use) :
    ¬ Selects reports t g k false := by
  rintro hit
  obtain ⟨_,same⟩ := comm_pins hit
  exact apart ((same false).1.trans (same true).1.symm)

end S8S10.PortOrigin.CopiedPinSeparation
