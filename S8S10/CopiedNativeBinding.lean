import S8S10.CopiedReturnDecisions
import S8S10.CopiedNativeGeometry
import S8S10.CopiedNativeRequests

namespace S8S10.PortOrigin.CopiedNativeBinding

open Development (Mark)
open NativeBinderSocketRead (Arms)
open SourceReportSchedules (Selects)
open BindingChoice (binding select)
open GroupedRequestOrigins (History Request)
open FrozenSocketOrigins (Object Origin birth locate)
open CopiedNativeRequests (Single Agrees)
open DynamicCopySockets (Pin pin)

/-- Read the two endpoints of a populated native cell. The variable must
    have the binder in this row as its unique owner in the same snapshot. -/
theorem occupied {a : Arms} (hit : binding (a.cells owner) i j) :
    ∃ b ∈ a.binders.get i, ∃ x ∈ a.variables.get j, a.accepts x = true ∧ owner x = some b := by
  unfold binding Arms.cells at hit
  simp only [Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem] at hit
  obtain ⟨pair,member⟩ := hit
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp member
  obtain ⟨x,hx,ok⟩ := List.mem_filterMap.mp mem
  split at ok <;> try contradiction
  exact ⟨b,hb,x,hx,(Bool.and_eq_true_iff.mp (by assumption)).1,
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (by assumption)).2⟩

/-- A COMM on two disjoint binder rows requires two distinct accepted
    variables in each column, irrespective of the chosen source history. -/
theorem comm_needs_two {a : Arms} (apart : ∀ b ∈ a.binders.first, b ∉ a.binders.second)
    (pick : select (a.cells owner) = some false) (j : Bool) :
    ∃ x ∈ a.variables.get j, ∃ y ∈ a.variables.get j, a.accepts x = true ∧ a.accepts y = true ∧ x ≠ y := by
  have full_ := (((BindingChoice.select_eq_some_iff ..).mp pick).2 false).mpr rfl
  obtain ⟨p,inP,x,hx,okX,ownX⟩ := occupied ((full_ false j).mp (Patch.supports_comm false j))
  obtain ⟨n,inN,y,hy,okY,ownY⟩ := occupied ((full_ true j).mp (Patch.supports_comm true j))
  refine ⟨x,hx,y,hy,okX,okY,?_⟩
  rintro rfl
  exact apart p inP (Option.some.inj (ownY.symm.trans ownX) ▸ inN)

theorem direct_no_comm (decoded : NativeBinderSocketRead.decode t g k = some a)
    (apart : ∀ b ∈ a.binders.first, b ∉ a.binders.second)
    (one : ∀ x ∈ a.variables.get j, ∀ y ∈ a.variables.get j, a.accepts x = true → a.accepts y = true → x = y) :
    ¬ Selects NativeBinderSocketRead.computed t g k false := by
  rintro ⟨xs,w,⟨_,arms,st,hit,_,obs⟩,pick⟩
  cases Option.some.inj (decoded.symm.trans hit)
  unfold NativeBinderSocketRead.observe at obs
  split at obs <;> try contradiction
  cases obs
  obtain ⟨x,hx,y,hy,okX,okY,ne⟩ := comm_needs_two apart pick j
  exact ne (one x hx y hy okX okY)

private def singleObject : Object → Prop
  | .node _ h => Single h
  | .splitter q => Single q.owner

private theorem copied_object (born : birth a slot p n = some (.object obj)) :
    ∃ original q b, (if a.positive == .dupPos then n else p) = .object original ∧
      (if a.positive == .dupPos then p else n).request = some q ∧ obj = original.copied q b := by
  unfold birth at born
  dsimp only at born
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp born
  obtain ⟨q,atQ,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i passive eq
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨way,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases way with
  | front => cases h
  | copy b =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨_,_,_,eq,atQ,rfl⟩

private theorem single_copy (original : Object) (one : singleObject original) (agree : Agrees q f) (b : Bool) :
    singleObject (original.copied q b) := by
  cases original <;> exact CopiedNativeRequests.through agree _ one b

private theorem application (frozen : locate g tree = some (.object obj))
    (dyn : DynamicCopySockets.application g tree = some m) : singleObject obj := by
  induction tree generalizing m obj with
  | input name =>
    cases name with
    | fork | lambda => cases dyn
    | application p =>
      obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp frozen
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h; trivial
  | output a k l r ih ij =>
    obtain ⟨po,hp,h⟩ := Option.bind_eq_some_iff.mp frozen
    obtain ⟨ne,hn,born⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨original,q,b,passive,moving,rfl⟩ := copied_object born
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp dyn
    have valid : (a == actionOf .dupPos .app false || a == actionOf .lapp .dupNeg false) = true := by
      by_cases yes : (a == actionOf .dupPos .app false || a == actionOf .lapp .dupNeg false) = true
      · exact yes
      · simp [guard,yes] at ok
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨way,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases way with
    | front => contradiction
    | copy arm =>
      simp only [Bool.or_eq_true,beq_iff_eq] at valid
      rcases valid with rfl | rfl
      · change ((DynamicCopySockets.request g l).bind fun f => (DynamicCopySockets.application g r).bind
          fun v => some (Lineage.inserted (f.uses.get arm) v)) = some m at h
        obtain ⟨_,req,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,app,_⟩ := Option.bind_eq_some_iff.mp h
        exact single_copy _ (ij (hn.trans (congrArg some passive)) app)
          (CopiedNativeRequests.request hp moving req) b
      · change ((DynamicCopySockets.request g r).bind fun f => (DynamicCopySockets.application g l).bind
          fun v => some (Lineage.inserted (f.uses.get arm) v)) = some m at h
        obtain ⟨_,req,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,app,_⟩ := Option.bind_eq_some_iff.mp h
        exact single_copy _ (ih (hp.trans (congrArg some passive)) app)
          (CopiedNativeRequests.request hn moving req) b

private theorem focused (frozen : locate g tree = some (.object obj))
    (dyn : DynamicCopySockets.focus g tree tag aux = some v) : singleObject obj := by
  cases tag <;> rcases aux with _ | (_ | _) <;> try contradiction
  all_goals
    obtain ⟨l,dec,h⟩ := Option.bind_eq_some_iff.mp dyn
    first | exact application frozen dec | cases obj <;> exact CopiedNativeRequests.single_object frozen dec

private theorem front_data (frozen : locate g tree = some (.front obj aux q))
    (dyn : pin g tree i = some p) :
    singleObject obj ∧ ∃ f, Agrees q f ∧ f.uses.first.origin ≠ f.uses.second.origin := by
  cases tree with
  | input => contradiction
  | output a slot pos neg =>
    obtain ⟨⟨left,k,bs⟩,lay,h⟩ := Option.bind_eq_some_iff.mp dyn
    obtain ⟨f,df,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,fc,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp frozen
    obtain ⟨y,hy,born⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ob,old,passive,moving,e⟩ := CopiedNativeRequests.front born lay
    cases e
    have atOb : locate g (if left then neg else pos) = some (.object obj) := by
      rw [← passive]; cases left <;> assumption
    have whole : DynamicCopySockets.request g (.output a slot pos neg) = some (DynamicCopySockets.reorder f bs) := by
      cases left <;> (simp only [Bool.false_eq_true,if_false,if_true] at df; simp [DynamicCopySockets.request,lay,df])
    exact ⟨focused atOb fc,_,CopiedNativeRequests.request frozen rfl whole,CopiedPinOrigins.request_origins whole⟩

private theorem singleton_arms {q : Request} (h : History) (one : Single h) (agree : Agrees q f)
    (apart : f.uses.first.origin ≠ f.uses.second.origin) :
    ∃ x y, (q.through false h).marks = [x] ∧ (q.through true h).marks = [y] ∧ x ≠ y := by
  obtain ⟨c,hc⟩ := agree.1.marks
  obtain ⟨m,hm⟩ := (CopiedNativeRequests.single_base q h one).marks
  let use_ (b : Bool) : Mark := ⟨(f.uses.get b).origin,c.copies⟩
  have arm (b : Bool) : (q.through b h).marks = [Lineage.inserted (use_ b) m] := by
    rw [GroupedRequestOrigins.through_marks_single q b hc hm,agree.2 b]
    rfl
  refine ⟨_,_,arm false,arm true,fun eq => apart ?_⟩
  have uses := (CopiedSourceBinder.inserted_injective (use_ false) (use_ true) m).mp eq
  change (use_ false).origin = (use_ true).origin
  exact congrArg Mark.origin uses

/-- Successful native and copied pins force singleton columns and
    disjoint singleton binder rows. Their actual copy marks can differ
    across the two parsers, which does not affect cardinality. -/
theorem native_arms (dec : NativeBinderSocketRead.decode t g k = some a)
    (pos : pin g k.1 i = some p) (neg : pin g k.2 j = some n) :
    (∃ x y, a.binders.first = [x] ∧ a.binders.second = [y] ∧ x ≠ y) ∧
    ∀ side, ∃ v, a.variables.get side = [v] := by
  obtain ⟨fork,aux,q,hist,child,v,hl,hr,small,_,_,vs⟩ := CopiedNativeGeometry.native_shape pos neg dec
  obtain ⟨one,_,ag,apart⟩ := front_data hl pos
  obtain ⟨on,_,cg,sep⟩ := front_data hr neg
  obtain ⟨x,y,l,r,ne⟩ := singleton_arms _ one ag apart
  obtain ⟨u,w,fst,snd,_⟩ := singleton_arms _ on cg sep
  have shape := dec
  simp only [NativeBinderSocketRead.decode,hl,hr,NativeBinderSocketRead.positive,small,guard,if_true,vs,
    bind,Option.bind,Option.pure_def,Option.some.injEq] at shape
  constructor
  · exact ⟨x,y,(congrArg (fun (a : Arms) => a.binders.first) shape).symm.trans l,
      (congrArg (fun (a : Arms) => a.binders.second) shape).symm.trans r,ne⟩
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp vs
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    have eq := Option.some.inj h
    intro b
    rw [← eq]
    cases b
    · change ∃ v', (v.through false hist).marks.map _ = [v']
      rw [fst]; exact ⟨_,rfl⟩
    · change ∃ v', (v.through true hist).marks.map _ = [v']
      rw [snd]; exact ⟨_,rfl⟩

/-- No direct native COMM on any finite script can coexist with a
    complete copied report, even when the two reports use different scripts. -/
theorem no_native_comm (copied : CopiedProducerReports.reports t g k ps w) :
    ¬ Selects NativeBinderSocketRead.computed t g k false := by
  obtain ⟨⟨_,pos⟩,_,neg⟩ := CopiedNativeGeometry.report_pins copied false false
  intro rd
  obtain ⟨_,_,⟨_,a,_,dec,_⟩,_⟩ := show Selects NativeBinderSocketRead.computed t g k false from rd
  obtain ⟨⟨x,y,hx,hy,ne⟩,cols⟩ := native_arms dec pos neg
  obtain ⟨v,col⟩ := cols false
  apply direct_no_comm (j := false) dec _ _ rd
  · intro b hb hb'
    exact ne ((List.mem_singleton.mp (hx ▸ hb)).symm.trans (List.mem_singleton.mp (hy ▸ hb')))
  · intro b hb c hc _ _
    exact (List.mem_singleton.mp (col ▸ hb)).trans (List.mem_singleton.mp (col ▸ hc)).symm

theorem no_binder_comm (copied : CopiedProducerReports.reports t g k ps w) :
    ¬ Selects BinderSocketBirth.combined t g k false := by
  rintro ⟨xs,rows,native | birth_,sel⟩
  · exact no_native_comm copied ⟨xs,rows,native,sel⟩
  · obtain ⟨_,p,_,_,_,found,_⟩ := birth_
    rw [(CopiedNativeGeometry.excludes copied).2] at found
    contradiction

end S8S10.PortOrigin.CopiedNativeBinding
