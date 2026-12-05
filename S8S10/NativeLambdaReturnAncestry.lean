import S8S10.NativeInputForkBridge

namespace S8S10.PortOrigin.NativeLambdaReturnAncestry

open Schedule (Trace)
open SourceTableSemantics (Fires)
open NativeRetainedFanNames (record key)
open NativeInputForkBridge (Untouched)
open TotalProducerHistory (Tree)
open CompiledSiteNames (Name)
open LampingReadbackConstruction (ForkKey fork)

abbrev copyAction := actionOf .lam .dupNeg false

def slotTag : Nat → Tag
  | 0 | 1 => .lam
  | 2 => .dupPos
  | _ => .dupNeg

private theorem newborn (fire : RefFire o r f u)
    (left : record r f.positiveId f.action.positive = some p)
    (right : record r f.negativeId f.action.negative = some n)
    (patch : TotalProducerHistory.rhs f.action = some net)
    (decl : net.nodes.lookup slot = some tag) :
    record u (f.before.nextId + slot) tag = some (.output f.action slot p n) := by
  have src : u.source? = r.source? :=
    congrArg (fun g => Readback.graphInput? (graphOf g)) fire.initialNet_eq
  have past : u.past = f :: r.past := by cases fire; rfl
  unfold record at left right ⊢
  cases source : r.source? with
  | none => simp [source] at left
  | some term =>
    simp only [source,Option.bind_some] at left right
    rw [src,source]
    have fresh : ¬ f.before.nextId + slot < f.before.nextId := by omega
    simp only [Option.bind_some,CompleteMeetingKeys.vertex,SourcePlacementRecovery.placement,
      fire.initialNet_eq,past,TotalProducerHistory.extract,if_neg fresh]
    simp only [CompleteMeetingKeys.vertex,SourcePlacementRecovery.placement] at left right
    simp [Nat.add_sub_cancel_left,patch,decl,guard,left,right]

/-- All four live outputs carry the same two actual consumed producer
records. Slots 0/1 are the two copied lambdas; 2/3 are binder/body fronts. -/
theorem birth_records (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (edge : Fires R source r f u) (copy : f.action = copyAction) :
    ∃ p n name front,
      record r f.positiveId .lam = some p ∧ record r f.negativeId .dupNeg = some n ∧
      fork n = some (name,front) ∧
      (∀ slot, slot < 4 →
        (f.before.nextId + slot,slotTag slot) ∈ u.net.nodes ∧
        record u (f.before.nextId + slot) (slotTag slot) = some (.output copyAction slot p n)) ∧
      key u (f.before.nextId + 2) .dupPos = some name ∧
      key u (f.before.nextId + 3) .dupNeg = some name := by
  obtain ⟨o,prior,fire⟩ := NativeFanPublicTrace.replay_edge pre edge
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .lam .dupNeg := by
    have h : ActiveAt nativeSignature r.net f.positiveId f.negativeId
        f.action.positive f.action.negative := by cases fire; assumption
    simpa only [copy,copyAction,actionOf] using h
  obtain ⟨p,vertex⟩ := (CompleteMeetingKeys.resident closed prior.steps).mp live.2.1
  have left : record r f.positiveId .lam = some p := by
    simpa [record,RefState.source_of_steps closed prior.steps] using vertex
  obtain ⟨n,name,d,right,decoded,_,_⟩ :=
    (NativeRetainedFanNames.refFire_decodes closed prior.steps fire).1 live.2.2.1 (.inr rfl)
  have outputs : ∀ slot, slot < 4 →
      (f.before.nextId + slot,slotTag slot) ∈ u.net.nodes ∧
      record u (f.before.nextId + slot) (slotTag slot) = some (.output copyAction slot p n) := by
    intro slot bound
    have patch : ∃ net, TotalProducerHistory.rhs f.action = some net ∧
        net.nodes.lookup slot = some (slotTag slot) ∧ (slot,slotTag slot) ∈ net.nodes := by
      rw [copy]
      rcases slot with _ | (_ | (_ | (_ | slot)))
      all_goals first | exact ⟨_,rfl,rfl,by decide⟩ | omega
    obtain ⟨net,rhs,decl,member⟩ := patch
    constructor
    · cases fire with
      | @fire i j a b actual enabled law =>
        have actualRhs := (Lineage.actual_patch a b (o r i j)).trans law
        have same : actual = net := Option.some.inj (actualRhs.symm.trans rhs)
        subst net
        exact FanExchangeGraph.contract_member.mpr (.inr ⟨slot,member,rfl⟩)
    · simpa only [copy] using newborn fire (by simpa only [copy,copyAction,actionOf] using left) (by simpa only [copy,copyAction,actionOf] using right) rhs decl
  refine ⟨p,n,name,d.front,left,right,decoded,outputs,?_,?_⟩
  · have hit : record u (f.before.nextId + 2) .dupPos = some (.output copyAction 2 p n) := (outputs 2 (by decide)).2
    rw [key,hit]
    simp [fork,copyAction,actionOf,decoded]
  · have hit : record u (f.before.nextId + 3) .dupNeg = some (.output copyAction 3 p n) := (outputs 3 (by decide)).2
    rw [key,hit]
    simp [fork,copyAction,actionOf,decoded]

/-- A literal output branch is recoverable from its complete producer
record. This statement does not project to source marks or to ForkKey. -/
theorem branch_injective {p n : Tree Name} {a b : Bool}
    (same : Tree.output copyAction a.toNat p n = .output copyAction b.toNat p n) : a = b := by
  have slots := (Tree.output.inj same).2.1
  cases a <;> cases b <;> simp_all

/-- A sufficient runtime sibling binding: both principals are surviving fronts
of one actual lambda-copy event. Their full incoming copy ancestry may be
arbitrarily nested; no equality of keys is an assumption. -/
theorem return_keys (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (copy : f.action = copyAction)
    (later : Trace (Fires R source) gs u v)
    (binder : Untouched (f.before.nextId + 2) gs)
    (body : Untouched (f.before.nextId + 3) gs) :
    ∃ name, key v (f.before.nextId + 2) .dupPos = some name ∧
      key v (f.before.nextId + 3) .dupNeg = some name := by
  obtain ⟨_,_,name,_,_,_,_,outputs,pos,neg⟩ := birth_records closed pre birth copy
  obtain ⟨o,run⟩ := FiniteNativeReplay.fixed later
  have p := (NativeInputForkBridge.survives run (outputs 2 (by decide)).1 binder).2.1
  have n := (NativeInputForkBridge.survives run (outputs 3 (by decide)).1 body).2.1
  exact ⟨name,(congrArg (fun value => (value.bind fork).map Prod.fst) p).trans pos,
    (congrArg (fun value => (value.bind fork).map Prod.fst) n).trans neg⟩

/-- A genuinely public ANN between these two returned fronts needs no
separate same-key certificate. Public permission is still required. -/
theorem root_equiv_return (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (copy : f.action = copyAction)
    (later : Trace (Fires R source) gs u v)
    (binder : Untouched (f.before.nextId + 2) gs)
    (body : Untouched (f.before.nextId + 3) gs)
    (edge : Fires R source v a w) (ann : a.action = actionOf .dupPos .dupNeg true)
    (positive : a.positiveId = f.before.nextId + 2)
    (negative : a.negativeId = f.before.nextId + 3)
    (ctx : FanContext.Context (Option ForkKey)) :
    NativeCommReachableRoot.Reads v ctx term ↔ NativeCommReachableRoot.Reads w ctx term := by
  obtain ⟨_,pos,neg⟩ := return_keys closed pre birth copy later binder body
  apply NativeFanPublicTrace.root_equiv_step closed ((pre.append (.cons birth .nil)).append later)
    ⟨edge,Or.inl ⟨ann,?_⟩⟩ ctx
  simpa only [positive,negative] using pos.trans neg.symm

abbrev appCopyAction := actionOf .dupPos .app false

/-- The APP return front is native RHS slot 3, with the actual moving
positive fan and passive application as its two complete parents. -/
theorem app_front (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (edge : Fires R source r f u) (copy : f.action = appCopyAction) :
    ∃ p n name front, record r f.positiveId .dupPos = some p ∧
      record r f.negativeId .app = some n ∧ fork p = some (name,front) ∧
      (f.before.nextId + 3,Tag.dupPos) ∈ u.net.nodes ∧
      record u (f.before.nextId + 3) .dupPos = some (.output appCopyAction 3 p n) := by
  obtain ⟨o,prior,fire⟩ := NativeFanPublicTrace.replay_edge pre edge
  have live : ActiveAt nativeSignature r.net f.positiveId f.negativeId .dupPos .app := by
    have h : ActiveAt nativeSignature r.net f.positiveId f.negativeId
        f.action.positive f.action.negative := by cases fire; assumption
    simpa only [copy,appCopyAction,actionOf] using h
  obtain ⟨p,name,d,left,decoded,_,_⟩ :=
    (NativeRetainedFanNames.refFire_decodes closed prior.steps fire).1 live.2.1 (.inl rfl)
  obtain ⟨n,vertex⟩ := (CompleteMeetingKeys.resident closed prior.steps).mp live.2.2.1
  have right : record r f.negativeId .app = some n := by
    simpa [record,RefState.source_of_steps closed prior.steps] using vertex
  have patch : ∃ net, TotalProducerHistory.rhs f.action = some net ∧
      net.nodes.lookup 3 = some Tag.dupPos ∧ (3,Tag.dupPos) ∈ net.nodes := by
    rw [copy]; exact ⟨_,rfl,rfl,by decide⟩
  obtain ⟨net,rhs,decl,member⟩ := patch
  refine ⟨p,n,name,d.front,left,right,decoded,?_,?_⟩
  · cases fire with
    | @fire i j a b actual enabled law =>
      have actualRhs := (Lineage.actual_patch a b (o r i j)).trans law
      have same : actual = net := Option.some.inj (actualRhs.symm.trans rhs)
      subst net
      exact FanExchangeGraph.contract_member.mpr (.inr ⟨3,member,rfl⟩)
  · simpa only [copy] using newborn fire
      (by simpa only [copy,appCopyAction,actionOf] using left)
      (by simpa only [copy,appCopyAction,actionOf] using right) rhs decl

/-- A real APP/LAM return cut: the lambda binder front is the moving
principal of one later APP-copy, and the lambda body front survives.
This recovers the shared lambda-copy parent records from actual firings;
it is not inferred from equality of projected descriptor marks. -/
theorem app_return_ancestry (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (lamCopy : f.action = copyAction)
    (between : Trace (Fires R source) bs u s)
    (appBirth : Fires R source s c z) (appCopy : c.action = appCopyAction)
    (moving : c.positiveId = f.before.nextId + 2)
    (later : Trace (Fires R source) gs z v)
    (binderKept : Untouched (f.before.nextId + 2) bs)
    (bodyKept : Untouched (f.before.nextId + 3) (bs ++ c :: gs))
    (returnKept : Untouched (c.before.nextId + 3) gs) :
    ∃ p n app name front, fork n = some (name,front) ∧
      record v (c.before.nextId + 3) .dupPos =
        some (.output appCopyAction 3 (.output copyAction 2 p n) app) ∧
      record v (f.before.nextId + 3) .dupNeg = some (.output copyAction 3 p n) ∧
      key v (c.before.nextId + 3) .dupPos = some name ∧
      key v (f.before.nextId + 3) .dupNeg = some name := by
  obtain ⟨p,n,name,front,_,_,decoded,outputs,_,_⟩ := birth_records closed pre birth lamCopy
  obtain ⟨ob,walk⟩ := FiniteNativeReplay.fixed between
  have kept : record s (f.before.nextId + 2) .dupPos = record u (f.before.nextId + 2) .dupPos :=
    (NativeInputForkBridge.survives walk (outputs 2 (by decide)).1 binderKept).2.1
  have atMoving : record s c.positiveId .dupPos = some (.output copyAction 2 p n) := by
    rw [moving,kept]
    exact (outputs 2 (by decide)).2
  obtain ⟨parent,app,_,_,atParent,_,_,live,newborn⟩ := app_front closed
    ((pre.append (.cons birth .nil)).append between) appBirth appCopy
  have parentEq : parent = .output copyAction 2 p n := Option.some.inj (atParent.symm.trans atMoving)
  subst parent
  obtain ⟨ol,tail⟩ := FiniteNativeReplay.fixed later
  have savedReturn := (NativeInputForkBridge.survives tail live returnKept).2.1
  have returnRecord := savedReturn.trans newborn
  obtain ⟨ow,whole⟩ := FiniteNativeReplay.fixed (between.append (.cons appBirth later))
  have savedBody : record v (f.before.nextId + 3) .dupNeg = record u (f.before.nextId + 3) .dupNeg :=
    (NativeInputForkBridge.survives whole (outputs 3 (by decide)).1 bodyKept).2.1
  have bodyRecord : record v (f.before.nextId + 3) .dupNeg = some (.output copyAction 3 p n) :=
    savedBody.trans (outputs 3 (by decide)).2
  refine ⟨p,n,app,name,front,decoded,returnRecord,bodyRecord,?_,?_⟩
  · rw [key,returnRecord]
    simp [fork,appCopyAction,copyAction,actionOf,decoded]
  · rw [key,bodyRecord]
    simp [fork,copyAction,actionOf,decoded]

/-- The runtime APP/LAM binding discharges the ANN semantic gate at a
real admitted return. It does not establish the report's permission. -/
theorem root_equiv_app_return (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (lamCopy : f.action = copyAction)
    (between : Trace (Fires R source) bs u s)
    (appBirth : Fires R source s c z) (appCopy : c.action = appCopyAction)
    (moving : c.positiveId = f.before.nextId + 2)
    (later : Trace (Fires R source) gs z v)
    (binderKept : Untouched (f.before.nextId + 2) bs)
    (bodyKept : Untouched (f.before.nextId + 3) (bs ++ c :: gs))
    (returnKept : Untouched (c.before.nextId + 3) gs)
    (edge : Fires R source v a w) (ann : a.action = actionOf .dupPos .dupNeg true)
    (positive : a.positiveId = c.before.nextId + 3)
    (negative : a.negativeId = f.before.nextId + 3)
    (ctx : FanContext.Context (Option ForkKey)) :
    NativeCommReachableRoot.Reads v ctx term ↔ NativeCommReachableRoot.Reads w ctx term := by
  obtain ⟨_,_,_,_,_,_,_,_,pos,neg⟩ := app_return_ancestry closed pre birth lamCopy
    between appBirth appCopy moving later binderKept bodyKept returnKept
  apply NativeFanPublicTrace.root_equiv_step closed
    (((pre.append (.cons birth .nil)).append between).append (.cons appBirth later))
    ⟨edge,Or.inl ⟨ann,?_⟩⟩ ctx
  simpa only [positive,negative] using pos.trans neg.symm

end S8S10.PortOrigin.NativeLambdaReturnAncestry
