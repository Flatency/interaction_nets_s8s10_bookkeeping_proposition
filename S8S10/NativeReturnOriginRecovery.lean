import S8S10.NativeLambdaReturnAncestry

namespace S8S10.PortOrigin.NativeReturnOriginRecovery
open Schedule (Trace)
open SourceTableSemantics (Fires)
open TotalProducerHistory (Tree extract rhs)
open NativeRetainedFanNames (record)
open NativeInputForkBridge (Untouched)
open NativeLambdaReturnAncestry (copyAction appCopyAction)

variable {id : Nat}

/-- Invert a complete producer output. Every newer frame rejected consuming
this resident, so non-consumption is a conclusion of successful extraction. -/
theorem output_history (hit : extract base g history id tag = some (.output action slot p n)) :
    ∃ newer f older patch,
      history = newer ++ f :: older ∧ f.action = action ∧ id = f.before.nextId + slot ∧
      rhs action = some patch ∧ patch.nodes.lookup slot = some tag ∧
      extract base g older f.positiveId action.positive = some p ∧
      extract base g older f.negativeId action.negative = some n ∧ Untouched id newer := by
  induction history with
  | nil =>
    obtain ⟨_,bad,_⟩ := TotalProducerHistory.base_input hit
    cases bad
  | cons f older ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨away,prior⟩ := TotalProducerHistory.old_input old hit
      obtain ⟨newer,birth,earlier,patch,eq,act,num,rule,label,left,right,kept⟩ := ih prior
      refine ⟨f::newer,birth,earlier,patch,by simp [eq],act,num,rule,label,left,right,?_⟩
      intro c mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact away
      · exact kept c mem
    · obtain ⟨patch,x,y,rule,label,left,right,shape⟩ := TotalProducerHistory.born old hit
      have parts := Tree.output.inj shape
      obtain ⟨act,num,rfl,rfl⟩ := parts
      refine ⟨[],f,older,patch,rfl,act.symm,?_,?_,?_,?_,?_,?_⟩
      · omega
      · simpa only [act] using rule
      · simpa only [num] using label
      · simpa only [act] using left
      · simpa only [act] using right
      · intro c mem; cases mem

private theorem split_trace {S L : Type} {E : S → L → S → Prop}
    {xs ys : List L} {f : L} {start finish : S} (path : Trace E (xs ++ f :: ys) start finish) :
    ∃ before after, Trace E xs start before ∧ E before f after ∧ Trace E ys after finish := by
  induction xs generalizing start with
  | nil => cases path with | cons edge tail => exact ⟨_,_,.nil,edge,tail⟩
  | cons x xs ih =>
    cases path with
    | cons edge tail =>
      obtain ⟨before,after,pre,birth,post⟩ := ih tail
      exact ⟨before,after,.cons edge pre,birth,post⟩

private theorem log (path : Trace (Fires R source) fs (refInit A source) r) : r.past = fs.reverse := by
  obtain ⟨o,run⟩ := FiniteNativeReplay.fixed path
  simpa [refInit] using FixedReference.past_of_trace run

private theorem record_extract (closed : source.Closed)
    (path : Trace (Fires R source) fs (refInit A source) r) :
    record r id tag = extract
      (CompiledSiteNames.seed (SourcePlacementRecovery.fromGraph (compileRoot A source)) source)
      (compileRoot A source) r.past id tag := by
  obtain ⟨o,run⟩ := FiniteNativeReplay.fixed path
  unfold record
  rw [RefState.source_of_steps closed run.steps]
  simp only [Option.bind_some,CompleteMeetingKeys.vertex,SourcePlacementRecovery.placement,
    RefState.initialNet_of_steps run.steps]

/-- The output constructor recovers an actual public birth and its exact
suffix from a compiled prefix. No birth frame or survival premise is supplied. -/
theorem output_origin (closed : source.Closed)
    (path : Trace (Fires R source) fs (refInit A source) r)
    (hit : record r id tag = some (.output action slot p n)) :
    ∃ pre post before after f patch,
      fs = pre ++ f :: post ∧ Trace (Fires R source) pre (refInit A source) before ∧
      Fires R source before f after ∧ Trace (Fires R source) post after r ∧
      f.action = action ∧ id = f.before.nextId + slot ∧
      rhs action = some patch ∧ patch.nodes.lookup slot = some tag ∧
      record before f.positiveId action.positive = some p ∧
      record before f.negativeId action.negative = some n ∧ Untouched id post := by
  rw [record_extract closed path] at hit
  obtain ⟨newer,f,older,patch,history,actionEq,num,rule,label,left,right,kept⟩ := output_history hit
  have labels : fs = older.reverse ++ f :: newer.reverse := by
    have reversed := congrArg List.reverse ((log path).symm.trans history)
    simpa only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.singleton_append,List.append_assoc] using reversed
  obtain ⟨before,after,pre,edge,post⟩ := split_trace (labels ▸ path)
  refine ⟨older.reverse,newer.reverse,before,after,f,patch,labels,pre,edge,post,
    actionEq,num,rule,label,?_,?_,?_⟩
  · rw [record_extract closed pre,log pre,List.reverse_reverse]
    exact left
  · rw [record_extract closed pre,log pre,List.reverse_reverse]
    exact right
  · intro c mem
    exact kept c (List.mem_reverse.mp mem)

/-- A live positive front born from lambda-copy must be slot 2; the
branch is inferred from the native RHS rather than required in the descriptor. -/
theorem lambda_positive_slot (rule : rhs copyAction = some patch)
    (label : patch.nodes.lookup slot = some Tag.dupPos) : slot = 2 := by
  obtain ⟨before,after,table,_⟩ := List.lookup_eq_some_iff.mp label
  have mem : (slot,Tag.dupPos) ∈ patch.nodes := by rw [table]; simp
  cases rule
  change (slot,Tag.dupPos) ∈ [(0,Tag.lam),(1,Tag.lam),(2,Tag.dupPos),(3,Tag.dupNeg)] at mem
  simpa using mem

/-- A direct APP-return record with a lambda-copy parent recovers both
actual public firings, their connection, and the two survivor intervals.
The lambda output slot is an arbitrary input index and is proved to be 2. -/
theorem positive_return_path (closed : source.Closed)
    (path : Trace (Fires R source) fs (refInit A source) v)
    (hit : record v positive .dupPos =
      some (.output appCopyAction 3 (.output copyAction lambdaSlot p n) app)) :
    lambdaSlot = 2 ∧
    ∃ pre between later r u s z f c,
      fs = pre ++ f :: (between ++ c :: later) ∧
      Trace (Fires R source) pre (refInit A source) r ∧ Fires R source r f u ∧
      Trace (Fires R source) between u s ∧ Fires R source s c z ∧
      Trace (Fires R source) later z v ∧
      f.action = copyAction ∧ c.action = appCopyAction ∧
      c.positiveId = f.before.nextId + 2 ∧ positive = c.before.nextId + 3 ∧
      record r f.positiveId .lam = some p ∧ record r f.negativeId .dupNeg = some n ∧
      Untouched (f.before.nextId + 2) between ∧ Untouched positive later := by
  obtain ⟨beforeApp,later,s,z,c,patch,outer,preApp,appFire,tail,appAction,pos,_,_,parent,_,saved⟩ :=
    output_origin closed path hit
  obtain ⟨pre,between,r,u,f,lamPatch,inner,preLam,lamFire,middle,lamAction,moving,rule,label,left,right,binder⟩ :=
    output_origin closed preApp parent
  have branch : lambdaSlot = 2 := lambda_positive_slot rule label
  subst lambdaSlot
  refine ⟨rfl,pre,between,later,r,u,s,z,f,c,?_,preLam,lamFire,middle,appFire,tail,
    lamAction,appAction,moving,pos,left,right,?_,saved⟩
  · simp only [outer,inner,List.append_assoc,List.cons_append]
  · simpa only [moving] using binder

/-- Equal complete records cannot be consumed and recreated later, even
when a physical handle is reused. This uses linear producer freshness. -/
theorem history_survival_back (inj : TotalProducerHistory.InjectiveOn g base)
    (first : extract base g older i tag = some tree)
    (last : extract base g (newer ++ older) j other = some tree) :
    i = j ∧ tag = other ∧ Untouched i newer := by
  induction newer with
  | nil =>
    obtain ⟨ids,tags⟩ := TotalProducerHistory.unique inj first last
    exact ⟨ids,tags,fun f mem => by cases mem⟩
  | cons f newer ih =>
    by_cases old : j < f.before.nextId
    · obtain ⟨away,prior⟩ := TotalProducerHistory.old_input old last
      obtain ⟨ids,tags,kept⟩ := ih prior
      refine ⟨ids,tags,?_⟩
      intro c mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simpa only [ids] using away
      · exact kept c mem
    · obtain ⟨_,p,n,_,_,parent,_,shape⟩ := TotalProducerHistory.born old last
      rw [shape] at first
      exact False.elim (TotalProducerHistory.fresh inj parent
        (TotalProducerHistory.used_append (TotalProducerHistory.used_output first) newer))

/-- Backwards survival on the actual public continuation. Neither physical
identity nor absence of principal consumption is assumed. -/
theorem record_survival_back (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (later : Trace (Fires R source) gs r v)
    (first : record r i tag = some tree) (last : record v j other = some tree) :
    i = j ∧ tag = other ∧ Untouched i gs := by
  rw [record_extract closed pre] at first
  rw [record_extract closed (pre.append later)] at last
  obtain ⟨o,run⟩ := FiniteNativeReplay.fixed later
  rw [FixedReference.past_of_trace run] at last
  obtain ⟨ids,tags,kept⟩ := history_survival_back
    (fun _ _ x y => CompiledSiteNames.seed_injective x y) first last
  exact ⟨ids,tags,fun c mem => kept c (List.mem_reverse.mpr mem)⟩

theorem lambda_negative_slot (rule : rhs copyAction = some patch)
    (label : patch.nodes.lookup slot = some Tag.dupNeg) : slot = 3 := by
  obtain ⟨before,after,table,_⟩ := List.lookup_eq_some_iff.mp label
  have mem : (slot,Tag.dupNeg) ∈ patch.nodes := by rw [table]; simp
  cases rule
  change (slot,Tag.dupNeg) ∈ [(0,Tag.lam),(1,Tag.lam),(2,Tag.dupPos),(3,Tag.dupNeg)] at mem
  simpa using mem

/-- Both sides of a one-level structural producer descriptor recover the
entire runtime cut used by app_return_ancestry. The two lambda slots, both
actual births, connection IDs, and all three survival constraints are outputs. -/
theorem return_site (closed : source.Closed)
    (path : Trace (Fires R source) fs (refInit A source) v)
    (positiveRecord : record v positive .dupPos =
      some (.output appCopyAction 3 (.output copyAction lambdaSlot p n) app))
    (negativeRecord : record v negative .dupNeg = some (.output copyAction bodySlot p n)) :
    lambdaSlot = 2 ∧ bodySlot = 3 ∧
    ∃ pre between later r u s z f c,
      fs = pre ++ f :: (between ++ c :: later) ∧
      Trace (Fires R source) pre (refInit A source) r ∧ Fires R source r f u ∧
      Trace (Fires R source) between u s ∧ Fires R source s c z ∧
      Trace (Fires R source) later z v ∧ f.action = copyAction ∧ c.action = appCopyAction ∧
      c.positiveId = f.before.nextId + 2 ∧ positive = c.before.nextId + 3 ∧
      negative = f.before.nextId + 3 ∧
      Untouched (f.before.nextId + 2) between ∧
      Untouched (f.before.nextId + 3) (between ++ c :: later) ∧ Untouched positive later := by
  obtain ⟨branch,pre,between,later,r,u,s,z,f,c,labels,preLam,lamFire,middle,appFire,tail,
    lamAction,appAction,moving,pos,left,right,binder,saved⟩ := positive_return_path closed path positiveRecord
  obtain ⟨_,_,_,_,_,patch,_,_,_,_,_,_,rule,label,_⟩ := output_origin closed path negativeRecord
  have body : bodySlot = 3 := lambda_negative_slot rule label
  subst bodySlot
  obtain ⟨p',n',_,_,left',right',_,outputs,_,_⟩ :=
    NativeLambdaReturnAncestry.birth_records closed preLam lamFire lamAction
  have pEq : p' = p := Option.some.inj (left'.symm.trans left)
  have nEq : n' = n := Option.some.inj (right'.symm.trans right)
  subst p'; subst n'
  have birthRecord : record u (f.before.nextId + 3) .dupNeg = some (.output copyAction 3 p n) :=
    (outputs 3 (by decide)).2
  obtain ⟨neg,_,bodyKept⟩ := record_survival_back closed
    (preLam.append (.cons lamFire .nil)) (middle.append (.cons appFire tail)) birthRecord negativeRecord
  exact ⟨branch,rfl,pre,between,later,r,u,s,z,f,c,labels,preLam,lamFire,middle,appFire,tail,
    lamAction,appAction,moving,pos,neg.symm,binder,bodyKept,saved⟩

/-- A deliberately narrow producer descriptor: one APP return, with both
sides referring to the same lambda-copy parent pair. No runtime frames,
lambda branch numbers, key equality, source cells, or permission appear here.
The shared parent pair is extra provenance beyond the projected fromKey
focus; no implication from that focus alone is claimed. -/
def DirectReturn (r : RefState) (positive negative : Nat) : Prop :=
  ∃ p n app lambdaSlot bodySlot,
    record r positive .dupPos = some (.output appCopyAction 3 (.output copyAction lambdaSlot p n) app) ∧
    record r negative .dupNeg = some (.output copyAction bodySlot p n)

/-- Apply the existing runtime ancestry theorem after recovering its
entire scene from the structural descriptor on an actual compiled prefix. -/
theorem keys_of_descriptor (closed : source.Closed)
    (path : Trace (Fires R source) fs (refInit A source) v)
    (shape : DirectReturn v positive negative) :
    ∃ name, NativeRetainedFanNames.key v positive .dupPos = some name ∧
      NativeRetainedFanNames.key v negative .dupNeg = some name := by
  obtain ⟨p,n,app,lambdaSlot,bodySlot,posRecord,negRecord⟩ := shape
  obtain ⟨_,_,pre,between,later,r,u,s,z,f,c,_,preLam,lamFire,middle,appFire,tail,
    lamAction,appAction,moving,pos,neg,binder,body,saved⟩ := return_site closed path posRecord negRecord
  obtain ⟨_,_,_,name,_,_,_,_,pk,nk⟩ := NativeLambdaReturnAncestry.app_return_ancestry
    closed preLam lamFire lamAction middle appFire appAction moving tail binder body
    (pos ▸ saved)
  exact ⟨name,pos.symm ▸ pk,neg.symm ▸ nk⟩

/-- Permission remains the original public firing premise. Only the ANN
semantic gate is discharged by the recovered structural return scene. -/
theorem root_equiv (closed : source.Closed)
    (path : Trace (Fires R source) fs (refInit A source) v)
    (edge : Fires R source v f w) (ann : f.action = actionOf .dupPos .dupNeg true)
    (shape : DirectReturn v f.positiveId f.negativeId)
    (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    NativeCommReachableRoot.Reads v ctx value ↔ NativeCommReachableRoot.Reads w ctx value := by
  obtain ⟨_,positive,negative⟩ := keys_of_descriptor closed path shape
  exact NativeFanPublicTrace.root_equiv_step closed path
    ⟨edge,Or.inl ⟨ann,positive.trans negative.symm⟩⟩ ctx

end S8S10.PortOrigin.NativeReturnOriginRecovery
