import S8S10.ReturnSocketGeometry
import S8S10.CompleteMeetingKeys
import S8S10.NativeReturnOriginRecovery

namespace S8S10.PortOrigin.NativeReturnHeadInversion
open FrozenSocketOrigins (Object Origin locate birth)
open SocketCausality (Tree feasible)
open GroupedRequestOrigins (History Request)

variable {id : Nat}

private theorem guard_true {test : Bool} {u : Unit}
    (hit : (guard (test = true) : Option Unit) = some u) : test = true := by
  cases test <;> simp_all [guard]

private theorem birth_node_tag
    (left : ∀ obj h, l = .object (.node obj h) → obj = a.positive)
    (right : ∀ obj h, r = .object (.node obj h) → obj = a.negative)
    (node : ((nativeRhs (a.pairing.getD false) a.positive a.negative).bind
      (fun net => net.nodes.lookup slot)) = some tag)
    (hit : birth a slot l r = some (.object (.node obj h))) : obj = tag := by
  unfold birth at hit
  dsimp only at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨q,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  split at hit <;> try contradiction
  rename_i passive atPassive
  obtain ⟨net,rule,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨way,route,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases way with
  | front => cases hit
  | copy b =>
    obtain ⟨_,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases passive with
    | splitter => cases hit
    | node object history =>
      cases hit
      have same : obj = (if a.positive == .dupPos then a.negative else a.positive) := by
        cases side : a.positive == Tag.dupPos
        · exact left _ _ (by simpa [side] using atPassive)
        · exact right _ _ (by simpa [side] using atPassive)
      have checked := (Bool.and_eq_true_iff.mp (guard_true ok)).1
      have back := beq_iff_eq.mp checked
      unfold CopiedSocketSources.backward at back
      obtain ⟨_,label,_⟩ := Option.bind_eq_some_iff.mp back
      have lab := beq_iff_eq.mp (guard_true label)
      have actual : net.nodes.lookup slot = some tag := by simpa only [rule,Option.bind_some] using node
      exact same.trans (Option.some.inj (lab.symm.trans actual))

/-- A successfully decoded syntax object keeps its actual feasible native
node tag, including after copying. This uses producer structure, not marks. -/
theorem object_tag (ok : feasible g tree tag = true)
    (hit : locate g tree = some (.object (.node obj h))) : obj = tag := by
  induction tree generalizing tag obj h with
  | input name =>
    obtain ⟨⟨id,t⟩,resolved,rest⟩ := Option.bind_eq_some_iff.mp hit
    have same : t = tag := by simpa [feasible,resolved] using ok
    cases name with
    | lambda | application =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      cases rest
      exact same
    | fork =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      cases rest
  | output a slot p n ihp ihn =>
    simp only [feasible,Bool.and_eq_true] at ok
    obtain ⟨⟨node,left⟩,right⟩ := ok
    obtain ⟨l,hl,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨r,hr,born⟩ := Option.bind_eq_some_iff.mp rest
    apply birth_node_tag (fun obj h eq => ihp left (hl.trans (congrArg some eq)))
      (fun obj h eq => ihn right (hr.trans (congrArg some eq))) (beq_iff_eq.mp node) born

private theorem birth_front (hit : birth a slot l r = some (.front obj aux q)) :
    ∃ bs, (a.positive == .dupPos || a.negative == .dupNeg) = true ∧
      PropagatedSocket.frontLayout a slot = some (a.positive == .dupPos,aux,bs) ∧
      (if a.positive == .dupPos then r else l) = .object obj := by
  unfold birth at hit
  dsimp only at hit
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i passive eo
  obtain ⟨rhs,patch,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨way,route,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases way with
  | copy bit => obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest; cases rest
  | front j bs =>
    cases rest
    exact ⟨bs,guard_true ok,by simp only [PropagatedSocket.frontLayout,guard_true ok,patch,bind,Option.bind,route,guard]; rfl,eo⟩

/-- Successful front decoding retains an actual output constructor and
its passive producer. No source-address inversion is performed. -/
theorem front_constructor (hit : locate g tree = some (.front obj aux q)) :
    ∃ a slot p n l r bs, tree = .output a slot p n ∧
      locate g p = some l ∧ locate g n = some r ∧
      (a.positive == .dupPos || a.negative == .dupNeg) = true ∧
      PropagatedSocket.frontLayout a slot = some (a.positive == .dupPos,aux,bs) ∧
      (if a.positive == .dupPos then r else l) = .object obj := by
  cases tree with
  | input name =>
    obtain ⟨⟨id,t⟩,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    cases name with
    | lambda | application => obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest; cases rest
    | fork =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      cases rest
  | output a slot p n =>
    obtain ⟨l,left,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨r,right,born⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨bs,dup,layout,passive⟩ := birth_front born
    exact ⟨a,slot,p,n,l,r,bs,rfl,left,right,dup,layout,passive⟩

private theorem app_slot (node : ((nativeRhs bit .dupPos .app).bind
    (fun net => net.nodes.lookup slot)) = some Tag.dupPos) : slot = 3 := by
  have label : [(0,Tag.app),(1,Tag.app),(2,Tag.dupNeg),(3,Tag.dupPos)].lookup slot = some Tag.dupPos := node
  obtain ⟨before,after,table,_⟩ := List.lookup_eq_some_iff.mp label
  have mem : (slot,Tag.dupPos) ∈ [(0,Tag.app),(1,Tag.app),(2,Tag.dupNeg),(3,Tag.dupPos)] := by rw [table]; simp
  simpa using mem

/-- The positive APP-return origin plus feasibility forces its outer
native output to have DUP+/APP tags and slot 3. Pairing metadata is left
explicit until the key is tied to an actual history. -/
theorem app_front (ok : feasible g tree .dupPos = true)
    (hit : locate g tree = some (.front (.node .app h) 1 q)) :
    ∃ a moving app, tree = .output a 3 moving app ∧
      a.positive = .dupPos ∧ a.negative = .app ∧
      locate g app = some (.object (.node .app h)) := by
  obtain ⟨a,slot,p,n,l,r,_,rfl,left,right,_,_,passive⟩ := front_constructor hit
  simp only [feasible,Bool.and_eq_true] at ok
  obtain ⟨⟨node,lp⟩,rn⟩ := ok
  have node := beq_iff_eq.mp node
  change ((nativeRhs (a.pairing.getD false) a.positive a.negative).bind (fun net => net.nodes.lookup slot)) = _ at node
  cases side : a.positive == Tag.dupPos with
  | false =>
    have origin : locate g p = some (.object (.node .app h)) :=
      left.trans (congrArg some (by simpa [side] using passive))
    have tag : a.positive = .app := (object_tag lp origin).symm
    rw [tag] at node
    change (none : Option Tag) = some Tag.dupPos at node
    cases node
  | true =>
    have pos : a.positive = .dupPos := beq_iff_eq.mp side
    have origin : locate g n = some (.object (.node .app h)) :=
      right.trans (congrArg some (by simpa [side] using passive))
    have neg : a.negative = .app := (object_tag rn origin).symm
    have slotEq : slot = 3 := app_slot (by simpa only [pos,neg] using node)
    subst slot
    exact ⟨a,p,n,rfl,pos,neg,origin⟩

/-- The matching negative body-return origin forces the lambda-copy
outer tags and its body-front slot 3. No equality with the positive
producer's earlier lambda parents is concluded here. -/
theorem lambda_front (ok : feasible g tree .dupNeg = true)
    (hit : locate g tree = some (.front (.node .lam h) 1 q)) :
    ∃ a lam request, tree = .output a 3 lam request ∧
      a.positive = .lam ∧ a.negative = .dupNeg ∧
      locate g lam = some (.object (.node .lam h)) := by
  obtain ⟨a,slot,p,n,l,r,_,rfl,left,right,dup,_,passive⟩ := front_constructor hit
  simp only [feasible,Bool.and_eq_true] at ok
  obtain ⟨⟨node,lp⟩,rn⟩ := ok
  have node := beq_iff_eq.mp node
  change ((nativeRhs (a.pairing.getD false) a.positive a.negative).bind (fun net => net.nodes.lookup slot)) = _ at node
  cases side : a.positive == Tag.dupPos with
  | true =>
    have pos : a.positive = .dupPos := beq_iff_eq.mp side
    have origin : locate g n = some (.object (.node .lam h)) :=
      right.trans (congrArg some (by simpa [side] using passive))
    have tag : a.negative = .lam := (object_tag rn origin).symm
    rw [pos,tag] at node
    change (none : Option Tag) = some Tag.dupNeg at node
    cases node
  | false =>
    have neg : a.negative = .dupNeg := beq_iff_eq.mp (by simpa [side] using dup)
    have origin : locate g p = some (.object (.node .lam h)) :=
      left.trans (congrArg some (by simpa [side] using passive))
    have pos : a.positive = .lam := (object_tag lp origin).symm
    have label : [(0,Tag.lam),(1,Tag.lam),(2,Tag.dupPos),(3,Tag.dupNeg)].lookup slot = some Tag.dupNeg := by
      simpa only [pos,neg] using node
    obtain ⟨before,after,table,_⟩ := List.lookup_eq_some_iff.mp label
    have mem : (slot,Tag.dupNeg) ∈ [(0,Tag.lam),(1,Tag.lam),(2,Tag.dupPos),(3,Tag.dupNeg)] := by rw [table]; simp
    have slotEq : slot = 3 := by simpa using mem
    subst slot
    exact ⟨a,p,n,rfl,pos,neg,origin⟩

private def Canonical (a : Action) : Prop :=
  a = actionOf a.positive a.negative (a.pairing.getD false)

private theorem canonical_action (a b : Tag) (bit : Bool) : Canonical (actionOf a b bit) := by
  cases a <;> cases b <;> cases bit <;> rfl

private theorem public_frames (path : Schedule.Trace (SourceTableSemantics.Fires R source) fs (refInit A source) r) :
    ∀ f ∈ r.past, Canonical f.action := by
  have go {s u labels} (run : Schedule.Trace (SourceTableSemantics.Fires R source) labels s u) :
      (∀ f ∈ s.past, Canonical f.action) → ∀ f ∈ u.past, Canonical f.action := by
    induction run with
    | nil => exact fun h => h
    | cons edge tail ih =>
      intro prior
      apply ih
      obtain ⟨bit,fire⟩ := edge.1
      cases fire
      intro f mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact canonical_action _ _ _
      · exact prior _ old
  exact go path (fun f mem => by cases mem)

private theorem extracted_canonical
    (frames : ∀ f ∈ fs, Canonical f.action)
    (hit : SocketCausality.extract g fs id tag = some (.output a slot p n)) : Canonical a := by
  induction fs with
  | nil => obtain ⟨_,bad,_⟩ := SocketCausality.base_input hit; cases bad
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · exact ih (fun c mem => frames c (.tail _ mem)) (SocketCausality.old_input old hit).2
    · obtain ⟨_,_,_,_,_,_,_,shape⟩ := SocketCausality.born old hit
      cases shape
      exact frames f (.head _)

/-- The original successful fromKey on an actual public prefix determines
both outer producers: APP return slot 3 and lambda body slot 3. Their
inner shared parent correspondence remains separate. -/
theorem actual_heads
    (path : Schedule.Trace (SourceTableSemantics.Fires R source) fs (refInit A source) r)
    (named : ProducerBindingTransport.key r positive negative = some k)
    (found : MultiOwnerBodyReturn.fromKey source r.initialNet k = some focus) :
    ∃ moving app lam request,
      k.1 = .output NativeLambdaReturnAncestry.appCopyAction 3 moving app ∧
      k.2 = .output NativeLambdaReturnAncestry.copyAction 3 lam request := by
  obtain ⟨ap,lh,q,v,posOrigin,negOrigin,_⟩ := ReturnSocketGeometry.key_data found
  obtain ⟨posRecord,negRecord⟩ := ProducerBindingTransport.key_iff.mp named
  obtain ⟨a,moving,app,pos,posTag,appTag,_⟩ := app_front
    (SocketCausality.feasible_of_extract posRecord) posOrigin
  obtain ⟨b,lam,request,neg,lamTag,negTag,_⟩ := lambda_front
    (SocketCausality.feasible_of_extract negRecord) negOrigin
  have ca := extracted_canonical (public_frames path) (posRecord.trans (congrArg some pos))
  have cb := extracted_canonical (public_frames path) (negRecord.trans (congrArg some neg))
  have appAction : a = NativeLambdaReturnAncestry.appCopyAction := by
    simpa only [Canonical,posTag,appTag,actionOf,NativeLambdaReturnAncestry.appCopyAction] using ca
  have lamAction : b = NativeLambdaReturnAncestry.copyAction := by
    simpa only [Canonical,lamTag,negTag,actionOf,NativeLambdaReturnAncestry.copyAction] using cb
  exact ⟨moving,app,lam,request,appAction ▸ pos,lamAction ▸ neg⟩

/-- The old interpretation preserves every outer output constructor.
A successful output cannot have arisen by interpreting a complete input. -/
theorem legacy_output (hit : CompleteMeetingKeys.legacy A source g tree = some (.output a slot p n)) :
    ∃ left right, tree = .output a slot left right ∧
      CompleteMeetingKeys.legacy A source g left = some p ∧
      CompleteMeetingKeys.legacy A source g right = some n := by
  cases tree with
  | input name =>
    obtain ⟨⟨id,tag⟩,_,seed⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,bad,_⟩ := SocketCausality.base_input seed
    cases bad
  | output b j l r =>
    obtain ⟨pl,left,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨nr,right,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest
    exact ⟨l,r,rfl,left,right⟩

/-- Lift the recovered old constructors back to the actual complete
producer records. Node residency is explicit; no common-parent equation,
output action, slot, or no-rewrite condition is assumed. -/
theorem complete_heads (closed : source.Closed)
    (path : Schedule.Trace (SourceTableSemantics.Fires R source) fs (refInit A source) r)
    (positiveLive : (positive,Tag.dupPos) ∈ r.net.nodes)
    (negativeLive : (negative,Tag.dupNeg) ∈ r.net.nodes)
    (named : ProducerBindingTransport.key r positive negative = some k)
    (found : MultiOwnerBodyReturn.fromKey source r.initialNet k = some focus) :
    ∃ moving app lam request,
      NativeRetainedFanNames.record r positive .dupPos =
        some (.output NativeLambdaReturnAncestry.appCopyAction 3 moving app) ∧
      NativeRetainedFanNames.record r negative .dupNeg =
        some (.output NativeLambdaReturnAncestry.copyAction 3 lam request) := by
  obtain ⟨o,run⟩ := FiniteNativeReplay.fixed path
  obtain ⟨x,xhit⟩ := (CompleteMeetingKeys.resident closed run.steps).mp positiveLive
  obtain ⟨y,yhit⟩ := (CompleteMeetingKeys.resident closed run.steps).mp negativeLive
  obtain ⟨oldPos,oldNeg⟩ := ProducerBindingTransport.key_iff.mp named
  have xOld : CompleteMeetingKeys.legacy (SourcePlacementRecovery.placement r) source r.initialNet x = some k.1 :=
    (CompleteMeetingKeys.legacy_eq xhit).symm.trans oldPos
  have yOld : CompleteMeetingKeys.legacy (SourcePlacementRecovery.placement r) source r.initialNet y = some k.2 :=
    (CompleteMeetingKeys.legacy_eq yhit).symm.trans oldNeg
  obtain ⟨_,_,_,_,xp,yn⟩ := actual_heads path named found
  rw [xp] at xOld
  rw [yn] at yOld
  obtain ⟨moving,app,xeq,_,_⟩ := legacy_output xOld
  obtain ⟨lam,request,yeq,_,_⟩ := legacy_output yOld
  refine ⟨moving,app,lam,request,?_,?_⟩
  · simpa only [NativeRetainedFanNames.record,RefState.source_of_steps closed run.steps,
      Option.bind_some,xeq] using xhit
  · simpa only [NativeRetainedFanNames.record,RefState.source_of_steps closed run.steps,
      Option.bind_some,yeq] using yhit

/-- Once the descriptor's two outer constructors have been recovered,
this single producer equation is exactly the remaining DirectReturn
condition on an actual compiled prefix. It is not a key-equality premise. -/
theorem direct_iff_parent_binding (closed : source.Closed)
    (path : Schedule.Trace (SourceTableSemantics.Fires R source) fs (refInit A source) r)
    (pos : NativeRetainedFanNames.record r positive .dupPos =
      some (.output NativeLambdaReturnAncestry.appCopyAction 3 moving app))
    (neg : NativeRetainedFanNames.record r negative .dupNeg =
      some (.output NativeLambdaReturnAncestry.copyAction 3 lam request)) :
    NativeReturnOriginRecovery.DirectReturn r positive negative ↔
      moving = .output NativeLambdaReturnAncestry.copyAction 2 lam request := by
  constructor
  · rintro ⟨p,n,arg,i,j,hitPos,hitNeg⟩
    have branch := (NativeReturnOriginRecovery.positive_return_path closed path hitPos).1
    have parents := TotalProducerHistory.Tree.output.inj (Option.some.inj (neg.symm.trans hitNeg))
    have inputs := TotalProducerHistory.Tree.output.inj (Option.some.inj (pos.symm.trans hitPos))
    simpa only [branch,← parents.2.2.1,← parents.2.2.2] using inputs.2.2.1
  · intro binding
    exact ⟨lam,request,app,2,3,binding ▸ pos,neg⟩

end S8S10.PortOrigin.NativeReturnHeadInversion
