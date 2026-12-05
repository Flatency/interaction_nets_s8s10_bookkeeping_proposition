import S8S10.NativeAppLamProducerCorridor
import S8S10.NativeResidentReadSurvival
import S8S10.PassiveReadNormal

/-! Finite real consumption of an APP argument request by LAM-copy.
Installer branches form an ordinary lambda spine up to the final negative
front. Unique mates automatically protect every previously installed lambda
in that spine; no successful read or final request-head test is stored. -/
namespace S8S10.PortOrigin.NativeAppLamAncestry

open NativeAppCopyPorts (appCopy)
open NativeLamCopyPorts (lambdaCopy)
open NativeBalancedFanRead (rawMove action setStack)
open NativeRetainedFanNames (labelKey)
open NativeLamIdentityRead (Key)
open NativeLamFanEvents (Event eventAt slotEvent)
open NativeLamFanTrace (Events)
open FanContext (Context push)

private theorem tag_away (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (live : (n,tag) ∈ r.net.nodes)
    (notLam : tag ≠ .lam) (notNeg : tag ≠ .dupNeg) :
    n ≠ f.positiveId ∧ n ≠ f.negativeId := by
  have label := ReadbackSockets.label_of_mem (FanNativeWires.Regular.of_wellFormed wf) live
  obtain ⟨lam,neg⟩ := NativeLamIdentityPorts.old_labels fire act wf
  constructor
  · intro eq; subst n
    exact notLam (Option.some.inj (label.symm.trans lam))
  · intro eq; subst n
    exact notNeg (Option.some.inj (label.symm.trans neg))

/-- A lambda entered from a retained endpoint cannot be the active positive:
its principal already has that endpoint as its unique mate, whereas the
active pair requires the request principal as mate. Negative collision is
excluded independently by the actual labels. -/
theorem entered_lambda_survives (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (live : (n,Tag.lam) ∈ r.net.nodes)
    (wire : r.net.HasWire e (.port n 0)) (away : e.away f.positiveId f.negativeId) :
    n ≠ f.positiveId ∧ n ≠ f.negativeId := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have backwards := ReadbackSockets.mate_of_wire reg (wire.elim Or.inr Or.inl)
  have principal := ReadbackSockets.mate_of_wire reg
    ((PassiveReadNormal.mate_wire (NativeLamIdentityPorts.old_principal_mate fire act wf)).elim Or.inr Or.inl)
  constructor
  · intro eq
    subst n
    have same : e = .port f.negativeId 0 := Option.some.inj (backwards.symm.trans principal)
    subst e
    exact away.2 rfl
  · intro eq
    subst n
    have label := ReadbackSockets.label_of_mem reg live
    have neg := (NativeLamIdentityPorts.old_labels fire act wf).2
    cases Option.some.inj (label.symm.trans neg)

/-- The spine stores only real lambda residents/wires and the final negative
auxiliary on branch b. There are no fan transitions in its interior. -/
inductive Spine (r : RefState) (request : Nat) (b : Bool) : Endpoint → List Nat → Prop where
  | tip (live : (request,Tag.dupNeg) ∈ r.net.nodes)
      (wire : r.net.HasWire e (.port request (b.toNat+1))) : Spine r request b e []
  | lam (live : (n,Tag.lam) ∈ r.net.nodes) (wire : r.net.HasWire e (.port n 0))
      (tail : Spine r request b (.port n 2) ns) : Spine r request b e (n::ns)

/-- Consuming the final request extends the actual spine by exactly the
selected new lambda. The old spine's residents survive automatically;
there is no separately supplied per-node noncollision guard. -/
theorem Spine.copy (spine : Spine r f.negativeId b e ns)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) (away : e.away f.positiveId f.negativeId) :
    Spine u (f.before.nextId+3) b e (ns ++ [f.before.nextId+b.toNat]) := by
  induction spine with
  | tip live wire =>
    obtain ⟨lam,_,neg⟩ := NativeLamCopyPorts.installed_labels fire act wf b
    exact .lam (PassiveReadNormal.label_live lam)
      (NativeLamIdentityPorts.branch_entry_wire fire act wf b wire away)
      (.tip (PassiveReadNormal.label_live neg) (NativeLamCopyPorts.installed_wires fire act b).2)
  | @lam n e ns live wire tail ih =>
    have survive := entered_lambda_survives fire act wf live wire away
    exact .lam (NativeResidentReadSurvival.resident_step fire live survive.1 survive.2)
      (NativeResidentReadSurvival.wire_step fire wire away survive) (ih survive)

/-- The unchanged APP rectangle selects the same b as every lambda and the
final negative auxiliary. The terminal key is deliberately not a field. -/
structure Corridor (r : RefState) (app positive request : Nat) (b : Bool) (ns : List Nat) : Prop where
  application : (app,Tag.app) ∈ r.net.nodes
  result : (positive,Tag.dupPos) ∈ r.net.nodes
  resultWire : r.net.HasWire (.port positive (b.toNat+1)) (.port app 2)
  spine : Spine r request b (.port app 1) ns

/-- APP/result tags protect the entrance; unique mates then protect the
whole lambda spine. A real terminal LAM-copy needs no extra support guard. -/
theorem Corridor.copy (corridor : Corridor r app positive f.negativeId b ns)
    (fire : RefFire o r f u) (act : f.action = lambdaCopy)
    (wf : r.net.WellFormed nativeSignature bd) :
    Corridor u app positive (f.before.nextId+3) b (ns ++ [f.before.nextId+b.toNat]) := by
  have appAway := tag_away fire act wf corridor.application (by decide) (by decide)
  have posAway := tag_away fire act wf corridor.result (by decide) (by decide)
  exact ⟨NativeResidentReadSurvival.resident_step fire corridor.application appAway.1 appAway.2,
    NativeResidentReadSurvival.resident_step fire corridor.result posAway.1 posAway.2,
    NativeResidentReadSurvival.wire_step fire corridor.resultWire posAway appAway,
    corridor.spine.copy fire act wf appAway⟩

/-- A finite history consisting of real LAM-copy firings, each consuming
exactly the preceding negative body request. Zero such firings is allowed. -/
inductive Chain (o : Oracle) (seed : RefState) (initialRequest : Nat) :
    List Frame → RefState → Nat → Prop where
  | nil : Chain o seed initialRequest [] seed initialRequest
  | snoc (prefixPath : Chain o seed initialRequest fs r request)
      (fire : RefFire o r f u) (act : f.action = lambdaCopy)
      (contact : f.negativeId = request) :
      Chain o seed initialRequest (fs ++ [f]) u (f.before.nextId+3)

/-- This derived schedule supplies actual producer records at every birth. -/
theorem Chain.steps (chain : Chain o seed initialRequest fs r request)
    (pre : Schedule.Steps (RefStep o) k initial seed) :
    Schedule.Steps (RefStep o) (k+fs.length) initial r := by
  induction chain with
  | nil => simpa using pre
  | @snoc fs r request f u prefixPath fire act contact ih =>
    simpa [List.length_append,Nat.add_assoc] using ih.snoc ⟨f,fire⟩

/-- Source history establishes the terminal key equality. The geometric
branch identity is already carried by Corridor and does not follow from
this equality alone. -/
theorem Chain.realize (chain : Chain o seed initialRequest fs r request)
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) seed)
    (first : Corridor seed app positive initialRequest b [])
    (same : labelKey seed initialRequest .dupNeg = labelKey seed positive .dupPos) :
    Corridor r app positive request b (fs.map (fun f => f.before.nextId+b.toNat)) ∧
      labelKey r request .dupNeg = labelKey r positive .dupPos := by
  induction chain with
  | nil => exact ⟨first,same⟩
  | @snoc fs r request f u prefixPath fire act contact ih =>
    obtain ⟨corridor,same⟩ := ih
    have wf := reference_compiled_wellFormed closed (prefixPath.steps pre)
    have copy := (contact ▸ corridor).copy fire act wf
    have keys := (NativeLamCopyKeys.front_keys_of_steps closed (prefixPath.steps pre) fire act).2
    rw [contact] at keys
    have away := tag_away fire act wf corridor.result (by decide) (by decide)
    have kept := NativeRetainedFanNames.labelKey_survives fire corridor.result away.1 away.2
    exact ⟨by simpa only [List.map_append,List.map_cons,List.map_nil] using copy,
      keys.trans (same.trans kept.symm)⟩

/-- One actual APP birth followed by any finite real terminal LAM-copy
ancestry gives the branch rectangle and the terminal inherited key. -/
theorem installed_chain (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r producer u) (act : producer.action = appCopy)
    (chain : Chain o u (producer.before.nextId+2) fs v request) (b : Bool) :
    Corridor v (producer.before.nextId+b.toNat) (producer.before.nextId+3) request b
      (fs.map (fun f => f.before.nextId+b.toNat)) ∧
    labelKey v request .dupNeg = labelKey v (producer.before.nextId+3) .dupPos := by
  have wf := reference_compiled_wellFormed closed pre
  obtain ⟨app,neg,pos⟩ := NativeAppCopyPorts.installed_labels fire act wf b
  obtain ⟨arg,result⟩ := NativeAppCopyPorts.installed_wires fire act b
  obtain ⟨negative,positive⟩ := NativeAppCopyKeys.front_keys_of_steps closed pre fire act
  exact chain.realize closed (pre.snoc ⟨producer,fire⟩)
    ⟨PassiveReadNormal.label_live app,PassiveReadNormal.label_live pos,
      result.elim Or.inr Or.inl,.tip (PassiveReadNormal.label_live neg) arg⟩
    (negative.trans positive.symm)

/-- A universal next-layer classification, not merely existence of one
favorable trace. Before the terminal front the executable layer is exactly
lambda/idle and its unique recursive child has the remaining spine. At the
terminal front the executable layer is exactly the matching negative push.
No statement is made about binder excursions or the APP function child. -/
theorem Spine.next (spine : Spine r request b e ns)
    (wf : r.net.WellFormed nativeSignature bd) (ctx : Context Key) :
    (ns = [] ∧ rawMove r.net (labelKey r) e ctx =
      (.follow (.port request 0),push (labelKey r request .dupNeg) b ctx) ∧
      eventAt r.net (labelKey r) (labelKey r request .dupNeg) e = .push b) ∨
    ∃ n rest, ns = n::rest ∧ rawMove r.net (labelKey r) e ctx = (.abstraction n,ctx) ∧
      eventAt r.net (labelKey r) (labelKey r request .dupNeg) e = .idle ∧
      Spine r request b (.port n 2) rest := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  cases spine with
  | tip live wire =>
    have mate := ReadbackSockets.mate_of_wire reg wire
    have label := ReadbackSockets.label_of_mem reg live
    refine .inl ⟨rfl,?_,?_⟩
    · simp only [rawMove,mate,label,Option.map_some]
      cases b <;> rfl
    · simp only [eventAt,mate,label]
      cases b <;> rfl
  | @lam n e ns live wire rest =>
    have mate := ReadbackSockets.mate_of_wire reg wire
    have label := ReadbackSockets.label_of_mem reg live
    refine .inr ⟨n,ns,rfl,?_,?_,rest⟩
    · simp only [rawMove,mate,label,Option.map_some]
      rfl
    · simp [eventAt,mate,label,slotEvent]

/-- No current inspection in this selected lambda/terminal-front spine is
a pop. After a lambda layer, Spine.next carries the same fact to its child. -/
theorem Spine.event_ne_pop (spine : Spine r request b e ns)
    (wf : r.net.WellFormed nativeSignature bd) :
    eventAt r.net (labelKey r) (labelKey r request .dupNeg) e ≠ .pop := by
  rcases spine.next wf (fun _ => []) with stop | ⟨n,rest,shape,layer,event,tail⟩
  · rw [stop.2.2]; intro bad; cases bad
  · rw [event]; intro bad; cases bad

/-- Every real intermediate inspection is a lambda (idle); the only fan
inspection is the terminal negative auxiliary, which pushes exactly b.
This explicitly excludes another pop before the borrowed bit is returned. -/
theorem Spine.events (spine : Spine r request b e ns)
    (wf : r.net.WellFormed nativeSignature bd) (ctx : Context Key) (env : List Nat) :
    Events r.net (labelKey r) (labelKey r request .dupNeg)
      ⟨env,(e,ctx)⟩ ns.reverse
      (List.replicate ns.length .idle ++ [.push b])
      ⟨ns.reverse ++ env,(.port request 0,push (labelKey r request .dupNeg) b ctx)⟩ := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  induction spine generalizing env with
  | @tip e live wire =>
    have mate := ReadbackSockets.mate_of_wire reg wire
    have label := ReadbackSockets.label_of_mem reg live
    have layer : rawMove r.net (labelKey r) e ctx =
        (.follow (.port request 0),push (labelKey r request .dupNeg) b ctx) := by
      simp only [rawMove,mate,label,Option.map_some]
      cases b <;> rfl
    have event : eventAt r.net (labelKey r) (labelKey r request .dupNeg) e = .push b := by
      simp only [eventAt,mate,label]
      cases b <;> rfl
    simpa only [List.length_nil,List.replicate_zero,List.nil_append,List.reverse_nil,
      event,NativeRelationalRead.reposition] using
      (Events.follow (p := ⟨env,(e,ctx)⟩) (target := labelKey r request .dupNeg) layer Events.refl)
  | @lam n e ns live wire tail ih =>
    have mate := ReadbackSockets.mate_of_wire reg wire
    have label := ReadbackSockets.label_of_mem reg live
    have layer : rawMove r.net (labelKey r) e ctx = (.abstraction n,ctx) := by
      simp only [rawMove,mate,label,Option.map_some]
      rfl
    have event : eventAt r.net (labelKey r) (labelKey r request .dupNeg) e = .idle := by
      simp [eventAt,mate,label,slotEvent]
    simpa only [NativeRelationalRead.under,event,List.reverse_cons,List.length_cons,
      List.replicate_succ,List.cons_append,List.append_assoc,List.singleton_append] using
      (Events.lam (p := ⟨env,(e,ctx)⟩) layer (ih (n::env)))

/-- The argument descent consists of one actual APP inspection, a finite
lambda spine, and the final matching push. The function child is not part
of this theorem's claimed path. -/
theorem Corridor.events (corridor : Corridor r app positive request b ns)
    (wf : r.net.WellFormed nativeSignature bd)
    (same : labelKey r request .dupNeg = labelKey r positive .dupPos)
    (ctx : Context Key) (env : List Nat) :
    Events r.net (labelKey r) (labelKey r positive .dupPos)
      ⟨env,(.port positive (b.toNat+1),ctx)⟩ ns.reverse
      (.idle :: List.replicate ns.length .idle ++ [.push b])
      ⟨ns.reverse ++ env,(.port request 0,push (labelKey r positive .dupPos) b ctx)⟩ := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have mate := ReadbackSockets.mate_of_wire reg corridor.resultWire
  have label := ReadbackSockets.label_of_mem reg corridor.application
  have layer : rawMove r.net (labelKey r) (.port positive (b.toNat+1)) ctx =
      (.application (.port app 0) (.port app 1),ctx) := by
    simp only [rawMove,mate,label,Option.map_some]
    rfl
  have event : eventAt r.net (labelKey r) (labelKey r positive .dupPos)
      (.port positive (b.toNat+1)) = .idle := by
    simp [eventAt,mate,label,slotEvent]
  have rest := corridor.spine.events wf ctx env
  rw [same] at rest
  simpa only [NativeRelationalRead.reposition,event,List.cons_append] using
    (Events.app_arg (p := ⟨env,(.port positive (b.toNat+1),ctx)⟩) layer rest)

/-- Adding the actual positive entry produces exactly one pop, followed
only by ordinary layers, and then the same b push. The final full context
is restored as a consequence of the actual pop and producer geometry. -/
theorem Corridor.restoring_events (corridor : Corridor r app positive request b ns)
    (wf : r.net.WellFormed nativeSignature bd)
    (same : labelKey r request .dupNeg = labelKey r positive .dupPos)
    (entry : r.net.HasWire e (.port positive 0))
    (ctx : Context Key) (top : ctx (labelKey r positive .dupPos) = b::tail)
    (env : List Nat) :
    Events r.net (labelKey r) (labelKey r positive .dupPos)
      ⟨env,(e,ctx)⟩ ns.reverse
      (.pop :: .idle :: List.replicate ns.length .idle ++ [.push b])
      ⟨ns.reverse ++ env,(.port request 0,ctx)⟩ := by
  have reg := FanNativeWires.Regular.of_wellFormed wf
  have mate := ReadbackSockets.mate_of_wire reg entry
  have label := ReadbackSockets.label_of_mem reg corridor.result
  let rest := setStack ctx (labelKey r positive .dupPos) tail
  have restore : push (labelKey r positive .dupPos) b rest = ctx :=
    NativeLamFanStack.push_setStack_of_cons top
  have slot : NativeAnnCorridor.slot b = b.toNat+1 := by cases b <;> rfl
  have layer : rawMove r.net (labelKey r) e ctx =
      (.follow (.port positive (b.toNat+1)),rest) := by
    simpa only [rawMove,mate,label,Option.map_some,slot,restore] using
      NativeAnnCorridor.exit (labelKey r positive .dupPos) b positive rest
  have event : eventAt r.net (labelKey r) (labelKey r positive .dupPos) e = .pop := by
    simp [eventAt,mate,label,slotEvent]
  have path := corridor.events wf same rest env
  rw [restore] at path
  simpa only [NativeRelationalRead.reposition,event,List.cons_append] using
    (Events.follow (p := ⟨env,(e,ctx)⟩) layer path)

/-- One actual APP followed by arbitrarily many terminal LAM-copy firings. The no-second-pop
word and exact branch restoration are derived from actual firing history,
with only a current real result-principal entrance and its selected head. -/
theorem restoring_events (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r producer u) (act : producer.action = appCopy)
    (chain : Chain o u (producer.before.nextId+2) fs v request)
    (entry : v.net.HasWire e (.port (producer.before.nextId+3) 0))
    (ctx : Context Key)
    (top : ctx (labelKey v (producer.before.nextId+3) .dupPos) = b::tail)
    (env : List Nat) :
    Events v.net (labelKey v) (labelKey v (producer.before.nextId+3) .dupPos)
      ⟨env,(e,ctx)⟩ (fs.map (fun f => f.before.nextId+b.toNat)).reverse
      (.pop :: .idle :: List.replicate fs.length .idle ++ [.push b])
      ⟨(fs.map (fun f => f.before.nextId+b.toNat)).reverse ++ env,(.port request 0,ctx)⟩ := by
  obtain ⟨corridor,same⟩ := installed_chain closed pre fire act chain b
  have wf := reference_compiled_wellFormed closed (chain.steps (pre.snoc ⟨producer,fire⟩))
  simpa only [List.length_map] using corridor.restoring_events wf same entry ctx top env

end S8S10.PortOrigin.NativeAppLamAncestry
