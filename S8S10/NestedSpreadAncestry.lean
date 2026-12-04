import S8S10.LineageSquare
import S8S10.LambdaSiblingDecision

namespace S8S10.PortOrigin.NestedSpreadAncestry

open Lineage (Input Label Request Port atPort history)
open Schedule (Trace)
open Source (Addr)

def input (A : Placement) (t : Term) : Input := ⟨t,.port 0 0,compileRoot A t,[]⟩

/-- Read two adjacent source lambdas and the compiler fork that supplies
    the copying request. The request includes the lexical uses in branch order. -/
def seed (I : Input) (outer inner fork : Nat) :=
  let labels := Lineage.inputLabels I
  show Option {data : Addr × Request //
    labels.lookup outer = some (.syntax ⟨data.1,[]⟩) ∧
    labels.lookup inner = some (.syntax ⟨data.1 ++ [.body],[]⟩) ∧
    labels.lookup fork = some (.fork data.2)} from do
    let .syntax mark ← labels.lookup outer | none
    let .fork q ← labels.lookup fork | none
    if h : labels.lookup outer = some (.syntax ⟨mark.origin,[]⟩) ∧
        labels.lookup inner = some (.syntax ⟨mark.origin ++ [.body],[]⟩) ∧ labels.lookup fork = some (.fork q) then
      return ⟨(mark.origin,q),h⟩
    else none

def Keeps (node : Nat) (fs : List Frame) : Prop := ∀ e ∈ fs, node ≠ e.positiveId ∧ node ≠ e.negativeId

private theorem kept (path : Trace (RefFire o) fs r s) (live : (node,tag) ∈ r.net.nodes)
    (away : Keeps node fs) : (node,tag) ∈ s.net.nodes ∧ (history I s.past).lookup node = (history I r.past).lookup node := by
  induction path with
  | nil => exact ⟨live,rfl⟩
  | cons edge _ ih =>
    obtain ⟨hp,hn⟩ := away _ (.head _)
    obtain ⟨last,eq⟩ := ih (by cases edge; exact contract_retains_node live hp hn)
      (fun e mem => away e (.tail _ mem))
    exact ⟨last,eq.trans (Lineage.history_after_other edge live hp hn)⟩

private theorem initial_kept {I : Input} (path : Trace (RefFire o) fs ⟨I.net,[]⟩ r)
    (original : (Lineage.inputLabels I).lookup node = some lab) (away : Keeps node fs) :
    (history I r.past).lookup node = some lab := by
  obtain ⟨l,h,eq,_⟩ := List.lookup_eq_some_iff.mp original
  have mem : (node,lab) ∈ Lineage.inputLabels I := by rw [eq]; simp
  obtain ⟨tag,real⟩ := Lineage.supported_initial I node lab mem
  exact (kept path real away).2.trans original

private theorem born (edge : RefFire o r f s) (lam : f.action.positive = .lam) (dup : f.action.negative = .dupNeg)
    (mem : (slot,tag) ∈ IdentityNativeMeeting.nativePatch.nodes) :
    (f.before.nextId+slot,tag) ∈ s.net.nodes := by
  cases edge with
  | @fire i j a b rhs redex chosen =>
    change a = .lam at lam
    change b = .dupNeg at dup
    subst a; subst b
    cases Option.some.inj ((IdentityNativeMeeting.native_patch _).symm.trans chosen)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩)

private theorem spread (edge : RefFire o r f s) (support : Lineage.Supported I r)
    (lam : f.action.positive = .lam) (dup : f.action.negative = .dupNeg)
    (obj : (history I r.past).lookup f.positiveId = some (.syntax mark))
    (request : ((history I r.past).lookup f.negativeId).bind Label.request = some q) :
    ((f.before.nextId+2,Tag.dupPos) ∈ s.net.nodes ∧
      (history I s.past).lookup (f.before.nextId+2) = some (.front q (some (mark,.binder)))) ∧
    ((f.before.nextId+3,Tag.dupNeg) ∈ s.net.nodes ∧
      (history I s.past).lookup (f.before.nextId+3) = some (.front q (some (mark,.body)))) := by
  have rule : nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative =
      some IdentityNativeMeeting.nativePatch := lam ▸ dup ▸ IdentityNativeMeeting.native_patch _
  have two : (2,.dupPos) ∈ IdentityNativeMeeting.nativePatch.nodes := by decide
  have three : (3,.dupNeg) ∈ IdentityNativeMeeting.nativePatch.nodes := by decide
  refine ⟨⟨born edge lam dup two,?_⟩,⟨born edge lam dup three,?_⟩⟩
  · rw [Lineage.Square.birth_lookup edge support rule two]
    simp only [Lineage.newborn,lam,dup]
    change ((history I r.past).lookup f.negativeId).bind Label.request >>= _ = _
    rw [request]
    change Lineage.spreadLabel IdentityNativeMeeting.nativePatch false .lam q ((history I r.past).lookup f.positiveId) 2 = _
    rw [obj]
    cases q with | mk binder uses => cases uses; rfl
  · rw [Lineage.Square.birth_lookup edge support rule three]
    simp only [Lineage.newborn,lam,dup]
    change ((history I r.past).lookup f.negativeId).bind Label.request >>= _ = _
    rw [request]
    change Lineage.spreadLabel IdentityNativeMeeting.nativePatch false .lam q ((history I r.past).lookup f.positiveId) 3 = _
    rw [obj]
    cases q with | mk binder uses => cases uses; rfl

private theorem lookup_tag {nodes : List (Nat × Tag)} (unique : (nodes.map Prod.fst).Nodup)
    (member : (i,tag) ∈ nodes) : nodes.lookup i = some tag := by
  induction nodes with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨j,a⟩ := head
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with h | h
    · cases h; simp
    · have key := List.mem_map_of_mem (f := Prod.fst) h
      have ne : i ≠ j := fun eq => fresh (eq ▸ key)
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih rest h

/-- The first spread creates the outer binder front. Its body front
    then moves through the original inner lambda, producing the inner
    body front. Both endpoints carry the branch marks of the input fork.
    Other native steps, including intervening fan choices, are unrestricted
    away from the specified cells during their actual lifetimes. -/
theorem ports (closed : t.Closed) (pre : Trace (RefFire o) before (refInit A t) r)
    (first : RefFire o r f u) (gap : Trace (RefFire o) between u s)
    (second : RefFire o s g v) (tail : Trace (RefFire o) later v w)
    (lam₁ : f.action.positive = .lam) (fan₁ : f.action.negative = .dupNeg)
    (lam₂ : g.action.positive = .lam) (fan₂ : g.action.negative = .dupNeg)
    (moving : g.negativeId = f.before.nextId+3)
    (original : (seed (input A t) f.positiveId g.positiveId f.negativeId).isSome)
    (outerLive : Keeps f.positiveId before) (forkLive : Keeps f.negativeId before)
    (innerLive : Keeps g.positiveId (before ++ f :: between))
    (transit : Keeps (f.before.nextId+3) between)
    (binderLive : Keeps (f.before.nextId+2) (between ++ g :: later))
    (bodyLive : Keeps (g.before.nextId+3) later) :
    ∃ data, seed (input A t) f.positiveId g.positiveId f.negativeId = some data ∧
      ∀ b, atPort (input A t) ⟨w⟩ (f.before.nextId+2) b =
          some ⟨⟨data.val.1,[]⟩,.binder,data.val.2.branch b⟩ ∧
        atPort (input A t) ⟨w⟩ (g.before.nextId+3) b =
          some ⟨⟨data.val.1 ++ [.body],[]⟩,.body,data.val.2.branch b⟩ := by
  obtain ⟨data,found⟩ := Option.isSome_iff_exists.mp original
  obtain ⟨outer,inner,fork⟩ := data.property
  have through := pre.append (.cons first gap)
  have rest := gap.append (.cons second tail)
  have firstObj := initial_kept (I := input A t) pre outer outerLive
  have firstReq := initial_kept (I := input A t) pre fork forkLive
  have innerObj := initial_kept (I := input A t) through inner innerLive
  have initialSpread := spread first (Lineage.supported_reachable pre.steps) lam₁ fan₁ firstObj
    (show _ from (congrArg (fun l : Option Label => l.bind Label.request) firstReq))
  obtain ⟨⟨pm,pl⟩,⟨nm,nl⟩⟩ := initialSpread
  have forward := (kept (I := input A t) gap nm transit).2.trans nl
  have secondReq : ((history (input A t) s.past).lookup g.negativeId).bind Label.request = some data.val.2 := by
    rw [moving,forward]; rfl
  obtain ⟨_,innerBorn,secondLabel⟩ :=
    spread second (Lineage.supported_reachable through.steps) lam₂ fan₂ innerObj secondReq
  obtain ⟨pLive,pLabel⟩ := kept (I := input A t) rest pm binderLive
  obtain ⟨nLive,nLabel⟩ := kept (I := input A t) tail innerBorn bodyLive
  have unique := ReachableNodeIds.of_wellFormed
    (reference_compiled_wellFormed closed (through.append (.cons second tail)).steps)
  refine ⟨data,found,fun b => ⟨?_,?_⟩⟩
  · simp [atPort,pLabel.trans pl,lookup_tag unique pLive,guard,pure]
  · simp [atPort,nLabel.trans secondLabel,lookup_tag unique nLive,guard,pure]

private theorem requests (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    FrontCopyFanHistory.requestAt r = FrontCopyFanHistory.history (SourceForkRequests.lookup A t) r.past := by
  unfold FrontCopyFanHistory.requestAt
  congr 1
  funext i
  exact congrArg (fun x => x.bind SourceForkRequests.fromOrigin) (SourcePlacementRecovery.fork_of_steps ct pre i)

private theorem request_kept (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (path : Trace (RefFire o) fs r s) (live : (node,tag) ∈ r.net.nodes) (away : Keeps node fs) :
    FrontCopyFanHistory.requestAt s node = FrontCopyFanHistory.requestAt r node := by
  induction path generalizing k with
  | nil => rfl
  | cons edge _ ih =>
    have post := pre.snoc (show RefStep o _ _ from ⟨_,edge⟩)
    obtain ⟨p,n⟩ := away _ (.head _)
    rw [ih post (by cases edge; exact contract_retains_node live p n) (fun e mem => away e (.tail _ mem)),
      requests ct pre,requests ct post]
    cases edge
    simp_all [FrontCopyFanHistory.history,FrontCopyFanHistory.advance,frameOf,Net.lt_nextId_of_mem live]

/-- A resident compiler fork still describes both of its original use groups
    at the first spread, even when other forks interacted in the meantime. -/
theorem original_request (ct : t.Closed) (pre : Trace (RefFire o) fs (refInit A t) r)
    (src : SourceForkRequests.lookup A t node = some q) (away : Keeps node fs) :
    FrontCopyFanHistory.requestAt r node = some (ResidualRequests.Descriptor.initial q) := by
  have start : Schedule.Steps (RefStep o) 0 (refInit A t) (refInit A t) := .nil
  have live := (SourceForkRequests.domain A t node).mp (Option.isSome_iff_exists.mpr ⟨_,src⟩)
  rw [request_kept ct start pre live away,requests ct start]
  exact congrArg (Option.map ResidualRequests.Descriptor.initial) src

/-- Even when the two lambda objects are not original source nodes, local
    FrontCopy decision records descend from the same first moving request.
    No input label, request comparison or active endpoint pair is assumed. -/
theorem decision (ct : t.Closed) (pre : Trace (RefFire o) before (refInit A t) r)
    (first : RefFire o r f u) (gap : Trace (RefFire o) between u s)
    (second : RefFire o s g v) (tail : Trace (RefFire o) later v w)
    (lam₁ : f.action.positive = .lam) (fan₁ : f.action.negative = .dupNeg)
    (lam₂ : g.action.positive = .lam) (fan₂ : g.action.negative = .dupNeg)
    (moving : g.negativeId = f.before.nextId+3)
    (transit : Keeps (f.before.nextId+3) between)
    (binderLive : Keeps (f.before.nextId+2) (between ++ g :: later))
    (bodyLive : Keeps (g.before.nextId+3) later) :
    (∃ d, FrontCopyFanHistory.requestAt r f.negativeId = some d ∧
      FrontCopyFanHistory.requestAt w (f.before.nextId+2) = some d.asFront ∧
      FrontCopyFanHistory.requestAt w (g.before.nextId+3) = some d.asFront) ∧
    FrontCopyFanHistory.compareRequests w (f.before.nextId+2) (g.before.nextId+3) = true := by
  have mid := (pre.append (.cons first gap)).steps
  obtain ⟨d,old,pos,neg⟩ := LambdaSiblingDecision.descriptors ct pre.steps first lam₁ fan₁ .nil (by simp)
  obtain ⟨d',follow,_,body⟩ := LambdaSiblingDecision.descriptors ct mid second lam₂ fan₂ .nil (by simp)
  have two : (2,.dupPos) ∈ IdentityNativeMeeting.nativePatch.nodes := by decide
  have three : (3,.dupNeg) ∈ IdentityNativeMeeting.nativePatch.nodes := by decide
  have post := pre.steps.snoc (show RefStep o r u from ⟨_,first⟩)
  have bridge := (request_kept ct post gap (born first lam₁ fan₁ three) transit).trans neg
  rw [moving,bridge] at follow
  cases Option.some.inj follow
  have hp := (request_kept ct post (gap.append (.cons second tail)) (born first lam₁ fan₁ two) binderLive).trans pos
  have hn := (request_kept ct (mid.snoc ⟨_,second⟩) tail (born second lam₂ fan₂ three) bodyLive).trans body
  exact ⟨⟨d,old,hp,hn⟩,by simp [FrontCopyFanHistory.compareRequests,FrontCopyFanHistory.keyAt,hp,hn,
    ResidualRequests.Descriptor.asFront]⟩

private theorem wire_kept (path : Trace (RefFire o) fs r u)
    (ab : r.net.HasWire (.port a i) (.port b j)) (left : Keeps a fs) (right : Keeps b fs) :
    u.net.HasWire (.port a i) (.port b j) := by
  induction path with
  | nil => exact ab
  | cons step _ ih =>
    have h₁ := left _ (.head _)
    have h₂ := right _ (.head _)
    apply ih _ (fun e mem => left e (.tail _ mem)) (fun e mem => right e (.tail _ mem))
    cases step
    exact ab.elim (fun w => .inl (contract_retains_wire w h₁ h₂)) (fun w => .inr (contract_retains_wire w h₂ h₁))

private theorem reroute (edge : RefFire o r f u) (reg : FanNativeWires.Regular r.net)
    (lam : f.action.positive = .lam) (dup : f.action.negative = .dupNeg) (wire : r.net.HasWire x y)
    (left : FanNativeWires.route .lam f.positiveId f.negativeId f.before.nextId x = some x')
    (right : FanNativeWires.route .lam f.positiveId f.negativeId f.before.nextId y = some y') :
    u.net.HasWire x' y' := by
  cases edge with
  | @fire i j a b rhs pair patch =>
    change a = .lam at lam
    change b = .dupNeg at dup
    subst a; subst b
    cases Option.some.inj ((IdentityNativeMeeting.native_patch _).symm.trans patch)
    exact (FanNativeWires.wire_iff reg pair (.inr rfl) (IdentityNativeMeeting.native_patch false) _ _).mpr
      (.inl ⟨x,y,wire,left,right⟩)

/-- When the original outer binder feeds the inner lambda body (the index-one
    occurrence), the two actual spread patches route this very wire to both
    new principals. Disjoint intervening and subsequent firings preserve it. -/
theorem active (ct : t.Closed) (pre : Trace (RefFire o) before (refInit A t) r)
    (first : RefFire o r f u) (gap : Trace (RefFire o) between u s)
    (second : RefFire o s g v) (tail : Trace (RefFire o) later v w)
    (lam₁ : f.action.positive = .lam) (fan₁ : f.action.negative = .dupNeg)
    (lam₂ : g.action.positive = .lam) (fan₂ : g.action.negative = .dupNeg)
    (wire : (compileRoot A t).HasWire (.port f.positiveId 1) (.port g.positiveId 2))
    (outerLive : Keeps f.positiveId before) (innerLive : Keeps g.positiveId (before ++ f :: between))
    (binderLive : Keeps (f.before.nextId+2) (between ++ g :: later))
    (bodyLive : Keeps (g.before.nextId+3) later) :
    ActiveAt nativeSignature w.net (f.before.nextId+2) (g.before.nextId+3) .dupPos .dupNeg := by
  have start := wire_kept pre wire outerLive (fun e he => innerLive e (List.mem_append_left _ he))
  have innerAway := innerLive f (List.mem_append_right _ (.head _))
  have reg₁ := FanNativeWires.Regular.of_wellFormed (reference_compiled_wellFormed ct pre.steps)
  have routed₁ : u.net.HasWire (.port (f.before.nextId+2) 0) (.port g.positiveId 2) :=
    reroute first reg₁ lam₁ fan₁ start (by simp [FanNativeWires.route])
      (by simp [FanNativeWires.route,innerAway.1,innerAway.2])
  have posMid : Keeps (f.before.nextId+2) between := fun e he => binderLive e (List.mem_append_left _ he)
  have mid := wire_kept gap routed₁ posMid (fun e he => innerLive e (List.mem_append_right _ (.tail _ he)))
  have outerAway := binderLive g (List.mem_append_right _ (.head _))
  have reg₂ := FanNativeWires.Regular.of_wellFormed
    (reference_compiled_wellFormed ct (pre.append (.cons first gap)).steps)
  have routed₂ : v.net.HasWire (.port (f.before.nextId+2) 0) (.port (g.before.nextId+3) 0) :=
    reroute second reg₂ lam₂ fan₂ mid (by simp [FanNativeWires.route,outerAway.1,outerAway.2])
      (by simp [FanNativeWires.route])
  have finish := wire_kept tail routed₂ (fun e he => binderLive e (List.mem_append_right _ (.tail _ he))) bodyLive
  have p := born first lam₁ fan₁ (show (2,.dupPos) ∈ IdentityNativeMeeting.nativePatch.nodes by decide)
  have n := born second lam₂ fan₂ (show (3,.dupNeg) ∈ IdentityNativeMeeting.nativePatch.nodes by decide)
  have atSecond := (kept (I := input A t) gap p posMid).1
  have frame : g.before = s.net := by cases second; rfl
  have small := Net.lt_nextId_of_mem atSecond
  exact ⟨by rw [frame]; omega,(kept (I := input A t) (gap.append (.cons second tail)) p binderLive).1,
    (kept (I := input A t) tail n bodyLive).1,rfl,rfl,finish⟩

end S8S10.PortOrigin.NestedSpreadAncestry
