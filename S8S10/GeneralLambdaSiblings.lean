import S8S10.ProducerLinearity
import S8S10.ProducerLineageTransport
import S8S10.IdentityForkRecognition
import S8S10.NativeLamOrigin

namespace S8S10.PortOrigin.GeneralLambdaSiblings

open SocketCausality (Tree atNode extract)
open Schedule (Trace Steps)
open Lineage (Input Request Label)
open RepeatedRecognition (atBirth survived)

def spread : Action := ⟨.lam,.dupNeg,none⟩

variable {id : Nat}

private theorem freshOutput (high : ¬ id < f.before.nextId)
    (hit : extract g (f :: fs) id tag = some (.output a slot x y)) :
    id = f.before.nextId + slot ∧ f.action = a ∧
      extract g fs f.positiveId f.action.positive = some x ∧
      extract g fs f.negativeId f.action.negative = some y := by
  obtain ⟨_,_,_,_,_,px,nx,eq⟩ := SocketCausality.born high hit
  obtain ⟨action,offset,rfl,rfl⟩ := Tree.output.inj eq
  exact ⟨by omega,action.symm,px,nx⟩

/-- A successful output lookup finds a birth in this very history, even
    without assuming that the list was produced by a legal execution. -/
theorem output (hit : extract g fs id tag = some (.output a slot x y)) :
    ∃ newer f older, fs = newer ++ f :: older ∧
      (∀ e ∈ newer, id ≠ e.positiveId ∧ id ≠ e.negativeId) ∧
      id = f.before.nextId + slot ∧ f.action = a ∧
      extract g older f.positiveId f.action.positive = some x ∧
      extract g older f.negativeId f.action.negative = some y := by
  induction fs with
  | nil =>
    obtain ⟨_,bad,_⟩ := SocketCausality.base_input hit
    contradiction
  | cons f fs ih =>
    by_cases low : id < f.before.nextId
    · obtain ⟨away,old⟩ := SocketCausality.old_input low hit
      obtain ⟨ns,b,os,rfl,keep,rest⟩ := ih old
      exact ⟨f :: ns,b,os,rfl,by simpa using And.intro away keep,rest⟩
    · exact ⟨[],f,fs,rfl,by simp,freshOutput low hit⟩

/-- Two outputs with the same positive parent can only be born at the
    same frame. This works for any action and either choice of slots. -/
theorem siblings (left : extract g fs p ptag = some (.output a i x y))
    (right : extract g fs n ntag = some (.output b j x z)) :
    ∃ newer f older, fs = newer ++ f :: older ∧
      (∀ e ∈ newer, DisjointPair e.positiveId e.negativeId p n) ∧
      p = f.before.nextId + i ∧ n = f.before.nextId + j ∧ f.action = a ∧ a = b ∧ y = z ∧
      extract g older f.positiveId f.action.positive = some x ∧
      extract g older f.negativeId f.action.negative = some y := by
  induction fs with
  | nil =>
    obtain ⟨_,bad,_⟩ := SocketCausality.base_input left
    contradiction
  | cons f fs ih =>
    by_cases lp : p < f.before.nextId <;> by_cases ln : n < f.before.nextId
    · obtain ⟨pa,hp⟩ := SocketCausality.old_input lp left
      obtain ⟨na,hn⟩ := SocketCausality.old_input ln right
      obtain ⟨ns,fr,os,rfl,keep,rest⟩ := ih hp hn
      have away : DisjointPair f.positiveId f.negativeId p n := ⟨pa.1,pa.2,na⟩
      exact ⟨f::ns,fr,os,rfl,by simpa using And.intro away keep,rest⟩
    · exact False.elim (ProducerLinearity.fresh (freshOutput ln right).2.2.1
        (ProducerLinearity.used_output (SocketCausality.old_input lp left).2))
    · exact False.elim (ProducerLinearity.fresh (freshOutput lp left).2.2.1
        (ProducerLinearity.used_output (SocketCausality.old_input ln right).2))
    · obtain ⟨pi,ha,hx,hy⟩ := freshOutput lp left
      obtain ⟨nj,hb,_,hz⟩ := freshOutput ln right
      exact ⟨[],f,fs,rfl,by simp,pi,nj,ha,ha.symm.trans hb,Option.some.inj (hy.symm.trans hz),hx,hy⟩

private theorem members (edge : RefFire o s f u) (born : atBirth f p n) :
    (p,Tag.dupPos) ∈ u.net.nodes ∧ (n,Tag.dupNeg) ∈ u.net.nodes := by
  obtain ⟨ha,hb,rfl,rfl⟩ := RepeatedRecognition.atBirth_layout.mp born
  cases edge with
  | @fire _ _ a b rhs live rule =>
    change a = Tag.lam at ha
    change b = Tag.dupNeg at hb
    subst a
    subst b
    cases Option.some.inj ((IdentityNativeMeeting.native_patch _).symm.trans rule)
    exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨(2,.dupPos),by decide,rfl⟩),
      List.mem_append_right _ (List.mem_map.mpr ⟨(3,.dupNeg),by decide,rfl⟩)⟩

private theorem waitAlong (tail : Trace (RefFire o) fs u r)
    (pm : (p,Tag.dupPos) ∈ u.net.nodes) (nm : (n,Tag.dupNeg) ∈ u.net.nodes)
    (away : ∀ f ∈ fs, DisjointPair f.positiveId f.negativeId p n) :
    ∀ f ∈ fs, survived f p n := by
  induction tail with
  | nil => simp
  | @cons s f mid fs r edge _ ih =>
    have off := away f (.head _)
    cases edge with
    | fire _ _ =>
      exact (List.forall_mem_cons.mpr ⟨⟨pm,nm,off⟩,
        ih (contract_retains_node pm off.1 off.2.1)
          (contract_retains_node nm off.2.2.1 off.2.2.2) (fun e h => away e (.tail _ h))⟩)

/-- Part of the supplied execution ending at the unique lambda spread,
    followed by all intervening frames with both allocated fronts intact. -/
structure Birth (o : Oracle) (g : Net Tag) (r : RefState) (p n : Nat) (x y : Tree) where
  older : List Frame
  newer : List Frame
  frame : Frame
  fromState : RefState
  toState : RefState
  past : r.past = newer ++ frame :: older
  earlier : Trace (RefFire o) older.reverse ⟨g,[]⟩ fromState
  fire : RefFire o fromState frame toState
  later : Trace (RefFire o) newer.reverse toState r
  residence : ∀ e ∈ newer, survived e p n
  born : atBirth frame p n
  pos : atNode fromState frame.positiveId frame.action.positive = some x
  neg : atNode fromState frame.negativeId frame.action.negative = some y

theorem native (pre : Steps (RefStep o) k ⟨g,[]⟩ r)
    (left : atNode r p .dupPos = some (.output spread 2 x y))
    (right : atNode r n .dupNeg = some (.output spread 3 x y)) : Nonempty (Birth o g r p n x y) := by
  obtain ⟨newer,f,older,past,away,pi,nj,act,_,_,xp,yn⟩ := siblings left right
  have born := RepeatedRecognition.atBirth_layout.mpr
    ⟨show f.action.positive = .lam by rw [act]; rfl,show f.action.negative = .dupNeg by rw [act]; rfl,pi,nj⟩
  obtain ⟨fs,tr,_⟩ := pre.labels
  have hist : r.past = fs.reverse := by simpa using FixedReference.past_of_trace tr
  have order := congrArg List.reverse (hist.symm.trans past)
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at order
  rw [order] at tr
  obtain ⟨s,u,beginning,step,tail⟩ := IdentityForkRecognition.split_at _ tr
  have sp : s.past = older := by simpa using FixedReference.past_of_trace beginning
  have base := (RefState.initialNet_of_steps beginning.steps).trans (RefState.initialNet_of_steps pre).symm
  have kept := waitAlong tail (members step born).1 (members step born).2 (by simpa using away)
  exact ⟨⟨older,newer,f,s,u,past,beginning,step,tail,by simpa using kept,born,
    by simpa only [atNode,sp,base] using xp,by simpa only [atNode,sp,base] using yn⟩⟩

/-- Read the syntax mark of the copied object and the binder mark of
    the requesting fan from the two parents of the producing spread. -/
def marks (I : Input) (x y : Tree) : Option RepeatedRecognition.CopyKey := do
  let .syntax obj ← ProducerLineageTransport.evaluate I x | none
  let lab ← ProducerLineageTransport.evaluate I y
  let q ← lab.request
  return ⟨obj,q.binder⟩

def marksAt (I : Input) (fs : List Frame) (f : Frame) : Option RepeatedRecognition.CopyKey := do
  let .syntax obj ← (Lineage.history I fs).lookup f.positiveId | none
  let lab ← (Lineage.history I fs).lookup f.negativeId
  let q ← lab.request
  return ⟨obj,q.binder⟩

private theorem principals (fire : RefFire o r f u) :
    (f.positiveId,f.action.positive) ∈ r.net.nodes ∧ (f.negativeId,f.action.negative) ∈ r.net.nodes := by
  cases fire with | fire act _ => exact ⟨act.2.1,act.2.2.1⟩

theorem Birth.marks (b : Birth o I.net r p n x y) : marksAt I b.older b.frame = marks I x y := by
  have sp : b.fromState.past = b.older := by simpa using FixedReference.past_of_trace b.earlier
  have live := principals b.fire
  simp only [marksAt,← sp,ProducerLineageTransport.label I b.earlier.steps live.1 b.pos,
    ProducerLineageTransport.label I b.earlier.steps live.2 b.neg,GeneralLambdaSiblings.marks]

private theorem keepPorts (I : Input) (tr : Trace (RefFire o) fs u r)
    (keep : ∀ f ∈ fs, survived f p n) (j : Bool) :
    Lineage.atPort I ⟨r⟩ p j = Lineage.atPort I ⟨u⟩ p j ∧
    Lineage.atPort I ⟨r⟩ n j = Lineage.atPort I ⟨u⟩ n j := by
  induction tr with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s f u fs r edge _ ih =>
    obtain ⟨pm,nm,pi,pj,ni,nj⟩ := keep f (.head _)
    have before : f.before = s.net := by cases edge; rfl
    obtain ⟨atP,atN⟩ := ih (fun e he => keep e (.tail _ he))
    exact ⟨atP.trans (Lineage.atPort_after_other edge (before ▸ pm) pi pj j),
      atN.trans (Lineage.atPort_after_other edge (before ▸ nm) ni nj j)⟩

/-- Each branch keeps the requesting use mark. The two fronts carry the
    binder and body sockets of the same marked lambda object respectively. -/
theorem Birth.ports (b : Birth o I.net r p n x y)
    (object : ProducerLineageTransport.evaluate I x = some (.syntax m))
    (request : (ProducerLineageTransport.evaluate I y).bind Label.request = some q) (j : Bool) :
    Lineage.atPort I ⟨r⟩ p j = some ⟨m,.binder,q.branch j⟩ ∧
    Lineage.atPort I ⟨r⟩ n j = some ⟨m,.body,q.branch j⟩ := by
  obtain ⟨lab,label,req⟩ := Option.bind_eq_some_iff.mp request
  have live := principals b.fire
  have px := (ProducerLineageTransport.label I b.earlier.steps live.1 b.pos).trans object
  have ny := (ProducerLineageTransport.label I b.earlier.steps live.2 b.neg).trans label
  obtain ⟨ha,hb,hp,hn⟩ := RepeatedRecognition.atBirth_layout.mp b.born
  obtain ⟨atP,atN⟩ := keepPorts I b.later (by simpa using b.residence) j
  let move (a : Nat) := Lineage.atPort I ⟨b.toState⟩ a j
  exact ⟨atP.trans ((congrArg move hp).trans (NativeLamOrigin.front_port b.fire ha hb px ny req .binder j)),
    atN.trans ((congrArg move hn).trans (NativeLamOrigin.front_port b.fire ha hb px ny req .body j))⟩

/-- Specializing the independent input labels to the repeated expression
    recovers its existing common-birth locator on any oracle's history. -/
theorem repeatedKey (pre : Steps (RefStep o) k RepeatedTrace.initial r)
    (left : atNode r p .dupPos = some (.output spread 2 x y))
    (right : atNode r n .dupNeg = some (.output spread 3 x y))
    (found : marks RepeatedMeetings.input x y = some key) :
    RepeatedRecognition.birthKey r.past p n = some key := by
  obtain ⟨b⟩ := native pre left right
  apply RepeatedRecognition.birthKey_iff.mpr
  refine ⟨b.newer,b.frame,b.older,b.past,b.residence,b.born,?_⟩
  change marksAt RepeatedMeetings.input b.older b.frame = some key
  exact (Birth.marks (I := RepeatedMeetings.input) b).trans found

end S8S10.PortOrigin.GeneralLambdaSiblings
