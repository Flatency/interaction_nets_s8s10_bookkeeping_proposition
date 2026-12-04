import S8S10.ProducerShellNative
import S8S10.ProducerForkPorts
import S8S10.GroupedSocketSingleton
import S8S10.NativePortInduction

namespace S8S10.PortOrigin.LambdaCopyPortBindings

open Source (Addr)
open Development (Mark Marked)
open GroupedRequestOrigins (History Request)
open FrozenSocketOrigins (Origin locate)
open CompleteMeetingKeys (legacy vertex)
open ProducerShellPorts (fromTree)

abbrev Producer := TotalProducerHistory.Tree CompiledSiteNames.Name
abbrev copyAction := actionOf .lam .dupNeg false
abbrev aux (positive : Bool) : Nat := if positive then 0 else 1
abbrev fanTag (positive : Bool) : Tag := if positive then .dupPos else .dupNeg

def frontTree (p n : Producer) (positive : Bool) : Producer :=
  .output copyAction (2 + aux positive) p n

/-- Decode each consumed producer independently in the compiled input. -/
def origin (t : Term) (g : Net Tag) (tree : Producer) : Option Origin :=
  (legacy (SourcePlacementRecovery.fromGraph g) t g tree).bind (locate g)

structure CopyInputs (t : Term) (g : Net Tag) (p n : Producer) where
  history : History
  moving : Origin
  request : Request
  lambdaOrigin : origin t g p = some (.object (.node .lam history))
  fanOrigin : origin t g n = some moving
  movingRequest : moving.request = some request

structure Parents (t : Term) (g : Net Tag) (p n : Producer) extends CopyInputs t g p n where
  objectMark : Mark
  markedRequest : SourceSocketPins.Request
  uses : Branches Mark
  objectSingleton : history.marks = [objectMark]
  requestMarks : FrozenSocketOrigins.reqMarks request = some markedRequest
  useSingleton : ∀ i, markedRequest.uses.get i = [uses.get i]

def Parents.tickets (h : Parents t g p n) : Branches Mark :=
  ⟨Lineage.inserted h.uses.first h.objectMark,Lineage.inserted h.uses.second h.objectMark⟩

theorem Parents.ticket (h : Parents t g p n) (i : Bool) :
    h.tickets.get i = Lineage.inserted (h.uses.get i) h.objectMark := by
  cases i <;> rfl

private theorem front_birth (h : History) (moving : Origin) (q : Request)
    (incoming : moving.request = some q) (positive : Bool) :
    FrozenSocketOrigins.birth copyAction (2 + aux positive) (.object (.node .lam h)) moving =
      some (.front (.node .lam h) (aux positive) q) := by
  cases q with
  | mk owner cut uses =>
    cases uses
    have side : (copyAction.positive == Tag.dupPos) = false := rfl
    cases positive <;> simp only [FrozenSocketOrigins.birth,side,Bool.false_eq_true,↓reduceIte,incoming] <;> rfl

/-- The two front principals attach to the old lambda's binder and body.
    Their auxiliary sockets inherit both branches in the incoming order. -/
theorem CopyInputs.front (h : CopyInputs t g p n) (positive : Bool) :
    origin t g (frontTree p n positive) = some (.front (.node .lam h.history) (aux positive) h.request) := by
  obtain ⟨l,lp,obj⟩ := Option.bind_eq_some_iff.mp h.lambdaOrigin
  obtain ⟨r,rn,req⟩ := Option.bind_eq_some_iff.mp h.fanOrigin
  simpa [origin,frontTree,legacy,lp,rn,locate,obj,req] using
    front_birth h.history h.moving h.request h.movingRequest positive

/-- Every mark on an incoming branch contributes through the existing
    grouped copy history, including when a nested split narrows its uses. -/
theorem CopyInputs.grouped (h : CopyInputs t g p n) (positive : Bool) :
    (legacy (SourcePlacementRecovery.fromGraph g) t g (frontTree p n positive)).bind
        (fun tree => GroupedLambdaSockets.front g tree (aux positive)) =
      some ⟨(h.request.through false h.history).marks,(h.request.through true h.history).marks⟩ := by
  obtain ⟨_,translated,born⟩ := Option.bind_eq_some_iff.mp (h.front positive)
  simp [translated,GroupedLambdaSockets.front,born,guard]

/-- Each incoming use is bound to the recorded caller in the original term. -/
theorem Parents.lexical (h : Parents t g p n) (input : Readback.graphInput? (graphOf g) = some t) (i : Bool) :
    (h.uses.get i).copies = h.markedRequest.caller.copies ∧
      Source.binderAt t (h.uses.get i).origin = some h.markedRequest.caller.origin := by
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp (h.toCopyInputs.front true)
  exact FrozenRequestBinding.marks (FrozenRequestBinding.located input found).2 h.requestMarks i _
    (by rw [h.useSingleton]; simp)

/-- Reading both RHS fronts succeeds from the two input origins and the
    marked use at each incoming auxiliary. -/
theorem Parents.decoded (h : Parents t g p n) (positive : Bool) :
    fromTree t g positive (frontTree p n positive) = some h.tickets := by
  obtain ⟨_,translated,born⟩ := Option.bind_eq_some_iff.mp (h.toCopyInputs.front positive)
  have left : h.markedRequest.uses.first = [h.uses.first] := h.useSingleton false
  have right : h.markedRequest.uses.second = [h.uses.second] := h.useSingleton true
  simp [fromTree,translated,SocketRowHistory.front,born,h.objectSingleton,
    h.requestMarks,left,right,Parents.tickets,aux,guard]

theorem Parents.arm (h : Parents t g p n) (positive i : Bool) (xs : List Addr) (s : Marked) :
    ProducerForkPorts.map t g positive (frontTree p n positive) xs s i =
      ProducerShellPorts.arm t s positive (Lineage.inserted (h.uses.get i) h.objectMark) := by
  rw [ProducerForkPorts.shell_arm (h.decoded positive)]
  simp [ProducerShellPorts.map,h.decoded,h.ticket]

private theorem shell_mem (t : Term) (s : Marked) (ticket : Mark) (q : Addr) :
    q ∈ (LambdaSocketRows.shells s t ticket []).map Prod.fst ↔
      ∃ m b, RepeatedLocalHistory.subtree s q = some (.lam m b) ∧ LambdaSocketRows.accepts t ticket m = true := by
  constructor
  · rintro mem
    obtain ⟨⟨_,m,b⟩,shell,rfl⟩ := List.mem_map.mp mem
    exact ⟨m,b,(LambdaSocketGeometry.shell_iff.mp shell).2⟩
  · rintro ⟨m,b,sub,adm⟩
    exact List.mem_map.mpr ⟨(q,m,b),LambdaSocketGeometry.shell_iff.mpr ⟨by simp,sub,adm⟩,rfl⟩

theorem Parents.defined_iff (h : Parents t g p n) (positive i : Bool) (xs : List Addr) (s : Marked) :
    (ProducerForkPorts.map t g positive (frontTree p n positive) xs s i).isSome = true ↔
      ∃ q m b, RepeatedLocalHistory.subtree s q = some (.lam m b) ∧
        LambdaSocketRows.accepts t (Lineage.inserted (h.uses.get i) h.objectMark) m = true := by
  rw [h.arm,ProducerShellPorts.arm]
  simp only [← shell_mem]
  generalize (LambdaSocketRows.shells s t _ []).map Prod.fst = roots
  cases roots <;> cases positive <;> simp

private theorem binary_of_accepts (ok : LambdaSocketRows.accepts t ticket m = true) :
    GroupedSocketSingleton.binaryTicket t ticket := by
  intro use mem
  have chosen := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 use mem
  unfold LambdaSocketRows.fork at chosen
  cases found : Source.binderAt t use with
  | none => simp [found] at chosen
  | some b =>
    simp only [found,bind,Option.bind] at chosen
    split at chosen
    · exact ⟨b,_,_,rfl,by assumption⟩
    · contradiction

/-- Singleton use groups describe this native birth. A present source
    arm additionally requires every copy address to have a binary binder. -/
theorem Parents.none_of_nonbinary (h : Parents t g p n) (i : Bool)
    (bad : ¬ GroupedSocketSingleton.binaryTicket t (Lineage.inserted (h.uses.get i) h.objectMark))
    (positive : Bool) (xs : List Addr) (s : Marked) :
    ProducerForkPorts.map t g positive (frontTree p n positive) xs s i = none := by
  cases reading : ProducerForkPorts.map t g positive (frontTree p n positive) xs s i with
  | none => rfl
  | some f =>
    obtain ⟨_,_,_,_,yes⟩ := (h.defined_iff positive i xs s).mp (by simp [reading])
    exact (bad (binary_of_accepts yes)).elim

/-- Even a singleton branch of a deeper compiler split has no binary
    observation when its original caller has a different total use count. -/
theorem Parents.none_of_caller_arity (h : Parents t g p n) (input : Readback.graphInput? (graphOf g) = some t)
    (arity : (Source.usesOf t h.markedRequest.caller.origin).length ≠ 2)
    (positive i : Bool) (xs : List Addr) (s : Marked) :
    ProducerForkPorts.map t g positive (frontTree p n positive) xs s i = none := by
  apply h.none_of_nonbinary i _ positive xs s
  intro binary
  obtain ⟨owner,l,r,bound,uses⟩ := binary (h.uses.get i).origin (by simp [Lineage.inserted])
  cases Option.some.inj (bound.symm.trans (h.lexical input i).2)
  exact arity (by simp [uses])

/-- The binder front selects the admitted lambda itself. The body front
    selects variables below the body of any admitted lambda at this cut. -/
def InScope (s : Marked) (t : Term) (ticket : Mark) (positive : Bool) (v a : Addr) : Prop :=
  ∃ q : Addr, (∃ m b, RepeatedLocalHistory.subtree s q = some (.lam m b) ∧ LambdaSocketRows.accepts t ticket m = true) ∧
    (if positive then a = q else (q ++ [Branch.body]).isPrefixOf v = true)

theorem arm_scope (t : Term) (s : Marked) (ticket : Mark) (positive : Bool) (v a : Addr) :
    (∃ arm, ProducerShellPorts.arm t s positive ticket = some arm ∧ arm v a = true) ↔
      InScope s t ticket positive v a := by
  unfold InScope
  simp only [← shell_mem t s ticket]
  unfold ProducerShellPorts.arm
  generalize (LambdaSocketRows.shells s t ticket []).map Prod.fst = roots
  cases roots with
  | nil => simp
  | cons root roots =>
    cases positive <;> simp [List.any_eq_true]

/-- On every legal finite source cut, the current Lamping binding loop
    and the two input marks determine this newborn auxiliary's membership. -/
theorem Parents.binding_loop (h : Parents t g p n) (ct : t.Closed)
    (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some s)
    {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {graph : Lamping.Graph.Net Lamping.AG.signature N B W} {root : B}
    (matching : Lamping.AG.Matches graph root (LampingProjection.encode s.erase))
    (positive i : Bool) (v a : Addr) :
    (∃ arm, ProducerForkPorts.map t g positive (frontTree p n positive) xs s i = some arm ∧
      arm v a = true ∧ CompletePortLamping.transported t xs s v a) ↔
      InScope s t (Lineage.inserted (h.uses.get i) h.objectMark) positive v a ∧
      ∃ es, LampingBindingCursor.LexicalLoop graph root v a es := by
  rw [h.arm,CompletePortLamping.transported,AddressWireTransport.input ct ran,
    ← LampingBindingCursor.binding_iff matching,← arm_scope]
  constructor
  · rintro ⟨arm,found,yes,edge⟩
    exact ⟨⟨arm,found,yes⟩,edge⟩
  · rintro ⟨⟨arm,found,yes⟩,edge⟩
    exact ⟨arm,found,yes,edge⟩

/-- Compose two independently decoded fronts on one finite source cut.
    The full marks identify the queried occurrence pair in the public table.
    The two inputs may have been produced by different lambda copies. -/
theorem Parents.marked_cell (pos : Parents t g p n) (neg : Parents t g p' n') (ct : t.Closed)
    (ran : FiniteSourceHistory.run (FiniteSourceHistory.initial t) xs = some s)
    {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {graph : Lamping.Graph.Net Lamping.AG.signature N B W} {root : B}
    (matching : Lamping.AG.Matches graph root (LampingProjection.encode s.erase))
    (varAt : RepeatedSource.markAt s v = some x) (lambdaAt : RepeatedSource.markAt s a = some b)
    (i j : Bool) :
    let k := (frontTree p n true,frontTree p' n' false)
    let rows := CompletePortLamping.table s (CompletePortLamping.transported t xs s)
      (CompletePortLamping.ports ProducerForkPorts.map t g k xs s)
    (∃ ws, rows i j = some ws ∧ (x,b) ∈ ws) ↔
      InScope s t (Lineage.inserted (pos.uses.get i) pos.objectMark) true v a ∧
      InScope s t (Lineage.inserted (neg.uses.get j) neg.objectMark) false v a ∧
      ∃ es, LampingBindingCursor.LexicalLoop graph root v a es := by
  intro k rows
  have report : CompletePortLamping.graphReports ProducerForkPorts.map t g k xs rows := ⟨s,ran,rfl⟩
  rw [CompletePortLamping.report_cell ct report ran varAt lambdaAt,← arm_scope,← arm_scope,
    ← LampingBindingCursor.binding_iff matching]
  simp only [CompletePortLamping.ports,k,pos.arm,neg.arm]
  constructor
  · rintro ⟨l,r,hl,hr,inL,inR,wire⟩
    exact ⟨⟨l,hl,inL⟩,⟨r,hr,inR⟩,wire⟩
  · rintro ⟨⟨l,hl,inL⟩,⟨r,hr,inR⟩,wire⟩
    exact ⟨l,r,hl,hr,inL,inR,wire⟩

theorem front_vertex (fire : RefFire o r f u)
    (lam : f.action.positive = .lam) (dup : f.action.negative = .dupNeg)
    (left : vertex t r f.positiveId .lam = some p) (right : vertex t r f.negativeId .dupNeg = some n)
    (positive : Bool) :
    vertex t u (f.before.nextId + (2 + aux positive)) (fanTag positive) = some (frontTree p n positive) := by
  have act : f.action = copyAction := by
    cases fire with
    | @fire _ _ a b _ _ _ =>
      change a = Tag.lam at lam
      change b = Tag.dupNeg at dup
      subst a; subst b
      rfl
  have patch : ∃ net, TotalProducerHistory.rhs f.action = some net ∧
      net.nodes.lookup (2 + aux positive) = some (fanTag positive) := by
    rw [act]
    cases positive <;> exact ⟨_,rfl,rfl⟩
  obtain ⟨net,selected,decl⟩ := patch
  have name := NativePortInduction.newborn fire (by simpa only [lam] using left)
    (by simpa only [dup] using right) selected decl
  simpa only [frontTree,act] using name

theorem CopyInputs.grouped_at_fire (h : CopyInputs t r.initialNet p n) (fire : RefFire o r f u)
    (lam : f.action.positive = .lam) (dup : f.action.negative = .dupNeg)
    (left : vertex t r f.positiveId .lam = some p) (right : vertex t r f.negativeId .dupNeg = some n)
    (positive : Bool) :
    vertex t u (f.before.nextId + (2 + aux positive)) (fanTag positive) = some (frontTree p n positive) ∧
      (legacy (SourcePlacementRecovery.fromGraph u.initialNet) t u.initialNet (frontTree p n positive)).bind
        (fun tree => GroupedLambdaSockets.front u.initialNet tree (aux positive)) =
        some ⟨(h.request.through false h.history).marks,(h.request.through true h.history).marks⟩ := by
  rw [fire.initialNet_eq]
  exact ⟨front_vertex fire lam dup left right positive,h.grouped positive⟩

/-- A real LAM/DUP− interaction creates both named fronts. The binder and
    body auxiliary at either branch carry the same inserted lambda ticket
    and apply it to the current source cut according to their own polarity. -/
theorem Parents.at_fire (h : Parents t r.initialNet p n) (ct : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r) (fire : RefFire o r f u)
    (lam : f.action.positive = .lam) (dup : f.action.negative = .dupNeg)
    (left : vertex t r f.positiveId .lam = some p) (right : vertex t r f.negativeId .dupNeg = some n)
    (positive : Bool) :
    let id := f.before.nextId + (2 + aux positive)
    vertex t u id (fanTag positive) = some (frontTree p n positive) ∧
      fromTree t u.initialNet positive (frontTree p n positive) = some h.tickets ∧
      Nonempty (ProducerShellNative.Birth t A o u id positive h.tickets) ∧
      ∀ i, Source.binderAt t (h.uses.get i).origin = some h.markedRequest.caller.origin ∧
        ∀ xs s, ProducerForkPorts.map t u.initialNet positive (frontTree p n positive) xs s i =
          ProducerShellPorts.arm t s positive (Lineage.inserted (h.uses.get i) h.objectMark) := by
  have name := front_vertex fire lam dup left right positive
  have read : fromTree t u.initialNet positive (frontTree p n positive) = some h.tickets := by
    rw [fire.initialNet_eq]
    exact h.decoded positive
  refine ⟨name,read,ProducerShellNative.native ct (pre.snoc ⟨f,fire⟩) name read,fun i => ?_⟩
  refine ⟨(h.lexical (RefState.source_of_steps ct pre) i).2,fun xs s => ?_⟩
  rw [fire.initialNet_eq]
  exact h.arm positive i xs s

end S8S10.PortOrigin.LambdaCopyPortBindings
