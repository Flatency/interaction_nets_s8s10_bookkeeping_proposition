import S8S10.ProducerShellPorts
import S8S10.GeneralLambdaSiblings
import S8S10.GroupedResidualPins
import S8S10.FanChainFrames

namespace S8S10.PortOrigin.ProducerShellNative

open Development (Mark)
open SocketCausality (Tree extract feasible atNode)
open FrozenSocketOrigins (Origin Object locate)
open GroupedRequestOrigins (History Request route)
open CompleteMeetingKeys (vertex)
open ProducerShellPorts (fromTree)
open Schedule (Steps)

private abbrev aux (positive : Bool) : Nat := if positive then 0 else 1
private abbrev fan (positive : Bool) : Tag := if positive then .dupPos else .dupNeg

private theorem front_data (hit : SocketRowHistory.front g tree k = some tickets) :
    ∃ h req q obj l r, locate g tree = some (.front (.node .lam h) k req) ∧
      h.marks = [obj] ∧ FrozenSocketOrigins.reqMarks req = some q ∧
      q.uses.first = [l] ∧ q.uses.second = [r] ∧
      tickets = ⟨Lineage.inserted l obj,Lineage.inserted r obj⟩ := by
  obtain ⟨_,found,more⟩ := Option.bind_eq_some_iff.mp hit
  split at more <;> try contradiction
  obtain ⟨_,check,more⟩ := Option.bind_eq_some_iff.mp more
  unfold guard at check
  split at check <;> try contradiction
  split at more <;> try contradiction
  obtain ⟨q,request,more⟩ := Option.bind_eq_some_iff.mp more
  split at more <;> try contradiction
  split at more <;> try contradiction
  cases more
  refine ⟨_,_,_,_,_,_,?_,by assumption,request,by assumption,by assumption,rfl⟩
  simpa only [beq_iff_eq.mp (by assumption : (_ == k) = true)] using found

private theorem lam_spread {a : Action}
    (valid : (nativeRhs (a.pairing.getD false) a.positive a.negative).isSome)
    (moving : a.positive = .dupPos ∨ a.negative = .dupNeg)
    (passive : (if a.positive == .dupPos then a.negative else a.positive) = .lam) :
    a.positive = .lam ∧ a.negative = .dupNeg := by
  rcases moving with pos | neg
  · simp [pos] at passive
    rw [pos,passive] at valid
    contradiction
  · by_cases pos : a.positive = .dupPos
    · simp [pos,neg] at passive
    · exact ⟨by simpa [pos] using passive,neg⟩

private theorem copy_slot {tag : Tag} {rhs : Net Tag}
    (patch : nativeRhs bit .lam .dupNeg = some rhs)
    (decl : rhs.nodes.lookup slot = some tag)
    (way : route rhs false .lam slot = some (.copy branch)) : tag = .lam := by
  cases bit <;> cases patch
  all_goals rcases slot with _ | (_ | (_ | (_ | rest))) <;> first
    | exact (Option.some.inj decl).symm
    | cases way
    | cases decl

/-- A frozen lambda object at a real producer has physical LAM tag, even when
    its history includes earlier copies. -/
private theorem lam_tag (ok : feasible g tree tag = true)
    (frozen : locate g tree = some (.object (.node .lam h))) : tag = .lam := by
  induction tree generalizing tag h with
  | input name =>
    obtain ⟨⟨_,v⟩,res,rest⟩ := Option.bind_eq_some_iff.mp frozen
    have same : v = tag := by simpa [feasible,res] using ok
    cases name <;> obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    · cases rest; exact same.symm
    · cases rest; exact same.symm
    · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      cases rest
  | output a slot l r ihl ihr =>
    obtain ⟨lo,lp,rest⟩ := Option.bind_eq_some_iff.mp frozen
    obtain ⟨ro,rp,rest⟩ := Option.bind_eq_some_iff.mp rest
    unfold FrozenSocketOrigins.birth at rest
    dsimp only at rest
    obtain ⟨_,active,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨q,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest <;> try contradiction
    rename_i obj passive
    obtain ⟨rhs,patch,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨dir,way,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases dir with
    | front => cases rest
    | copy b =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      cases obj with
      | splitter => cases rest
      | node kind prev =>
        cases rest
        have parents := DynamicBinderAncestry.inputs ok
        have ptag : (if a.positive == .dupPos then a.negative else a.positive) = .lam := by
          split at passive <;> rename_i side
          · exact (if_pos side).trans (ihr parents.2 (rp.trans (congrArg some passive)))
          · exact (if_neg side).trans (ihl parents.1 (lp.trans (congrArg some passive)))
        have acts : a.positive = .dupPos ∨ a.negative = .dupNeg := by
          unfold guard at active
          split at active <;> first | contradiction | exact (Bool.or_eq_true_iff.mp (by assumption)).imp beq_iff_eq.mp beq_iff_eq.mp
        obtain ⟨pa,na⟩ := lam_spread (by simp [patch]) acts ptag
        have decl := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
        change ((nativeRhs _ _ _).bind _) = _ at decl
        rw [patch] at decl
        exact copy_slot (pa ▸ na ▸ patch) decl (by simpa [pa,na] using way)

private theorem input_not_front (found : locate g (.input name) = some (.front obj k q)) : False := by
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp found
  cases name <;> obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  · cases rest
  · cases rest
  · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases rest

private theorem lam_front (ok : feasible g (.output a slot p n) (fan pos) = true)
    (found : locate g (.output a slot p n) = some (.front (.node .lam h) (aux pos) req)) :
    a.positive = .lam ∧ a.negative = .dupNeg ∧ slot = 2 + aux pos ∧
    locate g p = some (.object (.node .lam h)) ∧
    ∃ moving, locate g n = some moving ∧ moving.request = some req := by
  obtain ⟨left,right,parent,arms,lp,rn,lay,fork,passive,order⟩ :=
    GroupedResidualPins.front_parent found
  have parents := DynamicBinderAncestry.inputs ok
  have kind : (if a.positive == .dupPos then a.negative else a.positive) = .lam := by
    split at passive <;> rename_i side
    · exact (if_pos side).trans (lam_tag parents.2 (rn.trans (congrArg some passive)))
    · exact (if_neg side).trans (lam_tag parents.1 (lp.trans (congrArg some passive)))
  have layout := lay
  unfold PropagatedSocket.frontLayout at layout
  obtain ⟨_,active,rest⟩ := Option.bind_eq_some_iff.mp layout
  obtain ⟨rhs,patch,_⟩ := Option.bind_eq_some_iff.mp rest
  have acts : a.positive = .dupPos ∨ a.negative = .dupNeg := by
    unfold guard at active
    split at active <;> first | contradiction | exact (Bool.or_eq_true_iff.mp (by assumption)).imp beq_iff_eq.mp beq_iff_eq.mp
  obtain ⟨pa,na⟩ := lam_spread (by simp [patch]) acts kind
  have off : (a.positive == Tag.dupPos) = false := by simp [pa]
  simp only [off,Bool.false_eq_true,↓reduceIte] at passive fork
  have decl := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  change ((nativeRhs _ _ _).bind _) = _ at decl
  rw [pa,na] at decl
  have index : slot = 2 + aux pos := by
    cases bit : a.pairing.getD false <;> rw [bit] at decl <;> cases pos <;>
      rcases slot with _ | (_ | (_ | (_ | _))) <;> first | rfl | cases decl
  have armOrder : arms = ⟨false,true⟩ := by
    cases a with | mk positive negative choice =>
      dsimp only at pa na
      subst positive negative
      subst slot
      cases pos <;> cases choice with
      | none => exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj lay)).2).2.symm
      | some bit => cases bit <;> exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj lay)).2).2.symm
  rw [armOrder] at order
  have unchanged : req = parent := by
    rw [order]
    cases parent with | mk owner cut uses => cases uses; rfl
  exact ⟨pa,na,index,lp.trans (congrArg some passive),right,rn,unchanged ▸ fork⟩

/-- A single fan's birth inside the supplied execution. Its two receipts are
    the marked lambda inserted at the two uses of the original caller. -/
structure Birth (t : Term) (A : Placement) (o : Oracle) (r : RefState)
    (id : Nat) (positive : Bool) (tickets : Branches Mark) where
  newer : List Frame
  frame : Frame
  older : List Frame
  past : r.past = newer ++ frame :: older
  reachable : ∃ k u, Steps (RefStep o) k (refInit A t) ⟨frame.before,older⟩ ∧
    RefFire o ⟨frame.before,older⟩ frame u
  survived : ∀ e ∈ newer, id ≠ e.positiveId ∧ id ≠ e.negativeId
  parents : frame.action.positive = .lam ∧ frame.action.negative = .dupNeg
  handle : id = frame.before.nextId + (2 + aux positive)
  lambdaTree : Tree
  requestTree : Tree
  lambdaInput : extract r.initialNet older frame.positiveId .lam = some lambdaTree
  fanInput : extract r.initialNet older frame.negativeId .dupNeg = some requestTree
  history : History
  request : Request
  objectMark : Mark
  uses : Branches Mark
  markedRequest : SourceSocketPins.Request
  lambdaOrigin : locate r.initialNet lambdaTree = some (.object (.node .lam history))
  fanOrigin : ∃ moving, locate r.initialNet requestTree = some moving ∧ moving.request = some request
  front : locate r.initialNet (.output frame.action (2 + aux positive) lambdaTree requestTree) =
    some (.front (.node .lam history) (aux positive) request)
  lambdaMark : history.marks = [objectMark]
  caller : FrozenSocketOrigins.reqMarks request = some markedRequest
  branches : ∀ i, markedRequest.uses.get i = [uses.get i] ∧
    Source.binderAt t (uses.get i).origin = some markedRequest.caller.origin ∧
    tickets.get i = Lineage.inserted (uses.get i) objectMark

theorem native {id : Nat} (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (name : vertex t r id (fan positive) = some tree)
    (read : fromTree t r.initialNet positive tree = some tickets) :
    Nonempty (Birth t A o r id positive tickets) := by
  obtain ⟨nativeKey,key,read⟩ := Option.bind_eq_some_iff.mp read
  have hit : atNode r id (fan positive) = some nativeKey :=
    (CompleteMeetingKeys.legacy_eq name).trans key
  obtain ⟨h,req,q,obj,l,b,found,objMark,reqMark,left,right,output⟩ := front_data read
  cases nativeKey with
  | input n => exact (input_not_front found).elim
  | output a slot p n =>
    obtain ⟨pa,na,index,lp,rn⟩ := lam_front (SocketCausality.feasible_of_extract hit) found
    obtain ⟨newer,f,older,past,keep,handle,act,px,nx⟩ := GeneralLambdaSiblings.output hit
    obtain ⟨_,_,reach,edge⟩ := refFire_at_history pre past
    have lex := FrozenRequestBinding.marks (FrozenRequestBinding.located (RefState.source_of_steps ct pre) found).2 reqMark
    refine ⟨⟨newer,f,older,past,⟨_,_,reach,edge⟩,keep,act ▸ ⟨pa,na⟩,index ▸ handle,p,n,
      ?_,?_,h,req,obj,⟨l,b⟩,q,lp,rn,?_,objMark,reqMark,?_⟩⟩
    · simpa only [act,pa] using px
    · simpa only [act,na] using nx
    · simpa only [act,← index] using found
    · intro i
      cases i
      · exact ⟨left,(lex false l (by simp [Branches.get,left])).2,output ▸ rfl⟩
      · exact ⟨right,(lex true b (by simp [Branches.get,right])).2,output ▸ rfl⟩

/-- Follow the newborn principal to the old binder/body socket and each
    auxiliary to the same socket of its own lambda copy. The copy principal
    returns to the corresponding arm of the consumed negative fan. -/
theorem Birth.wiring {id : Nat} (b : Birth t A o r id positive tickets) :
    ∃ rhs, TotalProducerHistory.rhs b.frame.action = some rhs ∧
      rhs.nodes.lookup (2 + aux positive) = some (fan positive) ∧
      Readback.mate rhs (.port (2 + aux positive) 0) = some (.pin (aux positive)) ∧
      ∀ i : Bool, rhs.nodes.lookup i.toNat = some .lam ∧
        Readback.mate rhs (.port (2 + aux positive) (1 + i.toNat)) =
          some (.port i.toNat (1 + aux positive)) ∧
        Readback.mate rhs (.port i.toNat 0) = some (.pin (2 + i.toNat)) := by
  unfold TotalProducerHistory.rhs
  rw [b.parents.1,b.parents.2]
  cases b.frame.action.pairing.getD false <;> cases positive <;>
    exact ⟨_,rfl,rfl,rfl,fun i => by cases i <;> exact ⟨rfl,rfl,rfl⟩⟩

/-- Two independently scheduled occurrences of the same single-end name
    have the same tickets, with a birth witness from each execution. -/
theorem across {id other : Nat} (ct : t.Closed)
    (first : Steps (RefStep o) k (refInit A t) r)
    (second : Steps (RefStep q) l (refInit A t) s)
    (one : vertex t r id (fan positive) = some tree)
    (two : vertex t s other (fan positive) = some tree)
    (read : fromTree t r.initialNet positive tree = some tickets) :
    fromTree t s.initialNet positive tree = some tickets ∧
      Nonempty (Birth t A o r id positive tickets) ∧
      Nonempty (Birth t A q s other positive tickets) := by
  have base := (RefState.initialNet_of_steps second).trans (RefState.initialNet_of_steps first).symm
  have same := base.symm ▸ read
  exact ⟨same,native ct first one read,native ct second two same⟩

/-- Invert the successful lambda-ticket read at a feasible native output.
    The port number is interpreted at the polarity of that particular fan. -/
theorem front_action (pos : Bool)
    (ok : feasible g (.output a slot p n) (if pos then .dupPos else .dupNeg) = true)
    (got : SocketRowHistory.front g (.output a slot p n) (if pos then 0 else 1) = some tickets) :
    a.positive = .lam ∧ a.negative = .dupNeg ∧ slot = 2 + (if pos then 0 else 1) := by
  obtain ⟨_,_,_,_,_,_,found,_⟩ := front_data got
  obtain ⟨l,r,slot,_,_⟩ := lam_front (pos := pos) ok found
  exact ⟨l,r,slot⟩

end S8S10.PortOrigin.ProducerShellNative
