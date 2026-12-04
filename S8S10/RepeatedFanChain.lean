import S8S10.CopyChainPending
import S8S10.CopyChainTrace
import S8S10.NativeCommOrigin
import S8S10.NativeLamOrigin
import S8S10.FanChainFrames
import S8S10.FanChainTransfer
import S8S10.IdentityBindingRead

namespace S8S10.PortOrigin.RepeatedFanChain

open Development (Mark Marked)
open FanChainTrace (Event Path)
open FanChainTransfer (Socket Links)
open FiniteFanChain (CopyOp Step)
open CopyChainTrace (commEvent spreadEvent endpoint)
open RepeatedEveryPrefix (sourceInput)
open RepeatedRecognition (callKey)
open RepeatedBinderHistory (positive negative)

private def lamSide : Polarity → LamSide
  | .pos => .binder
  | .neg => .body

/-- Only the identity example identifies the variable with the immediate body. -/
def identityTarget (s : Polarity) (m : Mark) : Mark := match s with
  | .pos => m
  | .neg => {m with origin := m.origin ++ [.body]}

private abbrev Fan := FanChainTrace.Cell

private def view (j : Bool) (_ : Fan) : Lineage.Label → Option Mark
  | .fork q => some (q.branch j)
  | .front q (some (m,s)) => some (IdentityBindingRead.identityMark ⟨m,s,q.branch j⟩)
  | _ => none

private abbrev key (j : Bool) := Socket.carrier (view j)
private abbrev read := Socket.read sourceInput

private def commArgument (older : List Frame) (f : Frame) (i : Bool) : Socket :=
  ⟨older,f.positiveId,fun l => l.request.map (·.branch i)⟩

private def spreadArgument (older : List Frame) (f : Frame) (s : Polarity) : Socket :=
  ⟨older,f.positiveId,fun l => match l with
    | .syntax m => some (identityTarget s m)
    | _ => none⟩

private theorem after_fire (fire : RefFire o r f u) : u.past = f :: r.past := by cases fire; rfl

private theorem comm_local (fire : RefFire o ⟨f.before,older⟩ f u)
    (comm : f.action = actionOf .dupPos .dupNeg false)
    (caller : ((Lineage.history sourceInput older).lookup f.positiveId).bind Lineage.Label.request = some q)
    (use : (Lineage.history sourceInput older).lookup f.negativeId = some (.fork orig)) (i j : Bool) :
    (Lineage.history sourceInput (f :: older)).lookup (commEvent f i).output.id =
      some (.fork {orig with binder := Lineage.inserted (q.branch i) orig.binder}) ∧
    Nonempty (Step read (key j older (commEvent f i).input) (key j (f :: older) (commEvent f i).output)
      (.asObject (q.branch i))) := by
  have born := (NativeCommOrigin.offspring fire comm caller use i).1
  rw [after_fire fire] at born
  refine ⟨born, ⟨commArgument older f i, ?_, ?_⟩⟩
  · unfold read Socket.read commArgument
    cases h : (Lineage.history sourceInput older).lookup f.positiveId <;> simp [h] at caller ⊢
    exact ⟨q,caller,rfl⟩
  · change (((Lineage.history sourceInput (f::older)).lookup (f.before.nextId+i.toNat)).bind _) =
      (((Lineage.history sourceInput older).lookup f.negativeId).bind (view j (commEvent f i).input)).map _
    rw [born,use]
    exact congrArg some (NativeCommOrigin.copied_branch q orig i j)

private theorem spread_local (fire : RefFire o ⟨f.before,older⟩ f u)
    (birth : RepeatedRecognition.atBirth f p n)
    (obj : (Lineage.history sourceInput older).lookup f.positiveId = some (.syntax m))
    (fork : (Lineage.history sourceInput older).lookup f.negativeId = some (.fork q))
    (s : Polarity) (j : Bool) :
    (Lineage.history sourceInput (f :: older)).lookup (endpoint p n s) =
      some (.front q (some (m,lamSide s))) ∧
    Nonempty (Step read (key j older (spreadEvent f s).input)
      (key j (f :: older) (spreadEvent f s).output) (.asUse (identityTarget s m))) := by
  obtain ⟨a,b,hp,hn⟩ := RepeatedRecognition.atBirth_layout.mp birth
  have raw := NativeLamOrigin.front_label fire a b obj fork (q := q) rfl (lamSide s)
  rw [after_fire fire] at raw
  have born : (Lineage.history sourceInput (f :: older)).lookup (endpoint p n s) =
      some (.front q (some (m,lamSide s))) := by
    cases s <;> simpa only [endpoint,hp,hn,lamSide] using raw
  refine ⟨born, ⟨spreadArgument older f s, ?_, ?_⟩⟩
  · unfold read Socket.read spreadArgument
    rw [obj]
    rfl
  · have addr : (spreadEvent f s).output.id = endpoint p n s := by cases s <;> first | exact hp.symm | exact hn.symm
    have principal : (spreadEvent f s).input.id = f.negativeId := by cases s <;> rfl
    change (((Lineage.history sourceInput (f :: older)).lookup (spreadEvent f s).output.id).bind
      (view j (spreadEvent f s).output)) =
      (((Lineage.history sourceInput older).lookup (spreadEvent f s).input.id).bind
        (view j (spreadEvent f s).input)).map _
    rw [addr,principal,born,fork]
    cases s <;> rfl

/-- A decomposition of one execution at the two selected interactions.
    The copied object identifies the dynamic call together with the COMM row. -/
structure Slice (r : RefState) (p n : Nat) (i : Bool) where
  later : List Frame
  spread : Frame
  between : List Frame
  comm : Frame
  older : List Frame
  atEnd : r.past = later ++ spread :: (between ++ comm :: older)
  survive : ∀ g ∈ later, RepeatedRecognition.survived g p n
  birth : RepeatedRecognition.atBirth spread p n
  object : (Lineage.history sourceInput (between ++ comm :: older)).lookup spread.positiveId =
    some (.syntax (callKey i).object)
  kept : ∀ g ∈ between, CopyChain.Kept g spread.negativeId
  producer : CopyChain.Produced comm older spread.negativeId i

theorem slice_of_chain (chain : CopyChain.Chain r p n i) : Nonempty (Slice r p n i) := by
  obtain ⟨later,spread,other,atEnd,survive,birth,obj,fork⟩ := CopyChain.detect_iff.mp chain
  obtain ⟨between,comm,older,rfl,kept,prod⟩ := CopyChain.forkFrom_iff.mp fork
  exact ⟨⟨later,spread,between,comm,older,atEnd,survive,birth,obj,kept,prod⟩⟩

/-- Read the two operands from this execution's pre-interaction sockets. -/
def Slice.operations (a : Slice r p n i) (s : Polarity) : Option (List CopyOp) := do
  let use ← read (commArgument a.older a.comm i)
  let obj ← read (spreadArgument (a.between ++ a.comm :: a.older) a.spread s)
  return [.asObject use, .asUse obj]

theorem Slice.operations_eq (a : Slice r p n i) (s : Polarity) :
    a.operations s = some [.asObject (positive i), .asUse (identityTarget s (callKey i).object)] := by
  obtain ⟨_,_,caller,_,rfl,_⟩ := RepeatedBinderPorts.requests a.producer.2.2
  unfold Slice.operations read Socket.read commArgument spreadArgument
  rw [caller,a.object]
  cases i <;> rfl

theorem operations_agree (a : Slice r p n i) (b : Slice r' p' n' i) (s : Polarity) :
    a.operations s = b.operations s := (a.operations_eq s).trans (b.operations_eq s).symm

/-- Record the operations supplied by the two local rule proofs and tie
    them to socket reads in exactly the same physical slice. -/
private def Exposed (r : RefState) (p n : Nat) (i j : Bool) (s : Polarity) : Prop :=
  ∃ a : Slice r p n i, ∃ ops, ∃ path : Path a.older r.past (commEvent a.comm i).input
      ⟨endpoint p n s,s⟩ [commEvent a.comm i, spreadEvent a.spread s],
    Links read (key j) path ops ∧ read (key j a.older (commEvent a.comm i).input) = some (negative j) ∧
    a.operations s = some ops

private theorem expose (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (chain : CopyChain.Chain r p n i) (j : Bool) (s : Polarity) :
    Exposed r p n i j s ∧ ∃ q m, (Lineage.history sourceInput r.past).lookup (endpoint p n s) =
      some (.front q (some (m,lamSide s))) := by
  obtain ⟨a⟩ := slice_of_chain chain
  rcases a with ⟨later,spread,between,comm,older,atEnd,survive,birth,obj,kept,prod⟩
  let observed : Slice r p n i := ⟨later,spread,between,comm,older,atEnd,survive,birth,obj,kept,prod⟩
  obtain ⟨_,_,_,fc⟩ := refFire_at_history pre
    (show r.past = (later ++ spread :: between) ++ comm :: older by simpa using atEnd)
  obtain ⟨_,_,_,fs⟩ := refFire_at_history pre atEnd
  let y : Fan := ⟨spread.negativeId,.neg⟩
  let z : Fan := ⟨endpoint p n s,s⟩
  have keptY : ∀ g ∈ between, FanChainTrace.Kept g y := kept
  have keptZ : ∀ g ∈ later, FanChainTrace.Kept g z := by
    intro g hg
    obtain ⟨pTag,nTag,pp,pn,np,nn⟩ := survive g hg
    cases s with
    | pos => exact ⟨pTag,pp,pn⟩
    | neg => exact ⟨nTag,np,nn⟩
  obtain ⟨caller,original,hp,hn,_,originalShape⟩ := RepeatedBinderPorts.requests prod.2.2
  have posReq : ((Lineage.history sourceInput older).lookup comm.positiveId).bind Lineage.Label.request =
      some caller := by rw [hp]; rfl
  obtain ⟨firstLabel,⟨firstStep⟩⟩ := comm_local fc prod.1 posReq hn i j
  change (Lineage.history sourceInput (comm :: older)).lookup (comm.before.nextId + i.toNat) = _ at firstLabel
  rw [← prod.2.1] at firstLabel
  have middle := (FanChainTransfer.label_kept_many sourceInput (comm::older) between keptY).trans firstLabel
  obtain ⟨front,⟨secondStep⟩⟩ := spread_local fs birth obj middle s j
  have last := (FanChainTransfer.label_kept_many sourceInput _ later keptZ).trans front
  refine ⟨?_, ⟨_,_,atEnd ▸ last⟩⟩
  have start : read (key j older (commEvent comm i).input) = some (negative j) := by
    change ((Lineage.history sourceInput older).lookup comm.negativeId).bind _ = _
    rw [hn,originalShape]; cases j <;> rfl
  have routed := CopyChainTrace.comm_routed prod.1 i
  have route' := CopyChainTrace.spread_routed birth.1 birth.2.1 s
  have first := Links.fire Links.nil routed firstStep
  have firstOut : (commEvent comm i).output = y := by
    change (⟨_,_⟩ : Fan) = ⟨_,_⟩
    rw [prod.2.1]
    rfl
  have secondIn : (spreadEvent spread s).input = y := by cases s <;> rfl
  have secondOut : (spreadEvent spread s).output = z := by
    obtain ⟨_,_,hp,hn⟩ := RepeatedRecognition.atBirth_layout.mp birth
    cases s <;> simp [spreadEvent,FanChainTrace.Event.output,z,endpoint,hp,hn]
  -- Package the path with its laws while transporting the dependent cell index.
  let Valid (past : List Frame) (c : Fan) (events : List Event) (ops : List CopyOp) :=
    ∃ path : Path older past (commEvent comm i).input c events, Links read (key j) path ops
  let firstOp := CopyOp.asObject (caller.branch i)
  let secondOp := CopyOp.asUse (identityTarget s (callKey i).object)
  have a : Valid (comm::older) y [commEvent comm i] [firstOp] := firstOut ▸ ⟨_,first⟩
  obtain ⟨_,la⟩ := a
  have b : Valid (between ++ comm :: older) (spreadEvent spread s).input [commEvent comm i] [firstOp] :=
    secondIn ▸ ⟨_,la.waitMany between keptY (fun h => Socket.kept sourceInput (view j) _ h)⟩
  obtain ⟨_,lb⟩ := b
  have c : Valid (spread :: (between ++ comm :: older)) z [commEvent comm i,spreadEvent spread s]
      [firstOp,secondOp] := by
    rw [← secondOut]
    exact ⟨_,lb.fire route' secondStep⟩
  obtain ⟨_,lc⟩ := c
  have d : Valid r.past z [commEvent comm i,spreadEvent spread s] [firstOp,secondOp] := by
    rw [atEnd]
    exact ⟨_,lc.waitMany later keptZ (fun h => Socket.kept sourceInput (view j) _ h)⟩
  obtain ⟨path,links⟩ := d
  refine ⟨observed,_,path,links,start,?_⟩
  dsimp only [Slice.operations,observed,read,Socket.read,commArgument,spreadArgument]
  rw [hp,obj]
  rfl

private theorem read_at_front (tag : r.net.nodes.lookup (endpoint p n s) = some (FanChainTrace.fanTag s))
    (front : ∃ q m, (Lineage.history sourceInput r.past).lookup (endpoint p n s) =
      some (.front q (some (m,lamSide s)))) (j : Bool) :
    IdentityBindingRead.identityAt r (endpoint p n s) j = read (key j r.past ⟨endpoint p n s,s⟩) := by
  obtain ⟨q,m,h⟩ := front
  cases s <;> simp_all [endpoint,lamSide,FanChainTrace.fanTag,IdentityBindingRead.identityAt,Lineage.atPort,
    read,key,Socket.read,Socket.carrier,view,guard]

/-- The selected endpoint in *any* exposing prefix reads the mark found in
    the independently produced source contractum. Only the final conversion
    of a front to a local binder/body address is specific to the identity. -/
theorem source_mark (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (chain : CopyChain.Chain r p n i) (seen : RepeatedHistoryMeeting.Seen moves i part)
    (j : Bool) (s : Polarity)
    (tag : r.net.nodes.lookup (endpoint p n s) = some (FanChainTrace.fanTag s)) :
    IdentityBindingRead.identityAt r (endpoint p n s) j = RepeatedSource.markAt part
      (match s with | .pos => RepeatedLocalHistory.binder j | .neg => RepeatedLocalHistory.occurrence j) := by
  obtain ⟨⟨a,ops,_,links,start,record⟩,front⟩ := expose pre chain j s
  have last := links.end_read start
  rw [Option.some.inj (record.symm.trans (a.operations_eq s))] at last
  rw [read_at_front tag front j,last]
  obtain ⟨b,v,_⟩ := CopyChainSource.descendant_marks seen j
  cases s with
  | pos => rw [b]; rfl
  | neg => rw [v]; rfl

/-- Compare physically different allocations by the initial x occurrence
    and its two witnessed copy operations. The output marks are not inputs. -/
theorem aligned_marks (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pre' : Schedule.Steps (RefStep o') k' RepeatedTrace.initial r')
    (chain : CopyChain.Chain r p n i) (chain' : CopyChain.Chain r' p' n' i)
    (j : Bool) (s : Polarity)
    (tag : r.net.nodes.lookup (endpoint p n s) = some (FanChainTrace.fanTag s))
    (tag' : r'.net.nodes.lookup (endpoint p' n' s) = some (FanChainTrace.fanTag s)) :
    IdentityBindingRead.identityAt r (endpoint p n s) j =
      IdentityBindingRead.identityAt r' (endpoint p' n' s) j := by
  obtain ⟨⟨a,ops,_,left,start,record⟩,front⟩ := expose pre chain j s
  obtain ⟨⟨b,ops',_,right,start',record'⟩,front'⟩ := expose pre' chain' j s
  obtain rfl := Option.some.inj (record.symm.trans ((operations_agree a b s).trans record'))
  exact (read_at_front tag front j).trans
    ((left.aligned right start start').trans
      (read_at_front tag' front' j).symm)

open HistoryOracle.CopyChainWitness (terminal pos neg endpoint_reachable)

private theorem exposed_order (first i : Bool) :
    CopyChain.Chain (terminal first) (pos first i) (neg first i) i := by
  have both := HistoryOracle.CopyChainPending.chains_from_pending i
  cases first <;> cases i
  · exact both.1
  · exact both.2
  · exact both.2
  · exact both.1

/-- The disjoint firings from the common prefix yield two actual histories.
    Looking up their parents succeeds in both, with the same operations. -/
theorem swap_operations (i : Bool) :
    ∃ a : Slice (terminal false) (pos false i) (neg false i) i,
    ∃ b : Slice (terminal true) (pos true i) (neg true i) i,
    ∀ s, ∃ ops, a.operations s = some ops ∧ b.operations s = some ops := by
  obtain ⟨a⟩ := slice_of_chain (exposed_order false i)
  obtain ⟨b⟩ := slice_of_chain (exposed_order true i)
  exact ⟨a,b,fun s => ⟨_,a.operations_eq s,(operations_agree b a s).trans (a.operations_eq s)⟩⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem tags (first i : Bool) :
    (terminal first).net.nodes.lookup (pos first i) = some .dupPos ∧
    (terminal first).net.nodes.lookup (neg first i) = some .dupNeg := by
  cases first <;> cases i <;> decide +kernel

/-- Both orders are obtained from the pending, disjoint redexes at the same
    prefix. The four bindings are compared by interpreting the two composed
    marks inside the separately observed source contractions. -/
theorem swap_binding (seen : RepeatedHistoryMeeting.Seen moves i part)
    (seen' : RepeatedHistoryMeeting.Seen moves' i part') (j l : Bool) :
    RepeatedHistoryMeeting.probe part (terminal false) (pos false i) (neg false i) j l =
      RepeatedHistoryMeeting.probe part' (terminal true) (pos true i) (neg true i) j l := by
  have trace (first : Bool) :=
    HistoryOracle.replay_verified (endpoint_reachable first) (fun _ _ _ => false)
  have align := aligned_marks (trace false) (trace true) (exposed_order false i) (exposed_order true i)
  have left := tags false i
  have right := tags true i
  exact IdentityBindingRead.probe_eq_of_marks seen seen' left.1 left.2 right.1 right.2
    (align j .pos left.1 right.1) (align l .neg left.2 right.2)

theorem opposite_orders (i : Bool) :
    ∃ part part', RepeatedHistoryMeeting.Seen (CopyChainSource.movesInOrder false) i part ∧
      RepeatedHistoryMeeting.Seen (CopyChainSource.movesInOrder true) i part' ∧
      ∀ j l, RepeatedHistoryMeeting.probe part (terminal false) (pos false i) (neg false i) j l =
        RepeatedHistoryMeeting.probe part' (terminal true) (pos true i) (neg true i) j l := by
  obtain ⟨part,seen,_⟩ := CopyChainSource.opposite_orders false i
  obtain ⟨part',seen',_⟩ := CopyChainSource.opposite_orders true i
  exact ⟨part,part',seen,seen',swap_binding seen seen'⟩

end S8S10.PortOrigin.RepeatedFanChain
