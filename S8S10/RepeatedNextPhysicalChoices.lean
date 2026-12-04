import S8S10.GeneralIdentityBindings
import S8S10.FrontCopyRepeatedSchedules
import S8S10.RepeatedNextPhysicalInterval

namespace S8S10.PortOrigin.RepeatedNextPhysicalChoices

open SecondMeetingBinding (Site)
open FrontCopyMachine (machine)
open FirstCommSeed (raw state)
open GroupedRequestMachine (Node init)
open GroupedReferenceProjection (charge)

def script : List (Nat × Nat) :=
  RepeatedTrace.canonicalMoves.map (fun m => (m.i,m.j)) ++ [(28,15)]

abbrev input := init RepeatedTrace.placement RepeatedSource.source

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The nine steps are checked on the real FrontCopy rule at the indicated
    principals. The returned charges include the COMM in the ninth frame. -/
theorem nine_steps :
    FrontCopyMachine.replay input script = some ((state false).past.reverse.map charge,raw false) ∧
      ((state false).past.reverse.map charge).length = 9 ∧
      (((state false).past.head?).bind fun f => f.action.pairing) = some false := by
  decide +kernel

/-- Identify the two new positive outputs by their production slots and
    the source operand selected by the opposing negative fan. At the outer
    identity both ends are instead outputs of the same lambda copy. -/
def Origin (s : Site) : Prop := match s with
  | .grid use =>
    (SocketCausality.atNode (state false) (s.pos false) .dupPos).bind RepeatedNewbornPin.outputUse = some use ∧
    FrozenFanContact.locate (state false) (s.pos false) (s.neg false) = some (RepeatedNewbornObservation.sourceSite use)
  | .outerIdentity =>
    ∃ d obj req, GeneralIdentityBindings.locate (state false) (s.pos false) (s.neg false) = some d ∧
      SocketCausality.atNode (state false) (s.pos false) .dupPos = some (DynamicBinderAncestry.lamOut 2 obj req) ∧
      SocketCausality.atNode (state false) (s.neg false) .dupNeg = some (DynamicBinderAncestry.lamOut 3 obj req)

theorem origin (s : Site) : Origin s := by
  cases s with
  | grid use => cases use <;> unfold Origin <;> decide +kernel
  | outerIdentity =>
    have found : (GeneralIdentityBindings.locate (state false) (Site.outerIdentity.pos false)
      (Site.outerIdentity.neg false)).isSome = true := by decide +kernel
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨_,obj,req,p,n,_⟩ := GeneralIdentityBindings.locate_iff.mp hd
    exact ⟨d,obj,req,hd,p,n⟩

def ann : Charge := ⟨some (actionOf .dupPos .dupNeg true),0⟩

/-- Each choice is evaluated independently on the same concrete post-COMM
    allocation. This also constructs a quotient-level tenth firing. -/
theorem immediate (s : Site) : ∃ z : Net Node,
    FrontCopyMachine.fireAt (raw false) (s.pos false) (s.neg false) = some (ann,z) ∧
    Fire machine (graphOf (raw false)) ann (graphOf z) ∧ Origin s := by
  have paid : (FrontCopyMachine.fireAt (raw false) (s.pos false) (s.neg false)).map Prod.fst = some ann := by
    cases s with
    | grid b => cases b <;> decide +kernel
    | outerIdentity => decide +kernel
  obtain ⟨⟨c,z⟩,hit,eq⟩ := Option.map_eq_some_iff.mp paid
  cases eq
  exact ⟨z,hit,FrontCopyMachine.fireAt_sound hit,origin s⟩

theorem ten_steps (s : Site) : ∃ z, Schedule.Trace (Fire machine)
    ((state false).past.reverse.map charge ++ [ann]) (graphOf input) (graphOf z) ∧ Origin s := by
  obtain ⟨z,_,fire,key⟩ := immediate s
  exact ⟨z,(FrontCopyMachine.replay_trace nine_steps.1).1.append (.cons fire .nil),key⟩


/-- The branch alternatives refer to distinct concrete pairs. The order
    here is function use, argument use, and the outer identity. -/
theorem coordinates : ([.grid false,.grid true,.outerIdentity] : List Site).map
    (fun s => (s.pos false,s.neg false)) = [(40,37),(41,36),(32,33)] := rfl

theorem distinct : Function.Injective (fun s : Site => (s.pos false,s.neg false)) := by
  intro x y
  cases x with
  | grid a => cases a <;> cases y with
    | grid b => cases b <;> decide
    | outerIdentity => decide
  | outerIdentity => cases y with
    | grid b => cases b <;> decide
    | outerIdentity => decide

/-- The three tenth firings have identical charge logs. The log identifies
    the time of the encounter; its producing sockets identify its origin. -/
theorem first_and_next (s : Site) : ∃ z a b, let cs := (state false).past.reverse.map charge ++ [ann]
    Schedule.Trace (Fire machine) cs (graphOf input) (graphOf z) ∧ Origin s ∧
    RepeatedNextPhysicalInterval.locate cs = some (a,b) ∧ a.before.length = 8 ∧
    b.before = [] ∧ b.after_ = [] := by
  obtain ⟨z,path,where_⟩ := ten_steps s
  let cs := (state false).past.reverse.map charge ++ [ann]
  have indices : ((RepeatedNextPhysicalInterval.locate cs).map fun (a,b) =>
    (a.before.length,b.before.length,b.after_.length)) = some (8,0,0) := by decide +kernel
  cases eq : RepeatedNextPhysicalInterval.locate cs with
  | none => simp [eq] at indices
  | some k =>
    obtain ⟨a,b⟩ := k
    simp [eq] at indices
    exact ⟨z,a,b,path,where_,eq,indices⟩

end S8S10.PortOrigin.RepeatedNextPhysicalChoices
