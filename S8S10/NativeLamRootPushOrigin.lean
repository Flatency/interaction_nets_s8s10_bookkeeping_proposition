import S8S10.NativeLamRootSupply
import S8S10.NativeLamSurvivingPush

/-! Recover a real earlier negative-fan branch from the head available to
an observer descended from an empty input. The post-push balance and exact
physical branch are conclusions, not supplied restoration assumptions. -/
namespace S8S10.PortOrigin.NativeLamRootPushOrigin

open NativeLamFanEvents (Event eventAt slotEvent)
open NativeLamFanWord (run Balanced)
open NativeLamFanTrace (Events)
open NativeRelationalRead (Point reposition under)

variable [DecidableEq K]

/-- A push event is exactly inspection of the matching physical negative
auxiliary slot. Equal retained keys alone do not select a branch bit. -/
theorem push_geometry {key : Nat → Tag → K}
    (event : eventAt g key q e = .push bit) :
    ∃ front, Readback.mate g e = some (.port front (bit.toNat+1)) ∧
      Readback.label g front = some .dupNeg ∧ key front .dupNeg = q := by
  unfold eventAt at event
  cases mate : Readback.mate g e with
  | none => simp only [mate] at event; cases event
  | some endpoint =>
    cases endpoint with
    | pin n => simp only [mate] at event; cases event
    | port front slot =>
      simp only [mate] at event
      cases label : Readback.label g front with
      | none => simp only [label] at event; cases event
      | some tag =>
        simp only [label] at event
        by_cases same : key front tag = q
        · rw [if_pos same] at event
          cases tag <;> rcases slot with _ | _ | _ | slot <;>
            simp only [slotEvent] at event <;> try cases event
          all_goals exact ⟨front,rfl,label,same⟩
        · rw [if_neg same] at event
          cases event

/-- Cut an actual event path at a specified event-word boundary. Lexical
owners compose in reverse traversal order, as in the existing Trace API. -/
theorem split {key : Nat → Tag → K}
    (path : Events g key q p owners word z) (cut : word = before ++ after) :
    ∃ middle leftOwners rightOwners,
      owners = rightOwners ++ leftOwners ∧
      Events g key q p leftOwners before middle ∧
      Events g key q middle rightOwners after z := by
  induction path generalizing before after with
  | refl =>
    have both := List.append_eq_nil_iff.mp cut.symm
    rcases both with ⟨rfl,rfl⟩
    exact ⟨_,[],[],rfl,.refl,.refl⟩
  | follow move path ih =>
    cases before with
    | nil =>
      simp only [List.nil_append] at cut
      subst after
      exact ⟨_,[],_,(List.append_nil _).symm,.refl,Events.follow move path⟩
    | cons event rest =>
      have eq := List.cons.inj cut
      obtain ⟨middle,left,right,owners,first,last⟩ := ih eq.2
      exact ⟨middle,left,right,owners,eq.1 ▸ Events.follow move first,last⟩
  | lam move path ih =>
    cases before with
    | nil =>
      simp only [List.nil_append] at cut
      subst after
      exact ⟨_,[],_,(List.append_nil _).symm,.refl,Events.lam move path⟩
    | cons event rest =>
      have eq := List.cons.inj cut
      obtain ⟨middle,left,right,owners,first,last⟩ := ih eq.2
      refine ⟨middle,left ++ [_],right,?_,eq.1 ▸ Events.lam move first,last⟩
      simp only [owners,List.append_assoc]
  | app_fn move path ih =>
    cases before with
    | nil =>
      simp only [List.nil_append] at cut
      subst after
      exact ⟨_,[],_,(List.append_nil _).symm,.refl,Events.app_fn move path⟩
    | cons event rest =>
      have eq := List.cons.inj cut
      obtain ⟨middle,left,right,owners,first,last⟩ := ih eq.2
      exact ⟨middle,left,right,owners,eq.1 ▸ Events.app_fn move first,last⟩
  | app_arg move path ih =>
    cases before with
    | nil =>
      simp only [List.nil_append] at cut
      subst after
      exact ⟨_,[],_,(List.append_nil _).symm,.refl,Events.app_arg move path⟩
    | cons event rest =>
      have eq := List.cons.inj cut
      obtain ⟨middle,left,right,owners,first,last⟩ := ih eq.2
      exact ⟨middle,left,right,owners,eq.1 ▸ Events.app_arg move first,last⟩

/-- Nonempty word head identifies the physical event at the current point. -/
theorem first_event {key : Nat → Tag → K}
    (path : Events g key q p owners (event::rest) z) :
    eventAt g key q p.cursor.1 = event := by
  cases path <;> rfl

/-- From empty input, the exposed head comes from an actual earlier negative
auxiliary. The following word is balanced and cannot consume that head.
The supplying front ID and selected physical bit are recovered from the path;
no relation to a copied lexical frame is asserted. -/
theorem head_origin {key : Nat → Tag → K}
    (path : Events g key q p owners word z) (empty : p.cursor.2 q = [])
    (head : z.cursor.2 q = bit::tail) :
    ∃ before after atPush leftOwners rightOwners front,
      word = before ++ (.push bit :: after) ∧
      owners = rightOwners ++ leftOwners ∧
      Events g key q p leftOwners before atPush ∧
      Events g key q atPush rightOwners (.push bit :: after) z ∧
      Readback.mate g atPush.cursor.1 = some (.port front (bit.toNat+1)) ∧
      Readback.label g front = some .dupNeg ∧ key front .dupNeg = q ∧
      atPush.cursor.2 q = tail ∧ Balanced after := by
  have execution : run word [] = some (bit::tail) := by
    simpa only [empty,head] using path.effect
  obtain ⟨before,after,cut,oldTail,balanced⟩ := NativeLamSurvivingPush.of_empty execution
  obtain ⟨atPush,left,right,owners,first,last⟩ := split path cut
  obtain ⟨front,mate,label,key⟩ := push_geometry (first_event last)
  have atTail : atPush.cursor.2 q = tail := by
    have actual := first.effect
    rw [empty,oldTail] at actual
    exact (Option.some.inj actual).symm
  exact ⟨before,after,atPush,left,right,front,cut,owners,first,last,mate,label,key,atTail,balanced⟩

/-- A genuinely nonstuck pop supplies its own head witness. From an empty
observer input we then recover the earlier physical push, without assuming
its bit, the final stack, a complete successful read, or a target read. -/
theorem pop_has_origin {key : Nat → Tag → K}
    (path : Events g key q p owners word z) (empty : p.cursor.2 q = [])
    (mate : Readback.mate g z.cursor.1 = some (.port positive 0))
    (label : Readback.label g positive = some .dupPos)
    (sameKey : key positive .dupPos = q)
    (available : (NativeBalancedFanRead.rawMove g key z.cursor.1 z.cursor.2).1 ≠ .stuck) :
    ∃ bit tail before after atPush leftOwners rightOwners front,
      z.cursor.2 q = bit::tail ∧
      word = before ++ (.push bit :: after) ∧
      owners = rightOwners ++ leftOwners ∧
      Events g key q p leftOwners before atPush ∧
      Events g key q atPush rightOwners (.push bit :: after) z ∧
      Readback.mate g atPush.cursor.1 = some (.port front (bit.toNat+1)) ∧
      Readback.label g front = some .dupNeg ∧ key front .dupNeg = q ∧
      atPush.cursor.2 q = tail ∧ Balanced after := by
  cases head : z.cursor.2 q with
  | nil =>
    have layer : (NativeBalancedFanRead.rawMove g key z.cursor.1 z.cursor.2).1 = .stuck := by
      simp only [NativeBalancedFanRead.rawMove,mate,label,Option.map_some,sameKey,
        NativeBalancedFanRead.action,head]
    exact False.elim (available layer)
  | cons bit tail =>
    obtain ⟨before,after,atPush,left,right,front,rest⟩ := head_origin path empty head
    exact ⟨bit,tail,before,after,atPush,left,right,front,rfl,rest⟩

end S8S10.PortOrigin.NativeLamRootPushOrigin
