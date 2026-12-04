import S8S10.LineageRootObservation
import S8S10.GroupedKeyedObservation

namespace S8S10.PortOrigin.RootRequestAgreement

open GroupedRequestMachine (Node erase)
open GroupedStackOrder (Key keyedRead)
open Readback (view mate label)
open LineageRootObservation (Cursor Visit visit read)

/-- These are precisely the two sites in the decoder where a fan may be queried. -/
def Queried (g : Net Tag) (n : Nat) : Prop :=
  (∃ e, view g e = .follow (.port n 0)) ∨ label g n = some .dupPos

private theorem branch_of_mate (w : mate g e = some (.port n slot)) :
    GroupedStackOrder.branch g e = (slot == 2) := by
  cases slot with
  | zero => simp [GroupedStackOrder.branch,w]
  | succ slot => cases slot with
    | zero => simp [GroupedStackOrder.branch,w]
    | succ slot => cases slot <;> simp [GroupedStackOrder.branch,w]

/-- A renaming of request keys preserving the stacks explains equality of the
    entire finite computation, including failed reads. Nonfan keys are immaterial. -/
theorem read_eq {K : Type} [DecidableEq K] (raw : Net Node) (keys : Nat → Option K)
    (encode : K → Key) (inj : Function.Injective encode)
    (agree : ∀ n, Queried (erase raw) n → GroupedStackOrder.keyAt raw n = (keys n).map encode)
    (k : Nat) (env : List Nat) (src : FanContext.Context K) (phys : FanContext.Context Key)
    (sink : Endpoint) (stacks : ∀ q, phys (encode q) = src q) :
    read (erase raw) keys k ⟨env,src,sink⟩ = keyedRead raw k env phys sink := by
  induction k generalizing env src phys sink with
  | zero => rfl
  | succ k ih =>
    cases v : view (erase raw) sink <;> simp only [LineageRootObservation.read,visit,keyedRead,v]
    case binder n => cases env.finIdxOf? n <;> rfl
    case abstraction n => exact congrArg (Option.map Term.lam) (ih _ _ _ _ stacks)
    case application f x =>
      rw [ih env src phys f stacks,ih env src phys x stacks]
      cases keyedRead raw k env phys f <;> cases keyedRead raw k env phys x <;> rfl
    case follow out =>
      cases out with
      | pin => rfl
      | port n slot =>
        cases slot with
        | succ => rfl
        | zero =>
          simp only
          rw [agree n (.inl ⟨sink,v⟩)]
          cases found : keys n with
          | none => rfl
          | some q =>
            cases w : mate (erase raw) sink with
            | none => simp [view,w] at v
            | some p => cases p with
              | pin => simp [view,w] at v
              | port i slot =>
                simp [branch_of_mate w]
                apply ih
                intro name
                by_cases h : name = q <;> simp [FanContext.push,inj.eq_iff,h,stacks]
    case stuck =>
      cases w : mate (erase raw) sink with
      | none => rfl
      | some p => cases p with
        | pin => rfl
        | port n slot =>
          cases slot with
          | succ => rfl
          | zero =>
            simp only
            by_cases tag : label (erase raw) n = some .dupPos
            · rw [agree n (.inr tag)]
              cases keys n with
              | none => simp [tag,guard]
              | some q =>
                simp [tag,guard,stacks]
                cases b : src q with
                | nil => rfl
                | cons bit tail =>
                  apply ih
                  intro name
                  by_cases h : name = q <;> simp [inj.eq_iff,h,stacks]
            · have neg := beq_eq_false_iff_ne.mpr tag
              simp [neg,guard]
              rfl

theorem root_atFuel {r : RefState} {raw : Net Node}
    (ids : (raw.nodes.map Prod.fst).Nodup) (bare : r.net = erase raw)
    (parsed : LineageRootObservation.requests? r = some book)
    (encode : Lineage.Request → Key) (inj : Function.Injective encode)
    (agree : ∀ n, Queried (erase raw) n →
      GroupedStackOrder.keyAt raw n = (LineageRootObservation.keyAt book n).map encode) (k : Nat) :
    LineageRootObservation.atFuel r k = GroupedKeyedObservation.atFuel (graphOf raw) k := by
  rw [GroupedKeyedObservation.representative raw ids]
  simp only [LineageRootObservation.atFuel,parsed,bare]
  exact read_eq raw _ encode inj agree k [] _ _ (.pin 0) (fun _ => rfl)

theorem root_denotes {r : RefState} {raw : Net Node}
    (ids : (raw.nodes.map Prod.fst).Nodup) (bare : r.net = erase raw)
    (parsed : LineageRootObservation.requests? r = some book)
    (encode : Lineage.Request → Key) (inj : Function.Injective encode)
    (agree : ∀ n, Queried (erase raw) n →
      GroupedStackOrder.keyAt raw n = (LineageRootObservation.keyAt book n).map encode) (t : Term) :
    LineageRootObservation.observation.denotes r t ↔ GroupedKeyedObservation.Reads (graphOf raw) t := by
  change (∃ k, LineageRootObservation.atFuel r k = some t) ↔ ∃ k, GroupedKeyedObservation.atFuel (graphOf raw) k = some t
  simp only [root_atFuel ids bare parsed encode inj agree]

end S8S10.PortOrigin.RootRequestAgreement
