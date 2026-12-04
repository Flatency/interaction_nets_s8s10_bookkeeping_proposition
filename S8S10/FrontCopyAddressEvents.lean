import S8S10.FrontCopySilentPrefix

namespace S8S10.PortOrigin.FrontCopyAddressEvents

open Source (Addr)
open GroupedRequestMachine (Record Node)
open ProducerEventDiamond (Edge Event Formed)
open FrontCopyMachine (machine)
open FrontCopyAddressMap (node patch)
open FrontCopyAddressReplay (image contract_image)
open FrontCopySilentPrefix (Silent fanEvent)
open Schedule (Trace)

abbrev PhysicalEvent := Event Record Empty
private abbrev sig := cellSignature Record Empty

/-- Only source addresses in the two actual input labels are renamed. -/
def rename (f : Addr → Addr) (e : PhysicalEvent) : PhysicalEvent :=
  ⟨node f e.pos,node f e.neg,e.charge⟩

theorem rename_injective (inj : Function.Injective f) : Function.Injective (rename f) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
  have sameA := FrontCopyAddressMap.node_inj inj (congrArg Event.pos eq)
  have sameB := FrontCopyAddressMap.node_inj inj (congrArg Event.neg eq)
  have sameC : c = z := congrArg Event.charge eq
  cases sameA; cases sameB; cases sameC; rfl

theorem forward_step (inj : Function.Injective f) (edge : Edge machine s e t) :
    Edge machine (image f s) (rename f e) (image f t) := by
  cases edge with
  | @fire g i j a b k active fired =>
    have sel := (FrontCopyAddressMap.rule inj a b).trans (congrArg (Option.map (patch f)) fired)
    have result := Edge.fire (B := machine) (FrontCopyAddressReplay.forward_active f active) sel
    change Edge _ _ _ (graphOf ((contract sig g i j a b k.rhs).mapLabels (node f)))
    rw [contract_image]
    simpa only [rename,patch,noManagers] using result

/-- Lift a particular decorated event to the mapped representative before
    recovering the two source labels from its resident nodes. -/
theorem reflect_step (inj : Function.Injective f) (wf : g.WellFormed sig bd)
    (edge : Edge machine (image f (graphOf g)) e target) :
    ∃ d u, Edge machine (graphOf g) d (graphOf u) ∧ rename f d = e ∧
      image f (graphOf u) = target ∧ u.WellFormed sig bd := by
  obtain ⟨x,y,c⟩ := e
  obtain ⟨i,j,k,active,fire,hc,endEq⟩ :=
    ProducerEventDiamond.lift (FrontCopyAddressReplay.declared f (.of_wellFormed wf)) edge
  obtain ⟨a,b,rfl,rfl,old⟩ := FrontCopyAddressReplay.reflect_active f active
  obtain ⟨rhs,hit,rfl⟩ := Option.map_eq_some_iff.mp ((FrontCopyAddressMap.rule inj a b).symm.trans fire)
  exact ⟨_,_,Edge.fire old hit,by simp_all only [rename,patch,noManagers],
    (congrArg graphOf (contract_image ..)).trans endEq,contract_wellFormed wf old (machine.typed _ _ _ hit)⟩

theorem forward (inj : Function.Injective f) (tr : Trace (Edge machine) es s t) :
    Trace (Edge machine) (es.map (rename f)) (image f s) (image f t) := by
  induction tr with
  | nil => exact .nil
  | cons head _ ih => exact .cons (forward_step inj head) ih

theorem reflect (inj : Function.Injective f) (wf : g.WellFormed sig bd)
    (tr : Trace (Edge machine) events (image f (graphOf g)) target) :
    ∃ es u, Trace (Edge machine) es (graphOf g) (graphOf u) ∧
      es.map (rename f) = events ∧ image f (graphOf u) = target ∧ u.WellFormed sig bd := by
  induction events generalizing g with
  | nil => cases tr; exact ⟨[],g,.nil,rfl,rfl,wf⟩
  | cons e es ih =>
    cases tr with
    | cons head tail =>
      obtain ⟨d,v,step,rfl,rep,formed⟩ := reflect_step inj wf head
      obtain ⟨ds,u,run,rfl,last,finalWF⟩ := ih formed (rep.symm ▸ tail)
      exact ⟨d :: ds,u,.cons step run,rfl,last,finalWF⟩

theorem trace_iff (inj : Function.Injective f) (wf : g.WellFormed sig bd) :
    Trace (Edge machine) (es.map (rename f)) (image f (graphOf g)) (image f h) ↔
    Trace (Edge machine) es (graphOf g) h := by
  constructor
  · intro tr
    obtain ⟨ds,u,run,same,last,_⟩ := reflect inj wf tr
    cases FrontCopyAddressReplay.image_injective inj last
    cases (List.map_inj_right (f := rename f) (fun _ _ eq => rename_injective inj eq)).mp same
    exact run
  · exact forward inj

theorem fan_word (f : Addr → Addr) (es : List PhysicalEvent) :
    (es.map (rename f)).filterMap fanEvent = (es.filterMap fanEvent).map (rename f) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases eq : FrontCopySilentPrefix.fan e.charge <;>
      simp [fanEvent,rename,eq,ih] at *

/-- Given any competing schedule with both parent records retained, align
    the silent wrapper and recover an operand trajectory with exactly those
    fan events in the same order, after address renaming. -/
theorem align (formed : Formed boundary s) (wf : g.WellFormed sig bd) (inj : Function.Injective f)
    (first : Trace (Fire machine) charges s (image f (graphOf g))) (off : Silent charges)
    (other : Trace (Edge machine) events s y) :
    ∃ pre es delay u, Trace (Edge machine) pre s (image f (graphOf g)) ∧ pre.map Event.charge = charges ∧
      Trace (Edge machine) es (graphOf g) u ∧ Trace (Edge machine) delay y (image f u) ∧
      (pre ++ es.map (rename f)).Perm (events ++ delay) ∧ (es.map (rename f)).Sublist events ∧ delay.Sublist pre ∧
      (es.filterMap fanEvent).map (rename f) = events.filterMap fanEvent := by
  obtain ⟨pre,path,rfl⟩ := FrontCopySilentPrefix.detail first
  obtain ⟨z,rest,delay,left,right,perm,short,kept,ordered⟩ :=
    FrontCopySilentPrefix.align_events formed path off other
  obtain ⟨es,u,run,rfl,rfl,_⟩ := reflect inj wf left
  exact ⟨pre,es,delay,graphOf u,path,rfl,run,right,perm,short,kept,(fan_word f es).symm.trans ordered⟩

end S8S10.PortOrigin.FrontCopyAddressEvents
