import S8S10.IdentityOperandDecorated
import S8S10.IdentityOperandSyntaxSeed
import S8S10.IdentityOperandLabelSeed
import S8S10.IdentitySpineComposition

namespace S8S10.PortOrigin.IdentityPhysicalSpine

open Schedule (Trace Terminal)
open GroupedRequestMachine (init Node)
open FrontCopyMachine (machine)
open FrontCopyAddressMap (history request label record node)
open FrontCopyAddressReplay (image)
open IdentityOperandDecorated (SeedRelation up)
open IdentityOperandReduction (program)
open IdentitySpineComposition (operandPlacement inner actions rotations)
open IdentitySpineDriver (spine)

theorem seed (A : Placement) (ct : t.Closed) : SeedRelation A t := by
  constructor
  · have outer := (IdentityOperandReduction.compiled_head A t).demand
    have cw : (program t).Closed := ⟨Nat.zero_lt_succ _,ct⟩
    rw [IdentitySyntaxLocations.seed_nonfork cw outer (by decide),
      IdentitySyntaxLocations.seed_nonfork ct (IdentityOperandSyntaxSeed.root A t) (by decide)]
    rfl
  · intro n a positive mem
    by_cases fork : a = .dupNeg
    · subst a
      simp only [GroupedRequestMachine.seed,if_true]
      have rel : GroupedRequestMachine.rootRequest A (program t) (n+2) =
          (GroupedRequestMachine.rootRequest (IdentityOperandReduction.operandPlacement A) t n).map
            (request up) := IdentityOperandLabelSeed.root_request ..
      rw [rel]
      cases GroupedRequestMachine.rootRequest (IdentityOperandReduction.operandPlacement A) t n <;> rfl
    · exact IdentityOperandSyntaxSeed.nonfork ct A positive mem fork

/-- Relative addresses at the bottom of the chain have one argument
    component per wrapper. This map is injective even for an empty chain. -/
def address : Nat → Source.Addr → Source.Addr
  | 0, p => p
  | k+1, p => up (address k p)

theorem address_inj (k : Nat) : Function.Injective (address k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact fun _ _ h => ih (List.cons.inj h).2

private theorem history_zero (h : GroupedRequestOrigins.History) : history (address 0) h = h := by
  induction h with
  | source => rfl
  | copy owner sites obj l r => simp only [history,l,r]; simp [address]

private theorem history_succ (k : Nat) (h : GroupedRequestOrigins.History) :
    history (address (k+1)) h = history up (history (address k) h) := by
  induction h with
  | source => rfl
  | copy owner sites obj l r => simp only [history,l,r,List.map_map]; rfl

private theorem request_zero (q : GroupedRequestOrigins.Request) : request (address 0) q = q := by
  cases q with
  | mk owner cut uses => cases uses; simp only [request,history_zero]; simp [address]

private theorem request_succ (k : Nat) (q : GroupedRequestOrigins.Request) :
    request (address (k+1)) q = request up (request (address k) q) := by
  cases q with
  | mk owner cut uses => cases uses; simp only [request,history_succ,List.map_map]; rfl

private theorem node_zero (v : Node) : node (address 0) v = v := by
  cases v with
  | manager _ m => exact nomatch m
  | core a rec =>
    cases rec with
    | none => rfl
    | some l =>
      cases l with
      | «syntax» h => simp [node,record,label,history_zero]
      | fork q => simp [node,record,label,request_zero]
      | front q anchor => cases anchor <;> simp [node,record,label,request_zero,history_zero]

private theorem node_succ (k : Nat) (v : Node) :
    node (address (k+1)) v = node up (node (address k) v) := by
  cases v with
  | manager _ m => exact nomatch m
  | core a rec =>
    cases rec with
    | none => rfl
    | some l =>
      cases l with
      | «syntax» h => simp [node,record,label,history_succ]
      | fork q => simp [node,record,label,request_succ]
      | front q anchor => cases anchor <;> simp [node,record,label,request_succ,history_succ]

theorem image_zero (g : Graph Node) : image (address 0) g = g := by
  induction g using Quot.inductionOn with
  | _ n =>
    apply congrArg graphOf
    cases n
    simp [Net.mapLabels,node_zero]

theorem image_succ (k : Nat) (g : Graph Node) :
    image (address (k+1)) g = image up (image (address k) g) := by
  induction g using Quot.inductionOn with
  | _ n =>
    apply congrArg graphOf
    cases n
    simp [Net.mapLabels,List.map_map,Function.comp_def,node_succ]

abbrev compiled (A : Placement) (t : Term) := graphOf (init A t)

def fees (k : Nat) (A : Placement) : List Charge := (actions k A).map fun a => ⟨some a,0⟩

theorem length (k : Nat) (A : Placement) : (fees k A).length = k + rotations k A := by
  simp [fees,IdentitySpineComposition.length]

theorem silent (mem : c ∈ fees k A) : c.commit.bind Action.pairing = none := by
  change c ∈ (actions k A).map (fun a => (⟨some a,0⟩ : Charge)) at mem
  obtain ⟨a,inActions,rfl⟩ := List.mem_map.mp mem
  exact IdentitySpineComposition.ordinary k A a inActions

/-- Strip the actual compiled wrappers, with every charge and every
    remaining fan record. The schedules of the operand may have meetings. -/
theorem expose (k : Nat) (A : Placement) (ct : t.Closed) :
    Trace (Fire machine) (fees k A) (compiled A (spine k t))
      (image (address k) (compiled (operandPlacement k A) t)) := by
  induction k generalizing A with
  | zero => rw [image_zero]; exact .nil
  | succ k ih =>
    have head := IdentityOperandDecorated.expose A (IdentitySpineDriver.closed ct k)
      (seed A (IdentitySpineDriver.closed ct k))
    have tail := FrontCopyAddressReplay.forward (f := up) (fun _ _ h => (List.cons.inj h).2) (ih (inner A))
    have joined := head.append tail
    rw [image_succ]
    have costs : fees (k+1) A = IdentityOperandDecorated.fees A ++ fees k (inner A) := by
      cases mode : A [] <;> simp [fees,actions,IdentitySpineComposition.headActions,IdentityOperandDecorated.fees,mode]
    rw [costs]
    exact joined

/-- Full reflection, so even an arbitrary decorated endpoint of a finite
    suffix must lie in the image of a real execution of the operand. -/
theorem suffix_iff (k : Nat) (A : Placement) (ct : t.Closed) :
    Trace (Fire machine) cs (image (address k) (compiled A t)) target ↔
      ∃ h, Trace (Fire machine) cs (compiled A t) h ∧ image (address k) h = target :=
  FrontCopyAddressReplay.reflect_iff (address_inj k) (GroupedRequestMachine.implementation.initialWF A t ct)

end S8S10.PortOrigin.IdentityPhysicalSpine
