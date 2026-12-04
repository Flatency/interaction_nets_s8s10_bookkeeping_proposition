import S8S10.TotalProducerPolicy
import S8S10.CompiledSiteNames
import S8S10.FrozenHeadBeta

namespace S8S10.PortOrigin.ConservativeProducerRoot

open CompiledSiteNames (Name seed)
open TotalProducerHistory (Tree extract)
open FrozenHeadBeta (source initial base rotationEvent rotated betaEvent afterBeta)

/-- The demand copied by the rotation is its second output. Both parents
    are recorded, in positive/negative order. -/
def demand : Tree Name :=
  .output (actionOf .lapp .nfrcNeg false) 1 (.input (.site [] .syntax)) (.input .root)

/-- Relocate an operand producer under a frozen identity application.
    The demand has an actual producer, while a syntax or binder site gains
    one argument component in its source address. -/
def graft : Tree Name → Tree Name
  | .input .root => demand
  | .input (.site p k) => .input (.site (.arg :: p) k)
  | .output a i p n => .output a i (graft p) (graft n)

def unroll : Tree Name → Option (Tree Name)
  | .input (.site (.arg :: p) k) => some (.input (.site p k))
  | .output a i p n =>
    if Tree.output a i p n = demand then some (.input .root)
    else do return .output a i (← unroll p) (← unroll n)
  | _ => none

private theorem not_application (t : Tree Name) : graft t ≠ .input (.site [] .syntax) := by
  cases t with
  | input x => cases x <;> simp [graft,demand]
  | output => simp [graft]

theorem unroll_graft (t : Tree Name) : unroll (graft t) = some t := by
  induction t with
  | input x => cases x <;> simp [graft,unroll,demand]
  | output a i p n hp hn =>
    have ne : Tree.output a i (graft p) (graft n) ≠ demand := fun eq =>
      not_application p (Tree.output.inj eq).2.2.1
    simp [graft,unroll,ne,hp,hn]

theorem graft_injective : Function.Injective graft := fun _ _ eq =>
  Option.some.inj ((unroll_graft _).symm.trans ((congrArg unroll eq).trans (unroll_graft _)))

/-- Any choice on ordered operand producers has a choice on wrapped
    producers agreeing on the entire image of this substitution. -/
def lifted (pick : TotalProducerPolicy.Policy Name) : TotalProducerPolicy.Policy Name :=
  fun p n => pick (p.bind unroll) (n.bind unroll)

theorem lifted_graft (pick : TotalProducerPolicy.Policy Name) (p n : Tree Name) :
    lifted pick (some (graft p)) (some (graft n)) = pick (some p) (some n) := by
  simp [lifted,unroll_graft]

private theorem root_seed (b x : Term) :
    seed allLAPP (source b x) 0 .nfrcNeg = some .root := by
  have live : (0,.nfrcNeg) ∈ (compileRoot allLAPP (source b x)).nodes := (FrozenHeadBeta.rotation_active b x).2.2.1
  rw [seed,if_pos live]
  rfl

private theorem app_seed (b x : Term) :
    seed allLAPP (source b x) 1 .lapp = some (.site [] .syntax) := by
  have live : (1,.lapp) ∈ (compileRoot allLAPP (source b x)).nodes := (FrozenHeadBeta.rotation_active b x).2.1
  rw [seed,if_pos live]
  rfl

/-- For every closed head redex, the demand present after the two actual
    native firings has this tree. Treating it as a renamed input leaf loses
    the rotation even though its native tag remains NFRC−. -/
theorem after_beta_demand {b x : Term} (closed : (source b x).Closed) :
    extract (seed allLAPP (source b x)) (initial b x).net (afterBeta b x).past (base b x+1) .nfrcNeg =
      some demand := by
  let g := (initial b x).net
  let n := base b x
  have atRoot := FrozenHeadBeta.rotation_active b x
  have hn : 2 < n := g.lt_nextId_of_mem (show (2,.lam) ∈ g.nodes from by
    have present := (FrozenHeadBeta.beta_active closed).2.1
    rcases FanExchangeGraph.contract_member.mp present with ⟨orig,_,_⟩ | ⟨k,born,eq⟩
    · exact orig
    · change (k,Tag.lam) ∈ [(0,.app),(1,.nfrcNeg)] at born
      simp at born)
  have inside : (n+1,.nfrcNeg) ∈ (rotated b x).net.nodes :=
    FanExchangeGraph.contract_member.mpr (.inr ⟨1,by decide,rfl⟩)
  have earlier := (rotated b x).net.lt_nextId_of_mem inside
  have key0 := root_seed b x
  have key1 := app_seed b x
  have pos : (1,Tag.lapp) ∈ g.nodes := atRoot.2.1
  have neg : (0,Tag.nfrcNeg) ∈ g.nodes := atRoot.2.2.1
  change extract _ g [betaEvent b x,rotationEvent b x] (n+1) .nfrcNeg = some demand
  simp only [extract,betaEvent,if_pos earlier]
  have away : n+1 ≠ 2 := by omega
  simp only [show (n+1 != 2) = true from bne_iff_ne.mpr away,
    show (n+1 != base b x) = true from bne_iff_ne.mpr (Nat.succ_ne_self _),Bool.and_self,guard,if_true,
    pure,Pure.pure,bind,Option.bind]
  change (if n+1 < n then _ else _) = some demand
  have slot : n+1 - (initial b x).net.nextId = 1 := by change n+1-n = 1; omega
  simp only [if_neg (show ¬ n+1 < n by omega),rotationEvent,slot,actionOf,
    if_pos pos,if_pos neg,key0,key1]
  rfl

end S8S10.PortOrigin.ConservativeProducerRoot
