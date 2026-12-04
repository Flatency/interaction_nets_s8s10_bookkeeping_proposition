import S8S10.GroupedThreeUseRuns
import S8S10.CommitCost

namespace S8S10.PortOrigin.FrontCopyMachine

open GroupedRequestOrigins (Label decision route)
open GroupedRequestMachine (Node Record decorate)

/-- A travelling negative front copied at COMM receives the same
    substitution decoration as a copied lexical fork. The branch is read
    from the RHS socket connected to the positive fan's auxiliary port. -/
def newborn (a b : Tag) (p n : Record) (rhs : Net Tag) (slot : Nat) : Record :=
  match a,b,n with
  | .dupPos,.dupNeg,some (.front inner anchor) =>
    match p.bind Label.request,route rhs true .dupNeg slot with
    | some q,some (.copy branch) => some (.front {inner with owner := q.through branch inner.owner} anchor)
    | _,_ => GroupedRequestOrigins.localNewborn a b p n rhs slot
  | _,_,_ => GroupedRequestOrigins.localNewborn a b p n rhs slot

def rule : Node → Node → Option (S8S10.Patch Record Empty)
  | .core a p,.core b n => do
    let d ← decision a b p n
    let rhs ← nativeRhs d a b
    return ⟨decorate rhs (fun slot _ => newborn a b p n rhs slot),some (actionOf a b d)⟩
  | .manager _ m,_ => nomatch m
  | _,.manager _ m => nomatch m

def machine : Machine Record Empty where
  rule := rule
  typed := by
    rintro (⟨a,p⟩ | ⟨_,m⟩) (⟨b,n⟩ | ⟨_,m⟩) patch selected <;> try exact nomatch m
    obtain ⟨bit,_,next⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨rhs,found,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    change (decorate rhs _).wellFormedB _ (rhsBoundary nativeSignature a b) = true
    rw [GroupedRequestMachine.decorate_wellFormed]
    exact nativeRhs_valid a b bit rhs found

def implementation : Implementation Record Empty :=
  {GroupedRequestMachine.implementation with toMachine := machine}

theorem no_managers : NoExtraManagers implementation := emptyManager_class implementation

theorem commit_visible (e : Fire machine g c h) : c.commit.isSome := by
  cases e with
  | @fire _ _ _ a b patch live chosen =>
  cases a with
  | manager _ m => exact nomatch m
  | core a p => cases b with
    | manager _ m => exact nomatch m
    | core b n =>
      obtain ⟨d,_,more⟩ := Option.bind_eq_some_iff.mp chosen
      obtain ⟨rhs,_,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq; rfl

theorem cost_of_refinement {read : Observer Record Empty} (sim : Refinement o implementation read obs) :
    CostBound o implementation (fun _ u => u) :=
  sim.costBound_visible no_managers (fun e => commit_visible e)

def fireAt (g : Net Node) (i j : Nat) : Option (Charge × Net Node) := do
  let s ← (GroupedThreeUseRuns.sites g).find? fun s => s.i == i && s.j == j
  let patch ← rule s.a s.b
  return (⟨patch.commit,managerCount patch.rhs⟩,
    contract (cellSignature Record Empty) g s.i s.j s.a s.b patch.rhs)

theorem fireAt_sound (hit : fireAt g i j = some (c,u)) : Fire machine (graphOf g) c (graphOf u) := by
  obtain ⟨s,atSite,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨patch,found,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact .fire ((GroupedThreeUseRuns.sites_spec ..).mp (List.mem_of_find?_eq_some atSite)) found

def replay (g : Net Node) : List (Nat × Nat) → Option (List Charge × Net Node)
  | [] => some ([],g)
  | (i,j)::rest => do
    let (c,h) ← fireAt g i j
    let (cs,u) ← replay h rest
    return (c::cs,u)

theorem replay_trace (hit : replay g xs = some (cs,h)) :
    Schedule.Trace (Fire machine) cs (graphOf g) (graphOf h) ∧ cs.length = xs.length := by
  induction xs generalizing g cs with
  | nil => cases hit; exact ⟨.nil,rfl⟩
  | cons ij xs ih =>
    obtain ⟨⟨c,u⟩,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨ds,v⟩,next,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨tail,len⟩ := ih next
    exact ⟨.cons (fireAt_sound one) tail,congrArg Nat.succ len⟩

end S8S10.PortOrigin.FrontCopyMachine
