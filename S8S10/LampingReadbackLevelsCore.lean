import S8S10.LampingReadbackKeyCore
import S8S10.BilateralPortAncestryCore

namespace S8S10.PortOrigin.LampingReadbackConstruction

open CompiledSiteNames (Name Role)
open TotalProducerHistory (Tree)
open BilateralPortAncestry (Origin origin grid)
open ResidualRequests (Descriptor)
open SourceForkRequests (lookup)

private theorem tree_eraser {tr : Compiler.BinderUsePartition.Tree α} (p : List Bool) :
    (CompiledSiteNames.treeIndex tr).read (p,false) ≠ some (i,.dupNeg) := by
  induction tr generalizing p with
  | erase n => cases p <;> simp [CompiledSiteNames.treeIndex]
  | leaf a => simp [CompiledSiteNames.treeIndex]
  | fork n l r hl hr =>
    cases p with
    | nil => simp [CompiledSiteNames.treeIndex]
    | cons b p => cases b <;> first | exact hl p | exact hr p

private theorem role_of_tag {id : Nat} (A : Placement) (t : Term) (p addr : List Branch) (sink : Endpoint)
    (s : Compiler.Builder) (role : Role)
    (hit : (CompiledSiteNames.termIndex A p sink s t).read (addr,role) = some (id,.dupNeg)) :
    ∃ route, role = .fork route := by
  induction t generalizing p addr sink s with
  | var => cases hit
  | lam b ih =>
    cases addr with
    | nil =>
      cases role with
      | «syntax» => cases hit
      | eraser route => exact (tree_eraser route hit).elim
      | fork route => exact ⟨route,rfl⟩
    | cons br addr => cases br <;> first | cases hit | exact ih _ _ _ _ hit
  | app f x fn arg =>
    cases addr with
    | nil => cases role <;> cases h : A p <;> simp [CompiledSiteNames.termIndex,CompiledSiteNames.appIndex,h] at hit
    | cons br addr => cases br <;> first | cases hit | exact fn _ _ _ _ hit | exact arg _ _ _ _ hit

private theorem fork_seed {id : Nat} (hit : CompiledSiteNames.seed A t id .dupNeg = some name) :
    ∃ p route, name = .site p (.fork route) := by
  have resolved := CompiledSiteNames.seed_resolves hit
  cases name with
  | root => cases resolved
  | site p role =>
    obtain ⟨route,rfl⟩ := role_of_tag A t _ p _ _ role resolved
    exact ⟨p,route,rfl⟩

private def clear (d : Descriptor) : Descriptor := {d with front := false}

/-- Source interpretation used to verify the graph's symbolic level. A copy
records the chosen group of the outer request and the inner lexical cut. -/
def ForkKey.request (A : Placement) (t : Term) : ForkKey → Option Descriptor
  | .input name => do
    let (i,_) ← CompiledSiteNames.resolve A t name
    return .initial (← lookup A t i)
  | .copy outer side inner => do
    return (← outer.request A t).copied (← inner.request A t) side

private def Certified (A : Placement) (t : Term) (tr : Tree Name) (d : Descriptor) :=
  ∃ key, fork tr = some (key,d.front) ∧ key.request A t = some (clear d)

private theorem spread_cert (ct : Certified A t tr d) :
    ∃ key, (fork tr).map (fun p => (p.1,true)) = some (key,d.asFront.front) ∧
      key.request A t = some (clear d.asFront) := by
  obtain ⟨key,hit,sem⟩ := ct
  exact ⟨key,by rw [hit]; rfl,sem⟩

private theorem copy_cert (p : Certified A t tr1 d) (n : Certified A t tr2 e) (side : Bool) :
    ∃ key, (do
      let (outer,_) ← fork tr1
      let (inner,front) ← fork tr2
      return (if front then inner else ForkKey.copy outer side inner,front)) =
        some (key,(d.copied e side).front) ∧ key.request A t = some (clear (d.copied e side)) := by
  obtain ⟨outer,fp,sp⟩ := p
  obtain ⟨inner,fn_,sn⟩ := n
  cases h : e.front with
  | true =>
    refine ⟨inner,?_,?_⟩
    · simp [fp,fn_,h,Descriptor.copied]
    · simpa [Descriptor.copied,h] using sn
  | false =>
    refine ⟨.copy outer side inner,?_,?_⟩
    · simp [fp,fn_,h,Descriptor.copied]
    · simp [ForkKey.request,sp,sn,clear,Descriptor.copied,h,Descriptor.objectBase,Descriptor.group]

private theorem grid_cert (choice : a.pairing = some false) (hp : Certified A t tr1 x.descriptor)
    (hn : Certified A t tr2 y.descriptor) (hit : grid x y slot = some z) :
    Certified A t (.output a slot tr1 tr2) z.descriptor := by
  rcases slot with _ | (_ | (_ | (_ | slot))) <;> cases hit
  · simpa only [Certified,fork,choice,Origin.descriptor] using copy_cert hp hn false
  · simpa only [Certified,fork,choice,Origin.descriptor] using copy_cert hp hn true
  all_goals
    obtain ⟨outer,fp,sp⟩ := hp
    obtain ⟨inner,fn_,_⟩ := hn
    exact ⟨outer,by simp [fork,choice,fp,fn_,Origin.descriptor,Descriptor.asFront],sp⟩

private theorem from_history {id : Nat} (ct : t.Closed)
    (seen : TotalProducerHistory.extract (CompiledSiteNames.seed A t) (compileRoot A t) fs id tag = some tr)
    (found : origin (lookup A t) fs id = some x) : Certified A t tr x.descriptor := by
  induction fs generalizing id tag tr x with
  | nil =>
    obtain ⟨name,rfl,live,seed⟩ := TotalProducerHistory.base_input seen
    obtain ⟨q,atQ,rfl⟩ := Option.map_eq_some_iff.mp found
    have actual := (SourceForkRequests.domain A t id).mp (Option.isSome_iff_exists.mpr ⟨_,atQ⟩)
    obtain rfl : tag = .dupNeg := (FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed A t ct)).tag_eq live actual
    obtain ⟨p,route,rfl⟩ := fork_seed seed
    refine ⟨.input (.site p (.fork route)),rfl,?_⟩
    simp [ForkKey.request,CompiledSiteNames.seed_resolves seed,atQ,Origin.descriptor,clear,Descriptor.initial]
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨⟨ap,an⟩,prev⟩ := TotalProducerHistory.old_input old seen
      exact ih prev (by simpa only [origin,if_pos old,if_neg (not_or_intro ap an)] using found)
    · obtain ⟨_,p,n,_,_,pos,neg,rfl⟩ := TotalProducerHistory.born old seen
      simp only [origin,if_neg old] at found
      cases choice : f.action.pairing with
      | some b =>
        cases b with
        | true => simp [choice] at found
        | false =>
          simp only [choice] at found
          obtain ⟨xp,lp,rest⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨xn,ln,slot⟩ := Option.bind_eq_some_iff.mp rest
          exact grid_cert choice (ih pos lp) (ih neg ln) slot
      | none =>
        simp only [choice] at found
        by_cases pFan : f.action.positive = .dupPos
        · rw [if_pos pFan] at found
          obtain ⟨prev,h,rfl⟩ := Option.map_eq_some_iff.mp found
          simpa only [Certified,fork,choice,if_pos pFan,Origin.descriptor] using spread_cert (ih pos h)
        · rw [if_neg pFan] at found
          by_cases nFan : f.action.negative = .dupNeg
          · rw [if_pos nFan] at found
            obtain ⟨prev,h,rfl⟩ := Option.map_eq_some_iff.mp found
            simpa only [Certified,fork,choice,if_neg pFan,if_pos nFan,Origin.descriptor] using spread_cert (ih neg h)
          · simp [nFan] at found

/-- Every live fan after any finite native prefix has a retained level. Its
source interpretation gives the native residual request, including the
copied binder, lexical cut and front bit. -/
theorem live_level (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (live : (i,tag) ∈ r.net.nodes) (fan : SoleFanAncestry.Fan tag) :
    ∃ (tr : Tree Name) (key : ForkKey) (d : Descriptor), CompleteMeetingKeys.vertex t r i tag = some tr ∧
      fork tr = some (key,d.front) ∧ ResidualRequests.requestAt r i = some d ∧
      (key.request (SourcePlacementRecovery.placement r) t).map (fun x => {x with front := d.front}) = some d := by
  let B := SourcePlacementRecovery.placement r
  have input : compileRoot B t = r.initialNet := SourcePlacementRecovery.compile_recovered ct pre
  have path : Schedule.Steps (RefStep o) k (refInit B t) r := by
    unfold refInit
    rw [input,RefState.initialNet_of_steps pre]
    exact pre
  obtain ⟨tr,ht⟩ := (CompleteMeetingKeys.resident ct pre).mp live
  obtain ⟨x,originAt,requestAt,_⟩ := BilateralPortAncestry.live ct path live fan
  have trace : TotalProducerHistory.extract (CompiledSiteNames.seed B t) (compileRoot B t) r.past i tag = some tr := by
    rw [input]
    exact ht
  obtain ⟨key,hk,sem⟩ := from_history ct trace originAt
  refine ⟨tr,key,x.descriptor,ht,hk,requestAt,?_⟩
  rw [sem]
  rfl

end S8S10.PortOrigin.LampingReadbackConstruction
