import S8S10.NativeCheckpointCoverage
import S8S10.LambdaCopyPortBindings

namespace S8S10.PortOrigin.NativePositiveFanOrigin

open TotalProducerHistory (Tree Seed extract)
open NativeCopyReadTrace (lambdaCopy)

/-- Follow the positive producer of a positive fan back to the binder-side
    output of a lambda copy. Return the two input trees of that copy. -/
def parents : Tree α → Option (Tree α × Tree α)
  | .input _ => none
  | .output a slot p n =>
    if a = lambdaCopy ∧ slot = 2 then some (p,n)
    else if a.positive = .dupPos then parents p else none

private theorem lookup_mem {xs : List (Nat × Tag)} (hit : xs.lookup k = some a) : (k,a) ∈ xs := by
  induction xs with
  | nil => cases hit
  | cons cell tail ih =>
    obtain ⟨i,t⟩ := cell
    by_cases eq : k = i
    · subst i
      have tag : t = a := by simpa [List.lookup] using hit
      exact tag ▸ List.mem_cons_self
    · exact .tail _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using hit))

private theorem birth_table (bit : Bool) (a b : Tag) (pos : a.principal = .pos) (neg : b.principal = .neg) :
    (nativeRhs bit a b).all (fun patch => patch.nodes.all fun (slot,tag) =>
      tag != .dupPos || a == .dupPos || (a == .lam && b == .dupNeg && slot == 2)) = true := by
  cases a <;> cases b <;> cases bit <;> first | contradiction | decide +kernel

/-- Entries in the chronological decomposition are actual complete producer
    records on the earlier lambda and duplication request. -/
def HasOrigin (base : Seed α) (g : Net Tag) (r : RefState) : Prop :=
  ∀ {i tree}, extract base g r.past i .dupPos = some tree →
    ∃ newer f older p n, r.past = newer ++ f :: older ∧ f.action = lambdaCopy ∧
      extract base g older f.positiveId .lam = some p ∧
      extract base g older f.negativeId .dupNeg = some n ∧ parents tree = some (p,n)

private theorem later (origin : HasOrigin base g r) (fire : RefFire o r f u) : HasOrigin base g u := by
  have log : u.past = f :: r.past := by cases fire; rfl
  intro i tree hit
  rw [log] at hit ⊢
  by_cases old : i < f.before.nextId
  · obtain ⟨newer,c,older,p,n,eq,act,one,two,root⟩ := origin (TotalProducerHistory.old_input old hit).2
    exact ⟨f::newer,c,older,p,n,by simp [eq],act,one,two,root⟩
  obtain ⟨patch,p,n,rhs,atSlot,hp,hn,rfl⟩ := TotalProducerHistory.born old hit
  have tags : f.action.positive.principal = .pos ∧ f.action.negative.principal = .neg := by
    cases fire with | fire cut _ => exact ⟨cut.2.2.2.1,cut.2.2.2.2.1⟩
  have table := birth_table (f.action.pairing.getD false) _ _ tags.1 tags.2
  change (TotalProducerHistory.rhs f.action).all _ = true at table
  rw [rhs] at table
  have shape := List.all_eq_true.mp table _ (lookup_mem atSlot)
  simp only [bne_self_eq_false,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at shape
  rcases shape with fromFan | ⟨⟨lam,fan⟩,slot⟩
  · obtain ⟨newer,c,older,lp,rq,eq,act,one,two,root⟩ := origin (fromFan ▸ hp)
    have notLam : f.action ≠ lambdaCopy := fun e => by
      rw [e] at fromFan
      contradiction
    exact ⟨f::newer,c,older,lp,rq,by simp [eq],act,one,two,by simp [parents,notLam,fromFan,root]⟩
  · have copyTag : f.action = lambdaCopy := by
      cases fire with
      | @fire i j a b rhs cut rule =>
        change a = .lam at lam
        change b = .dupNeg at fan
        subst a; subst b; rfl
    exact ⟨[],f,r.past,p,n,rfl,copyTag,lam ▸ hp,fan ▸ hn,by simp [parents,copyTag,slot]⟩

theorem compiled (run : Schedule.Steps (RefStep o) k (refInit A t) r) (base : Seed α) :
    HasOrigin base (compileRoot A t) r := by
  have advance {s z} {k} (more : Schedule.Steps (RefStep o) k s z)
      (start : HasOrigin base (compileRoot A t) s) : HasOrigin base (compileRoot A t) z := by
    induction more with
    | nil => exact start
    | cons head _ ih =>
      obtain ⟨_,fire⟩ := head
      exact ih (later start fire)
  apply advance run
  intro i tree hit
  exact (GroupedInitialFanDomain.compile_no_dupPos A t i (TotalProducerHistory.base_input hit).choose_spec.2.1).elim

/-- The selected lambda copy really fired. Its slot 2 is a positive fan,
    and at least one beta fired strictly earlier on that very history. -/
theorem actual_copy (ct : t.Closed) (run : Schedule.Steps (RefStep o) k (refInit A t) r)
    (age : r.past = newer ++ f :: older) (tag : f.action = lambdaCopy) :
    ∃ m u, Schedule.Steps (RefStep o) m (refInit A t) ⟨f.before,older⟩ ∧
      RefFire o ⟨f.before,older⟩ f u ∧ (f.before.nextId+2,.dupPos) ∈ u.net.nodes ∧
      ∃ b ∈ older, b.action = NativeCopyReadTrace.beta := by
  obtain ⟨m,u,pre,fire⟩ := refFire_at_history run age
  refine ⟨m,u,pre,fire,?_,?_⟩
  · generalize hr : (⟨f.before,older⟩ : RefState) = s at fire
    cases fire with
    | @fire i j a b rhs cut rule =>
      obtain rfl := congrArg Action.positive tag
      obtain rfl := congrArg Action.negative tag
      cases bit : o s i j <;> rw [bit] at rule <;> cases rule <;>
        exact FanExchangeGraph.contract_member.mpr (.inr ⟨2,by decide,rfl⟩)
  · obtain ⟨fs,path,_⟩ := pre.labels
    have log : older = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace path
    apply Classical.byContradiction
    intro absent
    have free : ∀ a ∈ fs ++ [f], a.action ≠ NativeCopyReadTrace.beta := by
      intro a mem
      rcases List.mem_append.mp mem with before | last
      · exact fun beta => absent ⟨a,log ▸ List.mem_reverse.mpr before,beta⟩
      · obtain rfl := List.mem_singleton.mp last
        rw [tag]; decide
    have current := (NativeFirstBetaProgress.before_beta ct (path.append (.cons fire .nil)) free).1
      f (List.mem_append_right _ (.head _))
    rw [tag] at current
    exact (by decide : lambdaCopy ∉ ConservativeCopyBound.normalActions) current

/-- At every exposed site the actual positive principal has such an
    origin, even when the source has no normal form and before the choice at
    this site has been made. No origin or matching bit is supplied. -/
theorem meeting (s : SourceDecisionView.Site R ReachableSourceReference.closedInputs) :
    ∃ tree newer f older p n, NativeRetainedFanNames.record s.state s.positive .dupPos = some tree ∧
      s.state.past = newer ++ f :: older ∧ f.action = lambdaCopy ∧
      let base := CompiledSiteNames.seed (SourcePlacementRecovery.placement s.state) s.term
      extract base s.state.initialNet older f.positiveId .lam = some p ∧
      extract base s.state.initialNet older f.negativeId .dupNeg = some n ∧ parents tree = some (p,n) := by
  obtain ⟨_,run⟩ := FiniteNativeReplay.fixed s.path
  have ct : s.term.Closed := s.allowed
  obtain ⟨tree,hit⟩ := (CompleteMeetingKeys.resident ct run.steps).mp s.live.2.1
  have actual : NativeRetainedFanNames.record s.state s.positive .dupPos = some tree := by
    simpa [NativeRetainedFanNames.record,RefState.source_of_steps ct run.steps] using hit
  have initial_ := RefState.initialNet_of_steps run.steps
  change extract _ s.state.initialNet _ _ _ = _ at hit
  rw [initial_] at hit ⊢
  obtain ⟨newer,f,older,p,n,eq,act,one,two,result⟩ := compiled run.steps _ hit
  exact ⟨tree,newer,f,older,p,n,actual,eq,act,one,two,result⟩

/-- Compare the waiting positive fan to the actual newborn at its earlier
    lambda copy. The same two producer trees are recovered at both points,
    across any intervening positive-fan copies or COMM steps. -/
theorem meeting_birth (s : SourceDecisionView.Site R ReachableSourceReference.closedInputs) :
    ∃ newer f older o m u p n, s.state.past = newer ++ f :: older ∧ f.action = lambdaCopy ∧
      Schedule.Steps (RefStep o) m (refInit s.placement s.term) ⟨f.before,older⟩ ∧ RefFire o ⟨f.before,older⟩ f u ∧
      (∃ b ∈ older, b.action = NativeCopyReadTrace.beta) ∧
      ((NativeRetainedFanNames.record s.state s.positive .dupPos).bind parents = some (p,n)) ∧
      CompleteMeetingKeys.vertex s.term u (f.before.nextId+2) .dupPos = some (.output lambdaCopy 2 p n) := by
  obtain ⟨o,run⟩ := FiniteNativeReplay.fixed s.path
  obtain ⟨tree,newer,f,older,p,n,recorded,age,tag,hp,hn,root⟩ := meeting s
  obtain ⟨m,u,pre,fire,_,beta⟩ := actual_copy s.allowed run.steps age tag
  have earlier := RefState.initialNet_of_steps pre
  have now := RefState.initialNet_of_steps run.steps
  have same : (⟨f.before,older⟩ : RefState).initialNet = s.state.initialNet := earlier.trans now.symm
  have vtx (id kind) : CompleteMeetingKeys.vertex s.term ⟨f.before,older⟩ id kind =
      extract (CompiledSiteNames.seed (SourcePlacementRecovery.placement s.state) s.term) s.state.initialNet older id kind := by
    simp [CompleteMeetingKeys.vertex,SourcePlacementRecovery.placement,same]
  have newborn := LambdaCopyPortBindings.front_vertex fire (congrArg Action.positive tag) (congrArg Action.negative tag)
    ((vtx _ _).trans hp) ((vtx _ _).trans hn) true
  exact ⟨newer,f,older,o,m,u,p,n,age,tag,pre,fire,beta,by simp [recorded,root],newborn⟩

end S8S10.PortOrigin.NativePositiveFanOrigin
