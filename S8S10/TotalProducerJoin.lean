import S8S10.TotalProducerPolicy
import S8S10.FiniteProducerJoin

namespace S8S10.PortOrigin.TotalProducerJoin

open Schedule (Trace)
open ProducerEventDiamond (Edge)
open TotalProducerHistory (Seed Tree extract)
open TotalProducerPolicy (Record Policy machine oracle decode decorate event events)

private theorem resident (h : (i,Cell.core a label) ∈ (decorate g book).nodes) :
    (i,a) ∈ g.nodes ∧ label = book i a := by
  obtain ⟨⟨j,b⟩,old,eq⟩ := List.mem_map.mp h
  cases eq
  exact ⟨old,rfl⟩

theorem events_append {base : Seed α} (path : Trace (RefFire o) xs r u) (ys : List Frame) :
    events g base r.past (xs ++ ys) = events g base r.past xs ++ events g base u.past ys := by
  induction path with
  | nil => rfl
  | cons edge _ ih =>
    have past := FixedReference.past_of_trace (Trace.cons edge .nil)
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at past
    simp only [List.cons_append,events,← past,ih]

/-- At one decorated graph firing both principal labels and the complete
    event are realized by an actual native interaction in the chosen raw net. -/
theorem reflect_step {base : Seed α} {choose : Policy α} (wf : r.net.WellFormed nativeSignature bd)
    (edge : Edge (machine choose) (graphOf (TotalProducerPolicy.decode g base r)) e h) :
    ∃ f s, RefFire (oracle g base choose) r f s ∧ graphOf (TotalProducerPolicy.decode g base s) = h ∧ event g base r.past f = e := by
  have formed : (TotalProducerPolicy.decode g base r).WellFormed (cellSignature (Record α) Empty) bd := by
    change (decorate r.net _).wellFormedB _ _ = true
    rwa [TotalProducerPolicy.decorate_wf]
  obtain ⟨p,n,c⟩ := e
  obtain ⟨i,j,patch,live,hit,paid,target⟩ := ProducerEventDiamond.lift (.of_wellFormed formed) edge
  cases p with
  | manager _ m => exact nomatch m
  | core a p =>
    cases n with
    | manager _ m => exact nomatch m
    | core b n =>
      obtain ⟨pa,rfl⟩ := resident live.2.1
      obtain ⟨nb,rfl⟩ := resident live.2.2.1
      let o := oracle g base choose
      let lab := extract base g r.past
      let f := frameOf o r i j a b
      let d := if a = .dupPos ∧ b = .dupNeg then choose (lab i a) (lab j b) else false
      have normal : d = f.action.pairing.getD false := by
        by_cases both : a = .dupPos ∧ b = .dupNeg
        · obtain ⟨rfl,rfl⟩ := both; rfl
        · simp [d,f,frameOf,actionOf,both]
      have action : actionOf a b d = f.action := by
        rw [normal]
        by_cases both : a = .dupPos ∧ b = .dupNeg <;> simp [f,frameOf,actionOf,both]
      have active : ActiveAt nativeSignature r.net i j a b := ⟨live.1,pa,nb,live.2.2.2⟩
      obtain ⟨rhs,chosen⟩ := Option.isSome_iff_exists.mp (nativeRhs_total a b active.2.2.2.1 active.2.2.2.2.1 (o r i j))
      have found : nativeRhs d a b = some rhs := (normal ▸ Lineage.actual_patch ..).trans chosen
      let born (ac : Action) (slot : Nat) : Option (Tree α) := do
        return Tree.output ac slot (← lab i a) (← lab j b)
      change (nativeRhs d a b >>= fun rhs => some (⟨decorate rhs
        (fun slot _ => born (actionOf a b d) slot),some (actionOf a b d)⟩ : Patch (Record α) Empty)) = some patch at hit
      rw [found,action] at hit
      cases Option.some.inj hit
      refine ⟨_,_,RefFire.fire active chosen,?_,?_⟩
      · exact (congrArg graphOf (TotalProducerPolicy.successor g base chosen)).trans target
      · change c = ⟨some f.action,managerCount (decorate rhs _)⟩ at paid
        simp only [noManagers] at paid
        cases paid
        rfl

/-- Reflect every finite suffix from the decorated quotient onto an existing
    raw state with its own history. No common concrete node numbering is needed. -/
theorem reflect {base : Seed α} {choose : Policy α} (wf : r.net.WellFormed nativeSignature bd)
    (tr : Trace (Edge (machine choose)) es (graphOf (TotalProducerPolicy.decode g base r)) target) :
    ∃ fs u, Trace (RefFire (oracle g base choose)) fs r u ∧ graphOf (TotalProducerPolicy.decode g base u) = target ∧
      events g base r.past fs = es := by
  generalize start : graphOf (TotalProducerPolicy.decode g base r) = s at tr
  induction tr generalizing r with
  | nil => exact ⟨[],r,.nil,start,rfl⟩
  | cons edge _ ih =>
    obtain ⟨f,s,fire,atNext,ev⟩ := reflect_step wf (start ▸ edge)
    obtain ⟨fs,u,tail,atEnd,rest⟩ := ih (fire.wellFormed wf) atNext
    have past : s.past = f :: r.past := by cases fire; rfl
    exact ⟨f :: fs,u,.cons fire tail,atEnd,by rw [events,← past,rest,ev]⟩

/-- Extend any two finite native schedules of one immutable producer policy.
    Each continuation uses a sublist of the opposing prefix's full events
    in their original order, and the decorated terminal points of the two
    extended prefixes coincide. The endpoints need not be normal. -/
theorem detailed {base : Seed α} {choose : Policy α} (wf : s.net.WellFormed nativeSignature bd)
    (left : Trace (RefFire (oracle g base choose)) xs s r) (right : Trace (RefFire (oracle g base choose)) ys s u) :
    ∃ fs gs v w, Trace (RefFire (oracle g base choose)) fs r v ∧ Trace (RefFire (oracle g base choose)) gs u w ∧
      graphOf (TotalProducerPolicy.decode g base v) = graphOf (TotalProducerPolicy.decode g base w) ∧
      (events g base s.past (xs ++ fs)).Perm (events g base s.past (ys ++ gs)) ∧
      (events g base r.past fs).Sublist (events g base s.past ys) ∧ (events g base u.past gs).Sublist (events g base s.past xs) := by
  have formed : ProducerEventDiamond.Formed bd (graphOf (TotalProducerPolicy.decode g base s)) := by
    refine ⟨_,rfl,?_⟩
    change (decorate s.net _).wellFormedB _ _ = true
    rwa [TotalProducerPolicy.decorate_wf]
  obtain ⟨_,_,_,l,h,perm,subL,subR⟩ := ProducerEventDiamond.machine_join_sublists formed
    (TotalProducerPolicy.detailed left) (TotalProducerPolicy.detailed right)
  obtain ⟨fs,v,a,eq,rfl⟩ := reflect (reference_wellFormed left.steps wf) l
  obtain ⟨gs,w,b,eq',rfl⟩ := reflect (reference_wellFormed right.steps wf) h
  exact ⟨fs,gs,v,w,a,b,eq.trans eq'.symm,by
    simpa only [events_append left,events_append right] using perm,subL,subR⟩

end S8S10.PortOrigin.TotalProducerJoin
