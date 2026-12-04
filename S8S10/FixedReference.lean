import S8S10.ContractSquare
import S8S10.PhysicalCosts

namespace S8S10.FixedReference

open RepresentativeFire (PortsDeclared)

/-- Histories are absent from this state because the fan answer is fixed.
    Equality still retains the entire net, including garbage. -/
abbrev State := {q : Graph Tag // ∃ g, graphOf g = q ∧ g.WellFormed nativeSignature [.neg]}
abbrev WF (r : RefState) := r.net.WellFormed nativeSignature [.neg]
def state (r : RefState) (wf : WF r) : State := ⟨graphOf r.net,r.net,rfl,wf⟩
def oracle (bit : Bool) : Oracle := fun _ _ _ => bit

private def Site (bit : Bool) (g : Net Tag) (c : Action) (target : Graph Tag) : Prop :=
  ∃ i j a b rhs, ActiveAt nativeSignature g i j a b ∧ nativeRhs bit a b = some rhs ∧
    actionOf a b bit = c ∧ graphOf (contract nativeSignature g i j a b rhs) = target

private theorem transport (change : Presentation g h) (decl : PortsDeclared g)
    (atSite : Site bit g c target) : Site bit h c target := by
  obtain ⟨i,j,a,b,rhs,active,chosen,rfl,rfl⟩ := atSite
  cases change with
  | rename f inv l r =>
    let names : RepresentativeFire.Names := ⟨f,inv,l,r⟩
    obtain ⟨apart,ma,mb,sa,sb,wire⟩ := active
    refine ⟨f i,f j,a,b,rhs,⟨fun eq => apart (names.injective eq),
      List.mem_map.mpr ⟨_,ma,rfl⟩,List.mem_map.mpr ⟨_,mb,rfl⟩,sa,sb,?_⟩,chosen,rfl,?_⟩
    · exact wire.imp (fun m => List.mem_map.mpr ⟨_,m,rfl⟩) (fun m => List.mem_map.mpr ⟨_,m,rfl⟩)
    · exact RepresentativeFire.contract_rename _ _ _ names _ _ _ _ decl
        (.of_wellFormed (nativeRhs_valid _ _ _ _ chosen)) ma mb
  | order ns ws =>
    exact ⟨i,j,a,b,rhs,RepresentativeLift.active_order ns ws active,chosen,rfl,
      (ContractPresentation.contract_order _ _ _ _ _ _ ns ws).symm⟩
  | flip x y rest eq =>
    exact ⟨i,j,a,b,rhs,RepresentativeLift.active_flip eq active,chosen,rfl,
      (ContractPresentation.contract_flip _ _ _ _ _ _ _ x y rest eq).symm⟩

def Step (bit : Bool) (s : State) (c : Action) (t : State) : Prop :=
  ∀ g, graphOf g = s.val → g.WellFormed nativeSignature [.neg] → Site bit g c t.val

private theorem step_of_site (s t : State) (rep : graphOf g = s.val)
    (atSite : Site bit g c t.val) : Step bit s c t := by
  let test : Graph Tag → Prop := Quot.lift (fun g => PortsDeclared g → Site bit g c t.val) (by
    intro a b pres
    have back := RepresentativeLift.presentation_back pres
    exact propext ⟨fun ok d => transport pres (RepresentativeLift.declared_forward back d)
      (ok (RepresentativeLift.declared_forward back d)),fun ok d => transport back
      (RepresentativeLift.declared_forward pres d) (ok (RepresentativeLift.declared_forward pres d))⟩)
  have holds : test (graphOf g) := fun _ => atSite
  intro raw same wf
  rw [rep,←same] at holds
  exact holds (.of_wellFormed wf)

theorem wellFormed (wf : WF r) (fire : RefFire o r f u) : WF u := by
  cases fire with
  | fire pair chosen => exact contract_wellFormed wf pair (nativeRhs_valid _ _ _ _ chosen)

theorem project (wf : WF r) (fire : RefFire (oracle bit) r f u) :
    Step bit (state r wf) f.action (state u (wellFormed wf fire)) := by
  apply step_of_site _ _ (g := r.net) rfl
  cases fire with
  | fire pair chosen => exact ⟨_,_,_,_,_,pair,chosen,rfl,rfl⟩

theorem replay (wf : WF r) (st : Step bit (state r wf) c t) :
    ∃ f u, RefFire (oracle bit) r f u ∧ f.action = c ∧ graphOf u.net = t.val := by
  obtain ⟨i,j,a,b,rhs,live,chosen,rfl,graph⟩ := st r.net rfl wf
  exact ⟨_,_,RefFire.fire (oracle := oracle bit) live chosen,rfl,graph⟩

/-- One-step squares retain the original native action labels. Both arms
    lift to the same representative before comparing sites and allocations. -/
theorem square (bit : Bool) {s t u : State} (st : Step bit s c t) (su : Step bit s d u) :
    (t = u ∧ c = d) ∨ ∃ z, Step bit t d z ∧ Step bit u c z := by
  obtain ⟨g,repr,wf⟩ := s.property
  obtain ⟨i,j,a,b,rhs,ab,chooseAB,rfl,endT⟩ := st g repr wf
  obtain ⟨k,l,a',b',rhs',cd,chooseCD,rfl,endU⟩ := su g repr wf
  rcases ab.eq_or_disjoint wf cd with ⟨rfl,rfl,rfl,rfl⟩ | apart
  · obtain rfl := Option.some.inj (chooseAB.symm.trans chooseCD)
    exact .inl ⟨Subtype.ext (endT.symm.trans endU),rfl⟩
  · let p : ResidualAllocation.PairPatch Tag := ⟨i,j,a,b,rhs⟩
    let q : ResidualAllocation.PairPatch Tag := ⟨k,l,a',b',rhs'⟩
    let sig := nativeSignature
    have pt := nativeRhs_valid _ _ _ _ chooseAB
    have qt := nativeRhs_valid _ _ _ _ chooseCD
    have eq := ContractSquare.commutes sig [.neg] g p q wf ab cd apart pt qt
    have rev : DisjointPair k l i j := ⟨apart.1.symm,apart.2.2.1.symm,apart.2.1.symm,apart.2.2.2.symm⟩
    let z := q.fire sig (p.fire sig g)
    have wz : z.WellFormed sig [.neg] := contract_wellFormed (contract_wellFormed wf ab pt) (cd.after_disjoint apart) qt
    let target : State := ⟨graphOf z,z,rfl,wz⟩
    refine .inr ⟨target,step_of_site _ _ endT ?_,step_of_site _ _ endU ?_⟩
    · exact ⟨_,_,_,_,_,cd.after_disjoint apart,chooseCD,rfl,rfl⟩
    · exact ⟨_,_,_,_,_,ab.after_disjoint rev,chooseAB,rfl,eq.symm⟩

theorem wellFormed_trace (wf : WF r) (path : Schedule.Trace (RefFire o) fs r u) : WF u := by
  induction path with
  | nil => exact wf
  | cons fire _ ih => exact ih (wellFormed wf fire)

theorem project_trace (wf : WF r) (path : Schedule.Trace (RefFire (oracle bit)) fs r u) :
    Schedule.Trace (Step bit) (fs.map Frame.action) (state r wf) (state u (wellFormed_trace wf path)) := by
  induction path with
  | nil => exact .nil
  | cons fire _ ih => exact .cons (project wf fire) (ih (wellFormed wf fire))

theorem replay_trace (wf : WF r) (path : Schedule.Trace (Step bit) cs (state r wf) t) :
    ∃ fs u, Schedule.Trace (RefFire (oracle bit)) fs r u ∧ fs.map Frame.action = cs ∧ graphOf u.net = t.val := by
  generalize eq : state r wf = s at path
  induction path generalizing r with
  | nil => exact ⟨[],r,.nil,rfl,congrArg Subtype.val eq⟩
  | cons fire tail ih =>
    rw [←eq] at fire
    obtain ⟨f,u,one,action,graph⟩ := replay wf fire
    obtain ⟨fs,v,more,actions,last⟩ := ih (wellFormed wf one) (Subtype.ext graph)
    exact ⟨f :: fs,v,.cons one more,by simp [action,actions],last⟩

theorem terminal_iff (wf : WF r) (bit : Bool) :
    Schedule.Terminal (Schedule.Unlabelled (Step bit)) (state r wf) ↔ Schedule.Terminal (RefStep (oracle bit)) r := by
  constructor
  · rintro stop u ⟨f,edge⟩
    exact stop _ ⟨_,project wf edge⟩
  · rintro stop u ⟨c,edge⟩
    obtain ⟨_,_,fire,_,_⟩ := replay wf edge
    exact stop _ ⟨_,fire⟩

theorem labelDiamond (bit : Bool) : Schedule.LabelDiamond (Step bit) :=
  fun st su => square bit st su

theorem same_terminal (wf : WF s) (left : Schedule.Trace (RefFire (oracle bit)) fs s t)
    (right : Schedule.Trace (RefFire (oracle bit)) gs s u)
    (hlt : Schedule.Terminal (RefStep (oracle bit)) t) (hlu : Schedule.Terminal (RefStep (oracle bit)) u) :
    graphOf t.net = graphOf u.net ∧ (fs.map Frame.action).Perm (gs.map Frame.action) := by
  obtain ⟨same,perm⟩ := Schedule.LabelDiamond.agrees (E := Step bit) (labelDiamond bit) (project_trace wf left) (project_trace wf right)
    ((terminal_iff _ _).mpr hlt) ((terminal_iff _ _).mpr hlu)
  exact ⟨congrArg Subtype.val same,perm⟩

theorem past_of_trace (run : Schedule.Trace (RefFire o) fs r u) : u.past = fs.reverse ++ r.past := by
  induction run with
  | nil => rfl
  | cons fire _ ih => cases fire; simpa [List.append_assoc] using ih

theorem switch_nonfan (fire : RefFire o r f u) (off : f.action.pairing = none) (other : Oracle) :
    RefFire other r f u := by
  cases fire with
  | @fire i j a b rhs active selected =>
    have no : ¬ (a = .dupPos ∧ b = .dupNeg) := by rintro ⟨rfl,rfl⟩; cases off
    have same : nativeRhs (other r i j) a b = nativeRhs (o r i j) a b := by
      cases other r i j <;> cases o r i j <;> simp [oracle_irrelevant_off_fans _ _ no]
    have hit := RefFire.fire (oracle := other) active (same.trans selected)
    simpa [frameOf,actionOf,no] using hit

theorem switch_trace (run : Schedule.Trace (RefFire o) fs r u)
    (off : ∀ f ∈ fs, f.action.pairing = none) (other : Oracle) : Schedule.Trace (RefFire other) fs r u := by
  induction run with
  | nil => exact .nil
  | cons fire _ ih => exact .cons (switch_nonfan fire (off _ (.head _)) other) (ih (fun f h => off f (.tail _ h)))

/-- After a prefix has consumed the full number of fan answers on a known
    terminating run, a whole-net completion exists without any further fan
    decision. The same raw suffix is legal for every history-dependent oracle. -/
theorem complete_after_fans (wf : WF s) (known : Schedule.Trace (RefFire (oracle bit)) fs s t)
    (halt : Schedule.Terminal (RefStep (oracle bit)) t)
    (pre : Schedule.Trace (RefFire (oracle bit)) gs s r)
    (budget : ((fs.map Frame.action).filterMap Action.pairing).length ≤
      ((gs.map Frame.action).filterMap Action.pairing).length) :
    ∃ hs u, (∀ o : Oracle, Schedule.Trace (RefFire o) hs r u ∧ Schedule.Terminal (RefStep o) u) ∧
      (∀ f ∈ hs, f.action.pairing = none) ∧ graphOf u.net = graphOf t.net ∧
      (fs.map Frame.action).Perm ((gs ++ hs).map Frame.action) := by
  obtain ⟨rest,path,labels⟩ := Schedule.LabelDiamond.completePrefix (E := Step bit) (labelDiamond bit) (project_trace wf known)
    ((terminal_iff _ _).mpr halt) (project_trace wf pre)
  obtain ⟨hs,u,suffix,actions,graph⟩ := replay_trace (wellFormed_trace wf pre) path
  have count := (labels.filterMap Action.pairing).length_eq
  simp only [List.filterMap_append,List.length_append] at count
  have empty : rest.filterMap Action.pairing = [] := List.length_eq_zero_iff.mp (by omega)
  have off (f) (m : f ∈ hs) : f.action.pairing = none := by
    cases e : f.action.pairing with
    | none => rfl
    | some c =>
      have mem := List.mem_filterMap.mpr ⟨_,actions ▸ List.mem_map_of_mem (f := Frame.action) m,e⟩
      rw [empty] at mem
      contradiction
  have wfu := wellFormed_trace (wellFormed_trace wf pre) suffix
  have eq : state u wfu = state t (wellFormed_trace wf known) := Subtype.ext graph
  have stopped : Schedule.Terminal (RefStep (oracle bit)) u :=
    (terminal_iff wfu bit).mp (eq ▸ (terminal_iff _ _).mpr halt)
  refine ⟨hs,u,fun o => ⟨switch_trace suffix off o,(ref_terminal_iff o u).mpr ((ref_terminal_iff _ _).mp stopped)⟩,
    off,graph,?_⟩
  simpa [List.map_append,actions] using labels

end S8S10.FixedReference
