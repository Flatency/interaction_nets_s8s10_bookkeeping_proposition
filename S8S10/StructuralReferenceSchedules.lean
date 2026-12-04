import S8S10.PhysicalAddressReadback
import S8S10.PhysicalCosts
import S8S10.FiniteProducerJoin

namespace S8S10.PortOrigin.StructuralReferenceSchedules

open Schedule (Trace Terminal Steps MaximalRun)
open PhysicalAddressReadback (Structural)
open LampingProjection (LampingResult)

variable {B : Implementation L M} {read : Observer L M} {g z : Live B}

/-- Replay and finish can insert management steps. Only the actual
    committed actions survive the filter, in the requested reference order. -/
theorem replay (sim : Refinement o B read obs) (rel : sim.related r g)
    (pre : Trace (RefFire o) es r s) (stop : Terminal (RefStep o) s) :
    ∃ cs h, Trace (LiveFire B) cs g h ∧ Terminal (RunStep B) h ∧ sim.related s h ∧
      cs.filterMap Charge.commit = es.map Frame.action := by
  obtain ⟨left,x,l,commits,lr⟩ := sim.replayTrace pre rel
  obtain ⟨right,h,end_,quiet,hr,halt⟩ := sim.finish lr stop
  exact ⟨_,h,l.append end_,halt,hr,by simp [commits,quiet]⟩

/-- Compare *unrelated orders* from a synchronized start. After replaying
    any reference prefix, complete its physical replay to the known
    physical terminal and project the suffix. This retains the multiset
    of the original charged actions, including ANN/COMM decisions. -/
theorem extend (sim : Refinement o B read obs) (rel : sim.related r g)
    (known : Trace (LiveFire B) cs g z) (halt : Terminal (RunStep B) z)
    (other : Trace (RefFire o) ys r u) :
    ∃ fs v, Trace (RefFire o) fs u v ∧ Terminal (RefStep o) v ∧ sim.related v z ∧
      (cs.filterMap Charge.commit).Perm ((ys ++ fs).map Frame.action) := by
  obtain ⟨qs,x,copy,paid,mid⟩ := sim.replayTrace other rel
  obtain ⟨tail,path,perm⟩ := Schedule.LabelDiamond.completePrefix (E := LiveFire B) (PhysicalSquare.labelDiamond B) known halt copy
  obtain ⟨fs,v,back,commits,last⟩ := sim.project mid path
  exact ⟨fs,v,back,sim.terminal_reflects last halt,last,by
    simpa only [List.filterMap_append,paid,commits,List.map_append] using perm.filterMap Charge.commit⟩

theorem reference_maximal (sim : Refinement o B read obs) (rel : sim.related r g)
    (known : Trace (LiveFire B) cs g z) (halt : Terminal (RunStep B) z)
    (run : MaximalRun (RefStep o) r out) :
    ∃ s fs, out = some ((cs.filterMap Charge.commit).length,s) ∧ Trace (RefFire o) fs r s ∧
      sim.related s z ∧ (cs.filterMap Charge.commit).Perm (fs.map Frame.action) := by
  cases run with
  | finite pre end_ =>
    obtain ⟨fs,tr,len⟩ := pre.labels
    obtain ⟨more,v,path,_,last,perm⟩ := extend sim rel known halt tr
    cases path with
    | cons edge _ => exact (end_ _ ⟨_,edge⟩).elim
    | nil =>
      rw [List.append_nil] at perm
      have n := perm.length_eq
      rw [List.length_map,len] at n
      exact ⟨_,fs,by rw [n],tr,last,perm⟩
  | infinite inf =>
    obtain ⟨_,pre⟩ := inf.prefixOfLength ((cs.filterMap Charge.commit).length + 1)
    obtain ⟨fs,tr,len⟩ := pre.labels
    obtain ⟨more,_,_,_,_,perm⟩ := extend sim rel known halt tr
    have no := perm.length_eq
    simp only [List.length_map,List.length_append,len] at no
    omega

/-- Existence of a complete physical or reference path are equivalent under
    the structural obligations alone, at each placement separately. -/
theorem halts_iff (structureOnly : Structural o B I) (ct : t.Closed) :
    (∃ k r, Steps (RefStep o) k (refInit A t) r ∧ Terminal (RefStep o) r) ↔
      ∃ cs h, Trace (LiveFire B) cs (start B A t ct) h ∧ Terminal (RunStep B) h := by
  obtain ⟨sim,_,_⟩ := structureOnly
  constructor
  · rintro ⟨k,r,path,stop⟩
    obtain ⟨_,tr,_⟩ := path.labels
    obtain ⟨cs,h,run,done_,_,_⟩ := replay sim (sim.initial A t ct) tr stop
    exact ⟨cs,h,run,done_⟩
  · rintro ⟨cs,h,run,done_⟩
    obtain ⟨_,r,path,_,rel⟩ := sim.project (sim.initial A t ct) run
    exact ⟨_,r,path.steps,sim.terminal_reflects rel done_⟩

/-- A finite halt on *either* side suffices. The reference need not have a
    producer-only policy or a diamond on raw histories. Each complete
    reference trace has the same multiset of committed actions. Physical
    executions have the same multiset of charges and the same total work.
    No source normalization or observation hypothesis is used. -/
theorem all_orders (structureOnly : Structural o B I) (ct : t.Closed)
    (known : (∃ k r, Steps (RefStep o) k (refInit A t) r ∧ Terminal (RefStep o) r) ∨
      ∃ cs h, Trace (LiveFire B) cs (start B A t ct) h ∧ Terminal (RunStep B) h) :
    ∃ cs z, Trace (LiveFire B) cs (start B A t ct) z ∧ Terminal (RunStep B) z ∧
      (∀ {out}, MaximalRun (RefStep o) (refInit A t) out →
        ∃ r fs, out = some ((cs.filterMap Charge.commit).length,r) ∧
          Trace (RefFire o) fs (refInit A t) r ∧ (cs.filterMap Charge.commit).Perm (fs.map Frame.action)) ∧
      (∀ {out}, MaximalRun (RunStep B) (start B A t ct) out → out = some (cs.length,z)) ∧
      ∀ {ds h}, Trace (LiveFire B) ds (start B A t ct) h → Terminal (RunStep B) h →
        h = z ∧ ds.Perm cs ∧ ∀ m, Cost.work m ds = Cost.work m cs := by
  obtain ⟨cs,z,path,halt⟩ := known.elim ((halts_iff structureOnly ct).mp) id
  obtain ⟨sim,_,_⟩ := structureOnly
  refine ⟨cs,z,path,halt,?_,fun run => PhysicalSquare.maximal path.steps halt run,?_⟩
  · intro out run
    obtain ⟨r,fs,done_,tr,_,paid⟩ := reference_maximal sim (sim.initial A t ct) path halt run
    exact ⟨r,fs,done_,tr,paid⟩
  · intro ds h run stop
    have same := PhysicalSquare.same_cost run path stop halt
    exact ⟨(same 0).1,(same 0).2.1,fun m => (same m).2.2⟩

/-- To check the parametrized bound one may select any *attained* pair
    of terminal witnesses per terminating input and placement. No
    monotonicity of F, no all-LAPP assumption, and no fairness are needed. -/
theorem cost_iff (structureOnly : Structural o B I) (F : Cost.Bound) :
    CostBound o B F ↔ ∀ A t (ct : t.Closed),
      (∃ k r, Steps (RefStep o) k (refInit A t) r ∧ Terminal (RefStep o) r) →
      ∃ cs h, Trace (LiveFire B) cs (start B A t ct) h ∧ Terminal (RunStep B) h ∧
        Cost.work (managerCount (B.initial A t)) cs ≤ F (compileRoot A t).nodes.length (cs.filterMap Charge.commit).length := by
  constructor
  · rintro cost A t ct ⟨k,r,pre,halt⟩
    obtain ⟨sim,_,_⟩ := structureOnly
    obtain ⟨fs,tr,len⟩ := pre.labels
    obtain ⟨cs,h,run,stop,_,commits⟩ := replay sim (sim.initial A t ct) tr halt
    refine ⟨cs,h,run,stop,?_⟩
    rw [commits,List.length_map,len]
    exact cost A t ct k r cs h pre halt run stop
  · intro one A t ct k r ds h refRun refHalt phys stop
    obtain ⟨cs,z,witness,done_,bound⟩ := one A t ct ⟨k,r,refRun,refHalt⟩
    obtain ⟨sim,_,_⟩ := structureOnly
    obtain ⟨_,_,out,_,_,_⟩ := reference_maximal sim (sim.initial A t ct) witness done_ (.finite refRun refHalt)
    have size : k = (cs.filterMap Charge.commit).length := congrArg Prod.fst (Option.some.inj out)
    rw [(PhysicalSquare.same_cost phys witness stop done_ _).2.2,size]
    exact bound

/-- Structural refinement suffices for the exact fuel test, including
    implementations with administrative steps before and after commits. -/
theorem driver_iff (structureOnly : Structural o B I) (ct : t.Closed) (A : Placement) (fuel : Nat) :
    (ReferenceDriver.finish? o fuel (refInit A t)).isSome = true ↔
      ∀ k r, Steps (RefStep o) k (refInit A t) r → k ≤ fuel := by
  constructor
  · intro done_ k r pre
    obtain ⟨z,found⟩ := Option.isSome_iff_exists.mp done_
    obtain ⟨⟨m,le,refRun⟩,stop⟩ := ReferenceDriver.sound found
    obtain ⟨fs,tr,len⟩ := refRun.labels
    obtain ⟨other,path,size⟩ := pre.labels
    obtain ⟨sim,_,_⟩ := structureOnly
    obtain ⟨cs,_,physical,halt,_,commits⟩ := replay sim (sim.initial A t ct) tr stop
    obtain ⟨tail,_,_,_,_,perm⟩ := extend sim (sim.initial A t ct) physical halt path
    have count := perm.length_eq
    simp only [commits,List.length_map,List.length_append,len,size] at count
    omega
  · exact fun bound => Option.isSome_iff_exists.mpr (ReferenceDriver.finish_of_bound bound)

theorem driver_of_halt (structureOnly : Structural o B I) (ct : t.Closed)
    (run : Steps (RefStep o) k (refInit A t) r) (stop : Terminal (RefStep o) r) :
    ∃ z, ReferenceDriver.finish? o k (refInit A t) = some z := by
  obtain ⟨sim,_,_⟩ := structureOnly
  obtain ⟨fs,tr,len⟩ := run.labels
  obtain ⟨cs,_,physical,halt,_,commits⟩ := replay sim (sim.initial A t ct) tr stop
  apply ReferenceDriver.finish_of_bound
  intro m v path
  obtain ⟨ys,other,size⟩ := path.labels
  obtain ⟨tail,_,_,_,_,perm⟩ := extend sim (sim.initial A t ct) physical halt other
  have count := perm.length_eq
  simp only [commits,List.length_map,List.length_append,len,size] at count
  omega


/-- Necessary test on a proposed reference alone. Two accepted terminating
    histories with different action multisets, even at equal lengths and
    with equal answers, exclude every physical refinement of this kind. -/
theorem terminal_actions (structureOnly : Structural o B I) (ct : t.Closed)
    (left : Trace (RefFire o) xs (refInit A t) r) (stop : Terminal (RefStep o) r)
    (right : Trace (RefFire o) ys (refInit A t) s) (end_ : Terminal (RefStep o) s) :
    (xs.map Frame.action).Perm (ys.map Frame.action) := by
  obtain ⟨sim,_,_⟩ := structureOnly
  have initial := sim.initial A t ct
  obtain ⟨cs,g,path,halt,_,lc⟩ := replay sim initial left stop
  obtain ⟨ds,h,other,halt',_,rc⟩ := replay sim initial right end_
  have perm := ((PhysicalSquare.same_cost path other halt halt' 0).2.1).filterMap Charge.commit
  rwa [lc,rc] at perm

/-- Compare two finite reference prefixes even if the source has no normal
    form and neither prefix can halt. Each native suffix is a subsequence
    of the other prefix's actions, after filtering the physical management
    steps; both reference endpoints relate to the same physical state. -/
theorem finite_join (sim : Refinement o B read obs) (rel : sim.related s g)
    (left : Trace (RefFire o) xs s r) (right : Trace (RefFire o) ys s u) :
    ∃ fs hs v w, ∃ z : Live B, Trace (RefFire o) fs r v ∧ Trace (RefFire o) hs u w ∧
      sim.related v z ∧ sim.related w z ∧
      ((xs ++ fs).map Frame.action).Perm ((ys ++ hs).map Frame.action) ∧
      (fs.map Frame.action).Sublist (ys.map Frame.action) ∧ (hs.map Frame.action).Sublist (xs.map Frame.action) := by
  obtain ⟨cs,l,pl,actsL,rl⟩ := sim.replayTrace left rel
  obtain ⟨ds,h,ph,actsR,rr⟩ := sim.replayTrace right rel
  obtain ⟨z,as_,bs_,lp,rp,perm,lsub,rsub⟩ :=
    Schedule.LabelDiamond.joinSublists (E := LiveFire B) (PhysicalSquare.labelDiamond B) pl ph
  obtain ⟨fs,v,tailL,moreL,lastL⟩ := sim.project rl lp
  obtain ⟨hs,w,tailR,moreR,lastR⟩ := sim.project rr rp
  refine ⟨fs,hs,v,w,z,tailL,tailR,lastL,lastR,?_,?_,?_⟩
  · simpa only [List.filterMap_append,actsL,actsR,moreL,moreR,List.map_append] using perm.filterMap Charge.commit
  · simpa only [moreL,actsR] using lsub.filterMap Charge.commit
  · simpa only [moreR,actsL] using rsub.filterMap Charge.commit

/-- A necessary condition on the reference policy stated without any
    candidate types. It is not claimed sufficient for a local realization.
    Action labels include the selected fan decision, not four-port origins. -/
def FiniteAgreement (o : Oracle) : Prop :=
  ∀ {t A n s}, t.Closed → Steps (RefStep o) n (refInit A t) s →
    ∀ {xs ys r u}, Trace (RefFire o) xs s r → Trace (RefFire o) ys s u →
      ∃ fs hs v w, Trace (RefFire o) fs r v ∧ Trace (RefFire o) hs u w ∧
        ((xs ++ fs).map Frame.action).Perm ((ys ++ hs).map Frame.action) ∧
        (fs.map Frame.action).Sublist (ys.map Frame.action) ∧ (hs.map Frame.action).Sublist (xs.map Frame.action)

theorem FiniteAgreement.of_refinement (sim : Refinement o B read obs) : FiniteAgreement o := by
  intro t A n s ct pre xs ys r u l h
  obtain ⟨_,path,_⟩ := pre.labels
  obtain ⟨_,g,_,_,rel⟩ := sim.replayTrace path (sim.initial A t ct)
  obtain ⟨fs,hs,v,w,_,ll,rr,_,_,perm,ls,rs⟩ := finite_join sim rel l h
  exact ⟨fs,hs,v,w,ll,rr,perm,ls,rs⟩

theorem necessary (structureOnly : Structural o B I) : FiniteAgreement o := by
  obtain ⟨sim,_,_⟩ := structureOnly
  exact FiniteAgreement.of_refinement sim

/-- Pure reference consequence of the finite test. No implementation is
    needed to bound any sibling prefix by a known terminating one. -/
theorem FiniteAgreement.remaining (agrees : FiniteAgreement o) (ct : t.Closed)
    (pre : Steps (RefStep o) n (refInit A t) s) (known : Trace (RefFire o) xs s r)
    (stop : Terminal (RefStep o) r) (other : Trace (RefFire o) ys s u) :
    ∃ hs w, Trace (RefFire o) hs u w ∧ (xs.map Frame.action).Perm ((ys ++ hs).map Frame.action) := by
  obtain ⟨fs,hs,v,w,l,h,p,_,_⟩ := agrees ct pre known other
  cases l with
  | nil => exact ⟨hs,w,h,by simpa using p⟩
  | cons e _ => exact (stop _ ⟨_,e⟩).elim

theorem FiniteAgreement.bound (agrees : FiniteAgreement o) (ct : t.Closed)
    (pre : Steps (RefStep o) n (refInit A t) s) (known : Trace (RefFire o) xs s r)
    (stop : Terminal (RefStep o) r) (other : Steps (RefStep o) k s u) : k ≤ xs.length := by
  obtain ⟨ys,tr,len⟩ := other.labels
  obtain ⟨hs,_,_,perm⟩ := agrees.remaining ct pre known stop tr
  have eq := perm.length_eq
  simp only [List.length_map,List.length_append,len] at eq
  omega

/-- Reference-only maximal schedule theorem. The criterion checks finite
    prefixes even on divergent inputs; the conclusion needs a finite halt
    only at the state where random descent is claimed. -/
theorem FiniteAgreement.maximal (agrees : FiniteAgreement o) (ct : t.Closed)
    (pre : Steps (RefStep o) n (refInit A t) s) (known : Trace (RefFire o) xs s r)
    (stop : Terminal (RefStep o) r) (run : MaximalRun (RefStep o) s out) :
    ∃ w ys, out = some (xs.length,w) ∧ Trace (RefFire o) ys s w ∧ (xs.map Frame.action).Perm (ys.map Frame.action) := by
  cases run with
  | finite path end_ =>
    obtain ⟨ys,tr,len⟩ := path.labels
    obtain ⟨hs,_,rest,perm⟩ := agrees.remaining ct pre known stop tr
    cases rest with
    | cons e _ => exact (end_ _ ⟨_,e⟩).elim
    | nil =>
      rw [List.append_nil] at perm
      have size := perm.length_eq
      simp only [List.length_map,len] at size
      exact ⟨_,ys,by rw [size],tr,perm⟩
  | infinite inf =>
    obtain ⟨_,p⟩ := inf.prefixOfLength (xs.length+1)
    have impossible := agrees.bound ct pre known stop p
    omega

theorem FiniteAgreement.driver (agrees : FiniteAgreement o) (ct : t.Closed)
    (run : Steps (RefStep o) k (refInit A t) r) (stop : Terminal (RefStep o) r) :
    ∃ z, ReferenceDriver.finish? o k (refInit A t) = some z := by
  obtain ⟨xs,tr,len⟩ := run.labels
  apply ReferenceDriver.finish_of_bound
  exact fun _ _ prefixRun => len ▸ agrees.bound ct .nil tr stop prefixRun

/-- No candidate BK occurs on either side. Under finite agreement,
    normal-halt soundness and conservative completeness require only the
    fixed native driver. A claimed physical/readback correspondence is a
    separate issue. -/
theorem FiniteAgreement.normalization (agrees : FiniteAgreement o) :
    (VisibleTerminalReference.NormalHalts o ∧ VisibleTerminalReference.Frozen o) ↔
      (∀ {t}, t.Closed → ∀ A fuel r, ReferenceDriver.finish? o fuel (refInit A t) = some r →
        ∃ v, LampingResult t v) ∧
      (∀ {t v}, t.Closed → LampingResult t v → ∃ fuel r, ReferenceDriver.finish? o fuel (refInit allLAPP t) = some r) := by
  constructor
  · rintro ⟨sound,frozen⟩
    constructor
    · intro t ct A fuel r found
      obtain ⟨⟨_,_,pre⟩,halt⟩ := ReferenceDriver.sound found
      obtain ⟨_,tr,_⟩ := pre.labels
      exact sound (VisibleTerminalReference.Halt.ofRun ct tr halt) (VisibleTerminalReference.Halt.ofRun_accepted ct tr halt)
    · intro t v ct nf
      obtain ⟨k,z,pre,halt⟩ := frozen ct nf
      exact ⟨k,agrees.driver ct pre halt⟩
  · rintro ⟨sound,frozen⟩
    constructor
    · intro h ha
      obtain ⟨z,found⟩ := agrees.driver h.closed (h.accepted_iff.mp ha).steps ((ref_terminal_iff _ _).mpr h.stopped)
      exact sound h.closed _ _ z found
    · intro t v ct nf
      obtain ⟨_,_,found⟩ := frozen ct nf
      obtain ⟨⟨n,_,pre⟩,halt⟩ := ReferenceDriver.sound found
      exact ⟨n,_,pre,halt⟩

/-- Both source termination clauses can be checked on a single deterministic
    witness order when structural replay is available. Terminal observation
    across different histories remains a separate obligation. -/
theorem termination_iff (structureOnly : Structural o B I) :
    (VisibleTerminalReference.NormalHalts o ∧ VisibleTerminalReference.Frozen o) ↔
      (∀ {t}, t.Closed → ∀ A fuel r, ReferenceDriver.finish? o fuel (refInit A t) = some r →
        ∃ v, LampingResult t v) ∧
      (∀ {t v}, t.Closed → LampingResult t v → ∃ fuel r, ReferenceDriver.finish? o fuel (refInit allLAPP t) = some r) :=
  FiniteAgreement.normalization (necessary structureOnly)

end S8S10.PortOrigin.StructuralReferenceSchedules
