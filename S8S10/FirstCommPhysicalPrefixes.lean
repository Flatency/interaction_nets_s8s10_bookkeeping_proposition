import S8S10.FirstCommReadback

namespace S8S10.PortOrigin.FirstCommPhysicalPrefixes

open GroupedRequestMachine (Node init erase machine)
open GroupedReferenceProjection (Framed charge FanAgrees)
open SoleFanAncestry (separate)
open Schedule (Trace)

def NoMeeting (cs : List Charge) : Prop :=
  ∀ c ∈ cs, c.commit.bind Action.pairing = none

def NoComm (cs : List Charge) : Prop :=
  ∀ c ∈ cs, c.commit.bind Action.pairing ≠ some false

theorem lift_frames (closed : t.Closed) (actual : Trace (Fire machine) cs s target)
    (rep : graphOf g = s) (pre : Trace Framed ps (init A t) g) :
    ∃ h fs, graphOf h = target ∧ Trace Framed fs g h ∧ cs = fs.map charge := by
  induction actual generalizing g ps with
  | nil => exact ⟨g,[],rep,.nil,rfl⟩
  | cons edge _ ih =>
    obtain ⟨u,f,step,paid,cur⟩ := GroupedRepresentativeFrames.physical_frame_from closed pre (rep.symm ▸ edge)
    obtain ⟨h,fs,eq,run,order⟩ := ih cur (pre.append (.cons step .nil))
    exact ⟨h,f :: fs,eq,.cons step run,by simp [paid,order]⟩

theorem separate_of_charges {fs : List Frame} (off : NoMeeting (fs.map charge)) : separate fs.reverse = true := by
  simp only [separate,List.all_eq_true,List.mem_reverse,Option.isNone_iff_eq_none]
  intro f mem
  exact off _ (List.mem_map_of_mem (f := charge) mem)

private theorem noComm_of_charges {fs : List Frame} (off : NoComm (fs.map charge)) :
    BeforeFirstMeeting.noComm fs.reverse = true := by
  simp only [BeforeFirstMeeting.noComm,List.all_eq_true,List.mem_reverse,bne_iff_ne]
  intro f mem
  exact off _ (List.mem_map_of_mem (f := charge) mem)

private theorem nonmeeting (step : Framed g f h) (off : f.action.pairing.isNone = true) :
    FanAgrees o past f := by
  cases step with
  | @fire c u action site pair fired commit =>
    obtain ⟨i,j,ca,cb⟩ := site
    cases ca with
    | manager _ m => exact nomatch m
    | core a p =>
      cases cb with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨patch,choice,paid⟩ := Option.bind_eq_some_iff.mp fired
        cases paid
        obtain ⟨d,_,aux⟩ := Option.bind_eq_some_iff.mp choice
        obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp aux
        cases built
        cases Option.some.inj commit
        rintro (pos : a = .dupPos) (neg : b = .dupNeg)
        subst a
        subst b
        contradiction

theorem native (run : Trace Framed fs g h) (off : separate fs = true) (o : Oracle)
    (past : List Frame) :
    Trace (RefFire o) fs ⟨erase g,past⟩ ⟨erase h,fs.reverse ++ past⟩ := by
  apply GroupedReferenceProjection.reflect_frames run
  induction run generalizing past with
  | nil => trivial
  | cons edge _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp off
    exact ⟨nonmeeting edge one,ih rest _⟩

/-- Witness the actual native trace by choosing COMM exactly at its index
    and ANN at other fan meetings. Used only to establish reachability. -/
def replayOracle (commIndex : Nat) : Oracle := fun r _ _ => decide (r.past.length ≠ commIndex)

private theorem ann_along (run : Trace Framed fs g h) (off : BeforeFirstMeeting.noComm fs = true)
    (outside : ∀ d, past.length ≤ d → d < past.length + fs.length → d ≠ k) :
    GroupedReferenceProjection.Along (replayOracle k) past fs := by
  induction run generalizing past with
  | nil => trivial
  | @cons g f h fs _ edge _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp off
    simp only [List.length_cons] at outside
    constructor
    · by_cases noPair : f.action.pairing.isNone = true
      · exact nonmeeting edge noPair
      · intro _ _
        have ann : f.action.pairing = some true := by
          cases val : f.action.pairing with
          | none => simp [val] at noPair
          | some v => cases v <;> simp_all
        have ne : past.length ≠ k := outside _ (Nat.le_refl _) (by omega)
        simp [replayOracle,ann,ne]
    · apply ih rest
      intro d lo hi
      simp only [List.length_cons] at lo hi
      exact outside d (by omega) (by omega)

/-- Public observations of the actual representative of the quotient endpoint. -/
structure ReadSuffix (cs : List Charge) (target : Graph Node) (u h : Net Node)
    (past later : List Frame) : Prop where
  frames : Trace Framed later u h
  charges : cs = later.map charge
  endpoint : graphOf h = target
  fuel : ∀ k, FirstCommReadback.atFuel ⟨erase h,later.reverse ++ past⟩ k = GroupedKeyedObservation.atFuel target k
  read : ∀ v, RetainedRoot.physical target v ↔
    (IntervalRoot.reference FirstCommReadback.keyAt).denotes ⟨erase h,later.reverse ++ past⟩ v

/-- Without any fan meeting the native suffix is independent of the oracle. -/
structure Suffix (cs : List Charge) (target : Graph Node) (u h : Net Node)
    (past later : List Frame) : Prop extends ReadSuffix cs target u h past later where
  reference : ∀ o, Trace (RefFire o) later ⟨erase u,past⟩ ⟨erase h,later.reverse ++ past⟩

theorem from_representative_through_ann (closed : t.Closed) (pre : Trace Framed ps (init A t) g)
    (before : BeforeFirstMeeting.noComm ps.reverse = true) (edge : Framed g f u)
    (comm : f.action = actionOf .dupPos .dupNeg false)
    (post : Trace (Fire machine) cs (graphOf u) target) (after_ : NoComm cs) :
    ∃ h fs, ReadSuffix cs target u h (f :: ps.reverse) fs := by
  obtain ⟨h,fs,eq,path,paid⟩ := lift_frames closed post rfl (pre.append (.cons edge .nil))
  have off := noComm_of_charges (paid ▸ after_)
  exact ⟨h,fs,path,paid,eq,fun k => eq ▸ FirstCommReadback.finite_read_through_ann closed pre before edge comm path off k,
    fun v => eq ▸ FirstCommReadback.agreement_through_ann closed pre before edge comm path off v⟩

theorem from_representative (closed : t.Closed) (pre : Trace Framed ps (init A t) g)
    (before : BeforeFirstMeeting.noComm ps.reverse = true) (edge : Framed g f u)
    (comm : f.action = actionOf .dupPos .dupNeg false)
    (post : Trace (Fire machine) cs (graphOf u) target) (after_ : NoMeeting cs) :
    ∃ h fs, Suffix cs target u h (f :: ps.reverse) fs := by
  obtain ⟨h,fs,result⟩ := from_representative_through_ann closed pre before edge comm post
    (fun c mem => by simp [after_ c mem])
  have off := separate_of_charges (result.charges ▸ after_)
  exact ⟨h,fs,result,fun o => native result.frames (by simpa [separate] using off) o _⟩

private theorem lift_comm (closed : t.Closed)
    (pre : Trace (Fire machine) prefixCharges (graphOf (init A t)) atPair) (before : NoComm prefixCharges)
    (edge : Fire machine atPair c afterPair) (comm : c.commit = some (actionOf .dupPos .dupNeg false)) :
    ∃ g ps f u, graphOf g = atPair ∧ graphOf u = afterPair ∧
      Trace Framed ps (init A t) g ∧ prefixCharges = ps.map charge ∧ Framed g f u ∧ c = charge f ∧
      Trace (RefFire (replayOracle ps.length)) (ps ++ [f]) (refInit A t) ⟨erase u,f :: ps.reverse⟩ := by
  obtain ⟨g,ps,atG,prior,cost⟩ := lift_frames closed pre rfl .nil
  obtain ⟨u,f,meet,paid,atU⟩ := GroupedRepresentativeFrames.physical_frame_from closed prior (atG.symm ▸ edge)
  have onlyComm : f.action = actionOf .dupPos .dupNeg false := Option.some.inj (by simpa only [paid,charge] using comm)
  have noneBefore := noComm_of_charges (cost ▸ before)
  have ok : BeforeFirstMeeting.noComm ps = true := by simpa [BeforeFirstMeeting.noComm] using noneBefore
  have proof := GroupedReferenceProjection.reflect_frames prior
    (ann_along (past := []) (k := ps.length) prior ok (by intro d _ hi; exact Nat.ne_of_lt (by simpa using hi)))
  have initial : Trace (RefFire (replayOracle ps.length)) ps (refInit A t) ⟨erase g,ps.reverse⟩ := by
    simpa only [refInit,init,GroupedRequestMachine.erase_decorate,List.append_nil] using proof
  have legal : FanAgrees (replayOracle ps.length) ps.reverse f := by intro _ _; simp [onlyComm,actionOf,replayOracle]
  have last := GroupedReferenceProjection.reflect_step meet legal
  exact ⟨g,ps,f,u,atG,atU,prior,cost,meet,paid,initial.append (.cons last .nil)⟩

/-- The prefix and suffix are supplied on graph quotients. All labels outside
    the distinguished COMM may include arbitrary fan annihilations. A single
    oracle replays the complete schedule. -/
theorem from_quotient_through_ann (closed : t.Closed)
    (pre : Trace (Fire machine) prefixCharges (graphOf (init A t)) atPair) (before : NoComm prefixCharges)
    (edge : Fire machine atPair c afterPair) (comm : c.commit = some (actionOf .dupPos .dupNeg false))
    (post : Trace (Fire machine) suffixCharges afterPair target) (after_ : NoComm suffixCharges) :
    ∃ g ps f u h fs, graphOf g = atPair ∧ graphOf u = afterPair ∧
      Trace Framed ps (init A t) g ∧ prefixCharges = ps.map charge ∧ Framed g f u ∧ c = charge f ∧
      Trace (RefFire (replayOracle ps.length)) (ps ++ f :: fs) (refInit A t) ⟨erase h,fs.reverse ++ f :: ps.reverse⟩ ∧
      ReadSuffix suffixCharges target u h (f :: ps.reverse) fs := by
  obtain ⟨g,ps,f,u,atG,atU,prior,cost,meet,paid,start⟩ := lift_comm closed pre before edge comm
  obtain ⟨h,fs,result⟩ := from_representative_through_ann closed prior (noComm_of_charges (cost ▸ before))
    meet (Option.some.inj (by simpa only [paid,charge] using comm)) (atU.symm ▸ post) after_
  have onlyAnn : BeforeFirstMeeting.noComm fs = true := by
    simpa [BeforeFirstMeeting.noComm] using noComm_of_charges (result.charges ▸ after_)
  have suffixPath := GroupedReferenceProjection.reflect_frames result.frames
    (ann_along (past := f :: ps.reverse) (k := ps.length) result.frames onlyAnn
      (by intro d lo _; simp only [List.length_cons,List.length_reverse] at lo; omega))
  exact ⟨g,ps,f,u,h,fs,atG,atU,prior,cost,meet,paid,by simpa using start.append suffixPath,result⟩

/-- On a suffix without fan meetings any oracle can be substituted after COMM. -/
theorem from_quotient (closed : t.Closed)
    (pre : Trace (Fire machine) prefixCharges (graphOf (init A t)) atPair) (before : NoComm prefixCharges)
    (edge : Fire machine atPair c afterPair) (comm : c.commit = some (actionOf .dupPos .dupNeg false))
    (post : Trace (Fire machine) suffixCharges afterPair target) (after_ : NoMeeting suffixCharges) :
    ∃ g ps f u h fs, graphOf g = atPair ∧ graphOf u = afterPair ∧
      Trace Framed ps (init A t) g ∧ prefixCharges = ps.map charge ∧ Framed g f u ∧ c = charge f ∧
      Trace (RefFire (replayOracle ps.length)) (ps ++ [f]) (refInit A t) ⟨erase u,f :: ps.reverse⟩ ∧
      Suffix suffixCharges target u h (f :: ps.reverse) fs := by
  obtain ⟨g,ps,f,u,atG,atU,prior,cost,meet,paid,start⟩ := lift_comm closed pre before edge comm
  obtain ⟨h,fs,result⟩ := from_representative closed prior (noComm_of_charges (cost ▸ before))
    meet (Option.some.inj (by simpa only [paid,charge] using comm)) (atU.symm ▸ post) after_
  exact ⟨g,ps,f,u,h,fs,atG,atU,prior,cost,meet,paid,start,result⟩

end S8S10.PortOrigin.FirstCommPhysicalPrefixes
