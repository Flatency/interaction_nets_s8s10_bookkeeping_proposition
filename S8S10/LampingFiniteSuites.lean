import S8S10.FiniteReferenceSites

namespace S8S10.PortOrigin.LampingFiniteSuites

open FiniteBooleanConstraints (Satisfies table)
open FiniteReferenceSites (Site Assignment oracle)
open Schedule (Steps Trace Terminal)
open LampingReferenceTraces (AnyFire Accepts Forbidden Safe Complete Respects)
open LampingProjection (LampingResult)
open TraceSourceJoin (contacts)
open SourceHistoryJoin (Contact)

def site (c : Contact) : Site := (c.state,c.positive,c.negative)

/-- Optional independent requirements on individual answers and on pairs
    of raw queries. For instance, matching producer trees can require the
    same answer across schedules. Neither predicate takes a BK machine. -/
abbrev Admission := Site → Bool → Prop
abbrev Identification := Site → Site → Prop

def Obeys (allow : Admission) (f : Assignment) : Prop :=
  ∀ {t A k r p n}, t.Closed → Steps (RefStep (oracle f)) k (refInit A t) r →
    HistoryOracle.LiveFan r p n → allow (r,p,n) (f (r,p,n))

def Identifies (same : Identification) (f : Assignment) : Prop :=
  ∀ x y, same x y → f x = f y

def Within (obs : ReferenceObservation) (t v : Term) (n : Nat) (f : Assignment) : Prop :=
  ∃ k r, k ≤ n ∧ Steps (RefStep (oracle f)) k (refInit allLAPP t) r ∧
    Terminal (RefStep (oracle f)) r ∧ obs.denotes r v

/-- Each constructor is a single obligation in a finite suite. For a
    requested normal result the allowance in structural steps is fixed
    per source input before selecting either the suite or its table. -/
inductive Test (obs : ReferenceObservation) (same : Identification) : Type where
  | reject (cs : List Contact) (bad : Forbidden obs cs)
  | live {A t fs r p n} (ct : t.Closed) (path : Trace AnyFire fs (refInit A t) r)
      (enabled : HistoryOracle.LiveFan r p n)
  | identify (x y : Site) (equal : same x y)
  | result {t v : Term} (ct : t.Closed) (normal : LampingResult t v)

def holds (allow : Admission) (fuel : Term → Nat) : Test obs same → Assignment → Prop
  | .reject cs _,f => ¬ Accepts (oracle f) cs
  | .live (fs := fs) (r := r) (p := p) (n := n) ..,f =>
    Accepts (oracle f) (contacts [] fs) → allow (r,p,n) (f (r,p,n))
  | .identify x y _,f => f x = f y
  | .result (t := t) (v := v) ..,f => Within obs t v (fuel t) f

private theorem accepts_transfer (agrees : ∀ q ∈ cs.map site, f q = h q)
    (ok : Accepts (oracle f) cs) : Accepts (oracle h) cs := by
  intro c mem
  exact (agrees (site c) (List.mem_map_of_mem mem)).symm.trans (ok c mem)

private theorem support (allow : Admission) (fuel : Term → Nat) (test : Test obs same) :
    ∃ xs : List Site, ∀ f h, (∀ q ∈ xs, f q = h q) → holds allow fuel test f → holds allow fuel test h := by
  cases test with
  | reject cs bad =>
    exact ⟨cs.map site,fun _ _ eq no accepted => no (accepts_transfer (fun q mem => (eq q mem).symm) accepted)⟩
  | @live A t fs r p n ct path enabled =>
    refine ⟨(r,p,n) :: (contacts [] fs).map site,fun f h eq ok accepted => ?_⟩
    exact eq _ List.mem_cons_self ▸ ok (accepts_transfer (fun q mem => (eq q (List.mem_cons_of_mem _ mem)).symm) accepted)
  | identify x y same =>
    exact ⟨[x,y],fun f h eq yes => (eq x List.mem_cons_self).symm.trans (yes.trans (eq y (by simp)))⟩
  | @result t v ct normal =>
    refine ⟨FiniteReferenceSites.sites (fuel t) (refInit allLAPP t),?_⟩
    rintro f h agree ⟨k,r,le,path,stop,read⟩
    exact ⟨k,r,le,FiniteReferenceSites.transport path le agree,(ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp stop),read⟩

theorem all_iff (allow : Admission) (fuel : Term → Nat) (f : Assignment) :
    (∀ test : Test obs same, holds allow fuel test f) ↔
    Obeys allow f ∧ Identifies same f ∧ Safe obs (oracle f) ∧
    ∀ {t v}, t.Closed → LampingResult t v → Within obs t v (fuel t) f := by
  constructor
  · intro all
    refine ⟨?_,fun x y h => all (.identify x y h),fun cs bad => all (.reject cs bad),fun ct nf => all (.result ct nf)⟩
    intro t A k r p n ct pre live
    obtain ⟨fs,tr,_⟩ := pre.labels
    have raw := LampingReferenceTraces.forget tr
    exact all (.live ct raw live) ((LampingReferenceTraces.replay_iff raw).mp tr)
  · rintro ⟨obeys,ids,safe,completes⟩ test
    cases test with
    | reject cs bad => exact safe cs bad
    | live ct raw live => exact fun ok => obeys ct ((LampingReferenceTraces.replay_iff raw).mpr ok).steps live
    | identify x y eq => exact ids x y eq
    | result ct nf => exact completes ct nf

private theorem choose_fuel (complete : Complete obs (oracle f)) :
    ∃ fuel : Term → Nat, ∀ {t v}, t.Closed → LampingResult t v → Within obs t v (fuel t) f := by
  classical
  have bounded (t : Term) : ∃ n, ∀ v, t.Closed → LampingResult t v → Within obs t v n f := by
    by_cases has : t.Closed ∧ ∃ v, LampingResult t v
    · obtain ⟨ct,v,nf⟩ := has
      obtain ⟨n,r,path,halt,read⟩ := LampingReferenceTraces.returning_iff.mp (complete ct nf)
      refine ⟨n,fun w _ other => ?_⟩
      have same := ((LampingProjection.lampingResult_iff ct).mp nf).unique ((LampingProjection.lampingResult_iff ct).mp other)
      exact ⟨n,r,Nat.le_refl _,path,halt,same ▸ read⟩
    · exact ⟨0,fun v ct nf => False.elim (has ⟨ct,v,nf⟩)⟩
  exact ⟨fun t => (bounded t).choose,fun {t v} ct nf => (bounded t).choose_spec v ct nf⟩

/-- The fixed observation, admissions and cross-schedule identifications
    admit one reference assignment exactly when a single per-input budget
    suffices for every finite suite, each using one finite joint table.
    No a priori cost bound or decision procedure for observations is required. -/
theorem exists_iff (obs : ReferenceObservation) (allow : Admission) (same : Identification) :
    (∃ f, Obeys allow f ∧ Identifies same f ∧ Safe obs (oracle f) ∧ Complete obs (oracle f)) ↔
    ∃ fuel : Term → Nat, ∀ suite : List (Test obs same), ∃ yes : List Site,
      Satisfies (holds allow fuel) suite (table yes) := by
  constructor
  · rintro ⟨f,obeys,ids,safe,complete⟩
    obtain ⟨fuel,bounded⟩ := choose_fuel complete
    exact ⟨fuel,(FiniteBooleanConstraints.compact_tables FiniteReferenceSites.batches _ (support allow fuel)).mp
      ⟨f,(all_iff ..).mpr ⟨obeys,ids,safe,bounded⟩⟩⟩
  · rintro ⟨fuel,finite⟩
    obtain ⟨f,all⟩ := (FiniteBooleanConstraints.compact_tables FiniteReferenceSites.batches _ (support allow fuel)).mpr finite
    obtain ⟨obeys,ids,safe,bounded⟩ := (all_iff ..).mp all
    refine ⟨f,obeys,ids,safe,fun ct nf => LampingReferenceTraces.returning_iff.mpr ?_⟩
    obtain ⟨n,r,_,path,stop,read⟩ := bounded ct nf
    exact ⟨n,r,path,stop,read⟩

def paired (meaning : Paired) : Admission := fun (r,p,n) d => (d = true ↔ meaning r p n)

/-- The reference layer of the public BK statement. The observer and
    source predicate are common to all suites, independent of a candidate. -/
theorem reference_iff (meaning : Paired) (obs : ReferenceObservation) (same : Identification) :
    (∃ f, Identifies same f ∧ ReferenceAdequate meaning (oracle f) obs ∧ Respects (oracle f)) ↔
    ∃ fuel : Term → Nat, ∀ suite : List (Test obs same), ∃ yes : List Site,
      Satisfies (holds (paired meaning) fuel) suite (table yes) := by
  rw [← exists_iff]
  constructor
  · rintro ⟨f,ids,adequate,respects⟩
    obtain ⟨answers,safe,complete⟩ := (LampingReferenceTraces.adequate_iff ..).mp ⟨adequate,respects⟩
    exact ⟨f,answers,ids,safe,complete⟩
  · rintro ⟨f,answers,ids,safe,complete⟩
    exact ⟨f,ids,(LampingReferenceTraces.adequate_iff ..).mpr ⟨answers,safe,complete⟩⟩

private theorem factor (key : Site → K) (ids : Identifies (fun x y => key x = key y) f) :
    ∃ choose : K → Bool, ∀ x, choose (key x) = f x := by
  classical
  let choose (k : K) := if hit : ∃ x, key x = k then f hit.choose else false
  refine ⟨choose,fun x => ?_⟩
  have hit : ∃ y, key y = key x := ⟨x,rfl⟩
  simp only [choose,dif_pos hit]
  exact ids hit.choose x hit.choose_spec

/-- Both the mathematical answer and each finite witness can use only
    the declared key. The key type need not have decidable equality or
    admit an enumeration. Hardware locality and charging remain separate. -/
theorem keyed_reference_iff (meaning : Paired) (obs : ReferenceObservation) (key : Site → K) :
    (∃ choose : K → Bool, let o := oracle (fun s => choose (key s))
      ReferenceAdequate meaning o obs ∧ Respects o) ↔
    ∃ fuel : Term → Nat, ∀ suite : List (Test obs (fun x y => key x = key y)),
      ∃ yes : List K, Satisfies (holds (paired meaning) fuel) suite (fun s => table yes (key s)) := by
  classical
  constructor
  · rintro ⟨choose,h⟩
    let f (s : Site) := choose (key s)
    obtain ⟨answers,safe,complete⟩ := (LampingReferenceTraces.adequate_iff meaning (oracle f) obs).mp h
    obtain ⟨fuel,bounded⟩ := choose_fuel complete
    have all := (all_iff (obs := obs) (same := fun x y => key x = key y) (paired meaning) fuel f).mpr
      ⟨answers,fun _ _ eq => congrArg choose eq,safe,bounded⟩
    refine ⟨fuel,fun suite => ?_⟩
    let xs := suite.flatMap fun t => (support (paired meaning) fuel t).choose
    let yes := (xs.map key).filter choose
    refine ⟨yes,fun test mem => (support (paired meaning) fuel test).choose_spec f _ (fun q inTest => ?_) (all test)⟩
    have inside : q ∈ xs := List.mem_flatMap.mpr ⟨test,mem,inTest⟩
    have shown : key q ∈ xs.map key := List.mem_map_of_mem inside
    simp [yes,table,List.mem_filter,shown,f]
  · rintro ⟨fuel,finite⟩
    have finite' (suite : List (Test obs (fun x y => key x = key y))) :
        ∃ f, Satisfies (holds (paired meaning) fuel) suite f := by
      obtain ⟨yes,h⟩ := finite suite
      exact ⟨fun s => table yes (key s),h⟩
    obtain ⟨f,all⟩ := (FiniteBooleanConstraints.compact FiniteReferenceSites.batches _ (support (paired meaning) fuel)).mpr finite'
    obtain ⟨answers,ids,safe,bounded⟩ := (all_iff ..).mp all
    obtain ⟨choose,eq⟩ := factor key ids
    have complete : Complete obs (oracle f) := by
      intro t v ct nf
      obtain ⟨n,r,_,path,stop,read⟩ := bounded ct nf
      exact LampingReferenceTraces.returning_iff.mpr ⟨n,r,path,stop,read⟩
    refine ⟨choose,?_⟩
    change ReferenceAdequate meaning (oracle (fun s => choose (key s))) obs ∧ Respects _
    rw [funext eq]
    exact (LampingReferenceTraces.adequate_iff ..).mpr ⟨answers,safe,complete⟩

abbrev ProducerPair := Option SocketCausality.Tree × Option SocketCausality.Tree

def producers : Site → ProducerPair := fun (r,p,n) =>
  (SocketCausality.atNode r p .dupPos,SocketCausality.atNode r n .dupNeg)

/-- A finite whole-net witness under a producer policy determines every
    maximal result on the same placement. The observer can inspect history:
    results agree by source adequacy, without identifying the raw histories. -/
theorem maximal_read (ct : t.Closed) (choose : ProducerPolicySchedules.Policy)
    (adequate : ReferenceAdequate meaning (ProducerPolicySchedules.oracle choose) obs)
    (path : Steps (RefStep (ProducerPolicySchedules.oracle choose)) k (refInit A t) z)
    (stop : Terminal (RefStep (ProducerPolicySchedules.oracle choose)) z) :
    ∃ v, LampingResult t v ∧ ∀ {out},
      Schedule.MaximalRun (RefStep (ProducerPolicySchedules.oracle choose)) (refInit A t) out →
      ∃ r, out = some (k,r) ∧ ∀ w, obs.denotes r w ↔ w = v := by
  obtain ⟨v,_,nf⟩ := adequate.sound ct path stop
  refine ⟨v,(LampingProjection.lampingResult_iff ct).mpr nf,fun {out} run => ?_⟩
  obtain ⟨r,rfl,_,_⟩ := ProducerPolicySchedules.all_schedules ct path stop run
  cases run with
  | finite pre halt =>
    obtain ⟨w,read,normal⟩ := adequate.sound ct pre halt
    cases normal.unique nf
    exact ⟨_,rfl,fun u => ⟨fun h => obs.unique h read,fun eq => eq ▸ read⟩⟩

def AllFrozen (choose : ProducerPolicySchedules.Policy) (obs : ReferenceObservation) : Prop :=
  ∀ {t v}, t.Closed → LampingResult t v → ∃ k, ∀ {out},
    Schedule.MaximalRun (RefStep (ProducerPolicySchedules.oracle choose)) (refInit allLAPP t) out →
    ∃ r, out = some (k,r) ∧ ∀ w, obs.denotes r w ↔ w = v

/-- Producer-keyed finite consistency yields strong conservative
    normalization on every schedule, with all structural work counted. -/
theorem producer_reference_iff (meaning : Paired) (obs : ReferenceObservation) :
    (∃ choose : ProducerPolicySchedules.Policy,
      ReferenceAdequate meaning (ProducerPolicySchedules.oracle choose) obs ∧
      Respects (ProducerPolicySchedules.oracle choose) ∧ AllFrozen choose obs) ↔
    ∃ fuel : Term → Nat, ∀ suite : List (Test obs (fun x y => producers x = producers y)),
      ∃ yes : List ProducerPair, Satisfies (holds (paired meaning) fuel) suite (fun s => table yes (producers s)) := by
  rw [← keyed_reference_iff]
  constructor
  · rintro ⟨choose,adequate,respects,_⟩
    exact ⟨fun (p,n) => choose p n,adequate,respects⟩
  · rintro ⟨f,adequate,respects⟩
    let choose : ProducerPolicySchedules.Policy := fun p n => f (p,n)
    refine ⟨choose,adequate,respects,fun {t v} ct result => ?_⟩
    have nf := (LampingProjection.lampingResult_iff ct).mp result
    obtain ⟨k,r,path,stop,_⟩ := adequate.frozenComplete ct nf
    obtain ⟨w,answer,all⟩ := maximal_read ct choose adequate path stop
    cases ((LampingProjection.lampingResult_iff ct).mp answer).unique nf
    exact ⟨k,all⟩

end S8S10.PortOrigin.LampingFiniteSuites
