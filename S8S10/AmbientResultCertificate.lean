import S8S10.FinitePublicCoverage

namespace S8S10.PortOrigin.AmbientResultCertificate

open FiniteSourceHistory (initial run)
open Schedule (Steps Terminal Trace MaximalRun)
open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (implementation)
open SourcePrefixReplay (Lookup)
open PublicPrefixReplay (Observers)

/-- Try the ordinary root first, then the retained histories of the enclosing
    lambdas and fans. Depth only limits the second read. -/
def readAt (r : RefState) (depth : Nat) : Option Term :=
  Readback.graphRoot? (graphOf r.net) <|>
    AmbientCopyObservation.atFuel (graphOf (FrontCopyReplay.decode r)) depth

theorem read_iff : (∃ depth, readAt r depth = some v) ↔ AmbientCopySpec.reference.denotes r v := by
  change _ ↔ RetainedRoot.atRoot (graphOf (GroupedRequestMachine.erase (FrontCopyReplay.decode r))) _ v
  rw [show GroupedRequestMachine.erase (FrontCopyReplay.decode r) = r.net from GroupedRequestMachine.erase_decorate ..]
  cases root : Readback.graphRoot? (graphOf r.net) with
  | none => simp [readAt,RetainedRoot.atRoot,root,AmbientCopyObservation.observation]
  | some x => simp [readAt,RetainedRoot.atRoot,root]

/-- The supplied script contracts redexes in the source. A successful check
    returns the term read from the actual native terminal, after comparing it
    with the marked result of the script. -/
def verify (r : RefState) (depth : Nat) (moves : List Source.Addr) : Option Term := do
  guard (ReferenceCertificate.stopped r.net)
  let t ← r.source?
  let w ← readAt r depth
  let u ← run (initial t) moves
  guard (u.erase == w && w.normal)
  return w

theorem verify_iff (src : r.source? = some t) :
    verify r depth moves = some v ↔
      ReferenceCertificate.stopped r.net = true ∧ readAt r depth = some v ∧
        ∃ u, run (initial t) moves = some u ∧ u.erase = v ∧ v.normal = true := by
  cases stop : ReferenceCertificate.stopped r.net <;> cases read : readAt r depth <;>
    cases legal : run (initial t) moves <;> simp [verify,src,stop,read,legal,guard,failure]
  rename_i actual u
  by_cases eq : actual = v <;> by_cases same : u.erase = actual <;> by_cases norm : actual.normal = true <;> simp_all

theorem verify_of_read (ct : t.Closed) (reach : Steps (RefStep o) k (refInit A t) r)
    (halt : Terminal (RefStep o) r) (read : readAt r depth = some v)
    (legal : run (initial t) moves = some u) (erase : u.erase = v) (norm : v.normal = true) :
    verify r depth moves = some v :=
  (verify_iff (RefState.source_of_steps ct reach)).mpr ⟨(ReferenceCertificate.stopped_iff o r).mpr halt,read,u,legal,erase,norm⟩

theorem exists_verify_iff (ct : t.Closed) (reach : Steps (RefStep o) k (refInit A t) r) :
    (∃ depth moves, verify r depth moves = some v) ↔
      Terminal (RefStep o) r ∧ AmbientCopySpec.reference.denotes r v ∧ t.NormalFormOf v := by
  have src := RefState.source_of_steps ct reach
  constructor
  · rintro ⟨depth,moves,h⟩
    obtain ⟨done_,read,u,path,erase,norm⟩ := (verify_iff src).mp h
    have beta := (FiniteSourceHistory.reach_of_run path).erase
    rw [FiniteSourceHistory.initial_erase,erase] at beta
    exact ⟨(ReferenceCertificate.stopped_iff o r).mp done_,read_iff.mp ⟨depth,read⟩,beta,norm⟩
  · rintro ⟨halt,read,beta,norm⟩
    obtain ⟨depth,hit⟩ := read_iff.mpr read
    obtain ⟨u,path,erase⟩ := FiniteSourceHistory.lift_reduces (initial t)
      (by simpa only [FiniteSourceHistory.initial_erase] using beta)
    obtain ⟨moves,legal⟩ := path.exists_run
    exact ⟨depth,moves,(verify_iff src).mpr ⟨(ReferenceCertificate.stopped_iff o r).mpr halt,hit,u,legal,erase,norm⟩⟩

/-- One completed input can be certified without postulating a total source
    oracle on other programs. A coverage certificate checks *all* schedules;
    the output certificate follows just one driver, then a source beta script. -/
def certify (q : Lookup) (v : Observers) (src native depth : Nat) (moves : List Source.Addr)
    (A : Placement) (t : Term) : Option Term := do
  guard (FinitePublicCoverage.audit q v src native A t)
  let r ← ReferenceDriver.finish? compareRequests native (refInit A t)
  verify r depth moves

theorem exists_certify_iff (sound : SourceWindowExtension.Sound q) (ct : t.Closed) :
    (∃ src depth moves, certify q v src native depth moves A t = some w) ↔
      SourceWindowExtension.Covers q v A t ∧ ∃ r,
        ReferenceDriver.finish? compareRequests native (refInit A t) = some r ∧
        AmbientCopySpec.reference.denotes r w ∧ t.NormalFormOf w := by
  constructor
  · rintro ⟨src,depth,moves,hit⟩
    cases checked : FinitePublicCoverage.audit q v src native A t with
    | false => simp [certify,checked,guard,failure] at hit
    | true =>
      obtain ⟨_,cover⟩ := FinitePublicCoverage.audit_sound sound ct checked
      obtain ⟨r,done_,accepted⟩ := Option.bind_eq_some_iff.mp (by simpa [certify,checked,guard] using hit)
      obtain ⟨⟨_,_,path⟩,_⟩ := ReferenceDriver.sound done_
      exact ⟨cover,r,done_,((exists_verify_iff ct path).mp ⟨depth,moves,accepted⟩).2⟩
  · rintro ⟨cover,r,done_,reads,nf⟩
    obtain ⟨src,checked⟩ := (FinitePublicCoverage.exists_audit_iff (n := native) sound ct).mpr ⟨by simp [done_],cover⟩
    obtain ⟨⟨_,_,path⟩,stop⟩ := ReferenceDriver.sound done_
    obtain ⟨depth,moves,accepted⟩ := (exists_verify_iff ct path).mpr ⟨stop,reads,nf⟩
    exact ⟨src,depth,moves,by simp [certify,checked,guard,done_,accepted]⟩

def Certified (q : Lookup) (v : Observers) (native : Nat) (A : Placement) (t w : Term) : Prop :=
  ∃ src depth moves, certify q v src native depth moves A t = some w

/-- At a certified input the source value is delivered on all maximal
    physical schedules. Work agrees with the length of *each* completed
    public reference run, including schedules different from the driver. -/
theorem all_schedules (sound : SourceWindowExtension.Sound q) (ct : t.Closed)
    (cert : Certified q v n A t w) :
    t.NormalFormOf w ∧
    (∃ k h, Steps (RunStep implementation) k (start implementation A t ct) h ∧ Terminal (RunStep implementation) h ∧
      AmbientCopySpec.physical h.val w ∧ ∀ out, MaximalRun (RunStep implementation) (start implementation A t ct) out →
        out = some (k,h)) ∧
    ∀ rem j r cs h, Steps (RefStep (SourceWindowExtension.reference q v rem)) j (refInit A t) r →
      Terminal (RefStep (SourceWindowExtension.reference q v rem)) r →
      Trace (LiveFire implementation) cs (start implementation A t ct) h → Terminal (RunStep implementation) h →
      Cost.work (managerCount (implementation.initial A t)) cs = j := by
  obtain ⟨cover,r,done_,obs,nf⟩ := (exists_certify_iff sound ct).mp cert
  obtain ⟨⟨_,_,native⟩,halt⟩ := ReferenceDriver.sound done_
  refine ⟨nf,schedules_of_reference (FrontCopyObserverSpec.refinement AmbientCopySpec.agreement) ct native halt obs,?_⟩
  intro rem j s cs h path stop schedule last
  exact FrontCopyFanRefinement.work_eq_reference ct ((FinitePublicCoverage.steps_iff sound ct cover rem).mpr path)
    ((ref_terminal_iff compareRequests s).mpr ((ref_terminal_iff _ s).mp stop)) schedule last

/-- With pointwise source coverage on all finite native horizons, the
    two remaining universal obligations are precisely existence of finite
    joint certificates on halted inputs and on normalizable frozen inputs. -/
theorem meets_iff_certificates (sound : SourceWindowExtension.Sound q) (v : Observers) (rem : Paired)
    (horizons : ∀ {t}, t.Closed → ∀ A h, ∃ m, FinitePublicCoverage.auditPrefix q v m h A t = true) :
    let paired := NestedSpreadSpec.extendUsing (DynamicBinderSpec.query v.ann v.comm)
      (FanBindingSearch.extend (ForkChildReference.extend (ForkOperandReplay.extend (SourceWindowExtension.extend q rem))))
    MeetsSpec (ForkChainSpec.PairedAt (NestedProjectionSpec.extend paired)) (SourceWindowExtension.reference q v rem)
      implementation FrontCopyFanRefinement.interpretation AmbientCopySpec.physical
      (fun _ u => u) AmbientCopySpec.reference ↔
    (∀ {t A n r}, t.Closed → ReferenceDriver.finish? compareRequests n (refInit A t) = some r →
      ∃ w, Certified q v n A t w) ∧
    (∀ {t w}, t.Closed → t.NormalFormOf w → ∃ n, Certified q v n allLAPP t w) := by
  dsimp only
  have cover {t : Term} (ct : t.Closed) (A : Placement) : SourceWindowExtension.Covers q v A t :=
    (FinitePublicCoverage.covers_iff_horizons sound ct).mpr (horizons ct A)
  constructor
  · intro met
    constructor
    · intro t A n r ct done_
      obtain ⟨⟨_,_,pre⟩,stop⟩ := ReferenceDriver.sound done_
      have pub := (FinitePublicCoverage.steps_iff sound ct (cover ct A) rem).mp pre
      obtain ⟨w,obs,nf⟩ := met.1.sound ct pub
        ((ref_terminal_iff _ r).mpr ((ref_terminal_iff compareRequests r).mp stop))
      exact ⟨w,(exists_certify_iff sound ct).mpr ⟨cover ct A,r,done_,obs,nf⟩⟩
    · intro t w ct nf
      obtain ⟨k,r,path,stop,obs⟩ := met.1.frozenComplete ct nf
      have c : SourceWindowExtension.Covers q v allLAPP t := cover ct allLAPP
      have tr := (FinitePublicCoverage.steps_iff sound ct c rem).mpr path
      have halt := (ref_terminal_iff compareRequests r).mpr ((ref_terminal_iff _ r).mp stop)
      let sim := FrontCopyObserverSpec.refinement AmbientCopySpec.agreement
      obtain ⟨u,done_,_,reads⟩ := sim.drive_of_halt FrontCopyMachine.commit_visible
        (sim.initial allLAPP t ct) tr halt
      exact ⟨k,(exists_certify_iff sound ct).mpr ⟨c,u,done_,(reads w).mp obs,nf⟩⟩
  · rintro ⟨on_halt,frozen⟩
    apply (FinitePublicCoverage.meets_of_horizons sound v rem horizons).mpr
    constructor
    · intro A t k r ct _ _ _ _ _ _ done_
      obtain ⟨w,yes⟩ := on_halt ct done_
      obtain ⟨_,u,same,read,nf⟩ := (exists_certify_iff sound ct).mp yes
      cases same.symm.trans done_
      exact ⟨w,read,(Term.churchRosser ..).mpr ⟨w,nf.1,.refl _⟩⟩
    · intro t ct _ _ ⟨w,nf⟩ _ _ _ _
      obtain ⟨n,yes⟩ := frozen ct nf
      obtain ⟨_,r,done_,_⟩ := (exists_certify_iff sound ct).mp yes
      exact (FrontCopyFanRefinement.halt_iff_bounded_copies ct allLAPP).mp ⟨n,r,done_⟩

end S8S10.PortOrigin.AmbientResultCertificate
