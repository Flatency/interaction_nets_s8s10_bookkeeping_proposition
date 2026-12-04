import S8S10.LampingFiniteSuites
import S8S10.IdentitySpineComposition
import S8S10.MixedUnreadable

namespace S8S10.PortOrigin.LampingFiniteSuiteExamples

open Schedule (Steps Trace Terminal)
open LampingReferenceTraces (Forbidden)
open LampingFiniteSuites (Test holds Within)
open FiniteReferenceSites (Assignment oracle)
open TraceSourceJoin (contacts)

private theorem recorded (pre : Steps (RefStep o) n (refInit A t) r) :
    Trace (RefFire o) r.past.reverse (refInit A t) r := by
  obtain ⟨fs,tr,_⟩ := pre.labels
  have hist := FixedReference.past_of_trace tr
  simpa [hist,refInit] using tr

namespace DivergingArgument
open LampingReadingObstructions.EmptyDiagonal (source closed reached contact live no_nf)

private abbrev ann : Oracle := fun _ _ _ => true
private abbrev fan : PortOrigin.Trace.Move := ⟨12,9,.dupPos,.dupNeg⟩
private abbrev lastBeta : PortOrigin.Trace.Move := ⟨11,8,.lam,.app⟩
private def afterFan := NativeCoverageTree.next ann contact fan
private def last := NativeCoverageTree.next ann afterFan lastBeta

/-- A whole-net terminal of the six-step run contributes exactly one
    negative literal, independently of the choice of root observer. -/
theorem singleton (obs : ReferenceObservation) :
    Forbidden obs [⟨contact,12,9,true⟩] := by
  have head := recorded (reached ann)
  have one := NativeCoverageTree.next_fire (o := ann) (m := fan) ((First.mem_moves ..).mpr live)
  have two := NativeCoverageTree.next_fire (o := ann) (r := afterFan) (m := lastBeta) (by decide +kernel)
  have path := head.append (.cons one (.cons two .nil))
  have stop : Terminal (RefStep ann) last := by
    apply ReferenceDriver.next_none.mp
    have h : First.moves last.net = [] := by decide +kernel
    simp [ReferenceDriver.next,h]
  have bad : ¬ LampingReferenceTraces.CorrectRoot obs source last := fun ⟨v,_,nf⟩ =>
    no_nf v ((LampingProjection.lampingResult_iff closed).mp nf)
  exact Forbidden.terminal closed (LampingReferenceTraces.forget path) ((ref_terminal_iff ..).mp stop) bad

theorem rejects_ann (obs : ReferenceObservation) (allow : LampingFiniteSuites.Admission)
    (same : LampingFiniteSuites.Identification) (fuel : Term → Nat) (f : Assignment) :
    holds allow fuel (.reject _ (singleton obs) : Test obs same) f ↔ f (contact,12,9) = false := by
  change (¬ ∀ c : SourceHistoryJoin.Contact, c ∈ [⟨contact,12,9,true⟩] → oracle f c.state c.positive c.negative = c.answer) ↔ _
  simp [oracle]

end DivergingArgument

private theorem no_contacts (off : ∀ f ∈ fs, f.action.pairing = none) : contacts past fs = [] := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih => simp [contacts,off f List.mem_cons_self,ih (fun g h => off g (List.mem_cons_of_mem _ h))]

/-- An empty negative clause is a failure of this particular reader on
    an input with a source NF, independent of all fan choices. -/
theorem bare_empty : Forbidden bareReferenceObservation [] := by
  have failure := MixedUnreadable.complete (fun _ _ _ => false)
  have path := recorded failure.run
  have none := no_contacts (past := []) (fs := MixedUnreadable.finish.past.reverse)
    (fun f h => failure.noFans f (List.mem_reverse.mp h))
  rw [← none]
  exact .terminal MixedUnreadable.closed (LampingReferenceTraces.forget path)
    ((ref_terminal_iff ..).mp failure.terminal) (fun ⟨v,h,_⟩ => failure.noRead v h)

/-- Any fan-free terminal certificate determines the exact threshold of a
    bounded positive obligation for the ordinary reader. -/
theorem fan_free_budget (ct : t.Closed)
    (cert : IdentityOperandTransport.FanFreeResult (graphOf (compileRoot allLAPP t)) v n)
    (f : Assignment) : Within bareReferenceObservation t v k f ↔ n ≤ k := by
  have wf := compileRoot_wellFormed allLAPP t ct
  constructor
  · rintro ⟨m,z,bound,pre,stop,_⟩
    obtain ⟨_,_,eq,_,_,_⟩ := cert.maximal (r := refInit allLAPP t) wf (.finite pre stop)
    exact (Prod.mk.inj (Option.some.inj eq)).1 ▸ bound
  · intro bound
    obtain ⟨fs,z,path,stop,off,count,read⟩ := cert.realize (r := refInit allLAPP t) wf
    have raw := LampingReferenceTraces.forget path
    have accepts : LampingReferenceTraces.Accepts (oracle f) (contacts [] fs) := by
      rw [no_contacts off]; intro _ h; cases h
    exact ⟨_,z,count ▸ bound,((LampingReferenceTraces.replay_iff raw).mpr accepts).steps,
      (ref_terminal_iff ..).mpr ((ref_terminal_iff ..).mp stop),read⟩

/-- Even the search which branches over both possible answers never asks
    a fan question on these inputs, at any finite horizon. -/
theorem fan_free_sites (ct : t.Closed)
    (cert : IdentityOperandTransport.FanFreeResult (graphOf (compileRoot A t)) v n) :
    FiniteReferenceSites.sites k (refInit A t) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨s,p,q⟩ mem
  obtain ⟨o,_,_,pre,live⟩ := FiniteReferenceSites.mem_sites_iff_oracle.mp mem
  obtain ⟨_,tr,_⟩ := pre.labels
  exact (cert.no_exposed (compileRoot_wellFormed A t ct) tr).2 p q live

open IdentitySpineDriver (spine)
open ErasingIdentityPrefix (source)
open FrozenDiscardIdentity (cost)
open ReferenceExamples (idTerm)

/-- The wrapped discard normalizes even for a divergent closed operand.
    No fan literal is needed; the budget still pays for every garbage step. -/
theorem discard_budget (ct : t.Closed) (k : Nat) (f : Assignment) :
    LampingProjection.LampingResult (spine k (source t)) idTerm ∧
    (∀ h, FiniteReferenceSites.sites h (refInit allLAPP (spine k (source t))) = []) ∧
    (Within bareReferenceObservation (spine k (source t)) idTerm budget f ↔ 2*k + cost t ≤ budget) := by
  have base := ErasingIdentityPrefix.closed ct
  have closed := IdentitySpineDriver.closed base k
  have nf : (source t).NormalFormOf idTerm := ⟨.step (.contract _ _) (.refl _),rfl⟩
  have cert := IdentitySpineComposition.prepend base k allLAPP
    ((IdentitySpineComposition.frozen k).1.symm ▸ IdentitySpineSeeds.discard ct)
  rw [(IdentitySpineComposition.frozen k).2] at cert
  exact ⟨(LampingProjection.lampingResult_iff closed).mpr ((IdentitySpineComposition.source_nf k).mpr nf),
    fun _ => fan_free_sites closed cert,fan_free_budget closed cert f⟩

open LampingFiniteSuites (Identification paired)
open FiniteBooleanConstraints (Satisfies table)

def Certified (t v : Term) : Prop :=
  ∃ n, IdentityOperandTransport.FanFreeResult (graphOf (compileRoot allLAPP t)) v n

/-- The only readback compatibility used to discharge a result is at a
    reachable, stopped conservative state which has an ordinary reading. -/
def ExtendsOrdinary (obs : ReferenceObservation) : Prop :=
  ∀ {t o k r v}, t.Closed → Steps (RefStep o) k (refInit allLAPP t) r →
    Terminal (RefStep o) r → ReadsRoot r.net v → obs.denotes r v

def Required : Test obs same → Prop
  | .result (t := t) (v := v) .. => ¬ Certified t v
  | _ => True

theorem normal_certified (ct : t.Closed) (normal : t.normal = true) : Certified t t := by
  obtain ⟨n,_,cert⟩ := IdentitySpineSeeds.normal ct normal allLAPP
  exact ⟨n,cert⟩

theorem discard_certified (ct : t.Closed) (k : Nat) : Certified (spine k (source t)) idTerm :=
  ⟨_,IdentitySpineComposition.prepend (ErasingIdentityPrefix.closed ct) k allLAPP
    ((IdentitySpineComposition.frozen k).1.symm ▸ IdentitySpineSeeds.discard ct)⟩

private theorem certificate_budget (ordinary : ExtendsOrdinary obs) :
    ∃ b : Term → Nat, ∀ {t v}, t.Closed → LampingProjection.LampingResult t v → Certified t v →
      ∀ f, Within obs t v (b t) f := by
  classical
  have atTerm (t : Term) : ∃ b, ∀ v, t.Closed → LampingProjection.LampingResult t v → Certified t v →
      ∀ f, Within obs t v b f := by
    by_cases has : t.Closed ∧ ∃ v, LampingProjection.LampingResult t v ∧ Certified t v
    · obtain ⟨ct,w,nf,n,cert⟩ := has
      refine ⟨n,fun v _ other _ f => ?_⟩
      have eq := ((LampingProjection.lampingResult_iff ct).mp nf).unique ((LampingProjection.lampingResult_iff ct).mp other)
      subst v
      obtain ⟨k,r,le,path,stop,read⟩ := (fan_free_budget ct cert f).mpr (Nat.le_refl n)
      exact ⟨k,r,le,path,stop,ordinary ct path stop read⟩
    · exact ⟨0,fun v ct nf cert _ => False.elim (has ⟨ct,v,nf,cert⟩)⟩
  exact ⟨fun t => (atTerm t).choose,fun {t v} => (atTerm t).choose_spec v⟩

/-- All other tests remain quantified. Omitting the certified positive
    tests preserves the existence of the same kind of key-based reference. -/
theorem remaining_iff (meaning : Paired) (key : FiniteReferenceSites.Site → K) (ordinary : ExtendsOrdinary obs) :
    (∃ choose : K → Bool, let o := oracle (fun s => choose (key s))
      ReferenceAdequate meaning o obs ∧ LampingReferenceTraces.Respects o) ↔
    ∃ fuel : Term → Nat, ∀ suite : List (Test obs (fun x y => key x = key y)),
      (∀ test ∈ suite, Required test) → ∃ yes : List K,
        Satisfies (holds (paired meaning) fuel) suite (fun s => table yes (key s)) := by
  classical
  rw [LampingFiniteSuites.keyed_reference_iff]
  constructor
  · rintro ⟨fuel,all⟩
    exact ⟨fuel,fun suite _ => all suite⟩
  · rintro ⟨fuel,remaining⟩
    obtain ⟨b,covered⟩ := certificate_budget ordinary
    refine ⟨fun t => max (fuel t) (b t),fun suite => ?_⟩
    let rest := suite.filter (fun test => decide (Required test))
    obtain ⟨yes,valid⟩ := remaining rest (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    refine ⟨yes,fun test mem => ?_⟩
    have old (req : Required test) := valid test (List.mem_filter.mpr ⟨mem,decide_eq_true req⟩)
    cases test with
    | reject cs bad => exact old trivial
    | live ct raw enabled => exact old trivial
    | identify x y eq => exact old trivial
    | @result t v ct nf =>
      by_cases cert : Certified t v
      · obtain ⟨k,r,le,path,stop,read⟩ := covered ct nf cert (fun s => table yes (key s))
        exact ⟨k,r,Nat.le_trans le (Nat.le_max_right ..),path,stop,read⟩
      · obtain ⟨k,r,le,path,stop,read⟩ := old cert
        exact ⟨k,r,Nat.le_trans le (Nat.le_max_left ..),path,stop,read⟩

end S8S10.PortOrigin.LampingFiniteSuiteExamples
