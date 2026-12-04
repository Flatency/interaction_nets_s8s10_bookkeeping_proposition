import S8S10.DiscardedArgumentReference
import S8S10.IdentitySpineComposition
import S8S10.FanFreeResultSpec
import S8S10.CofinalLampingStandard

namespace S8S10.PortOrigin.ConservativeHeadAcceptance

open CompleteKeyReference (Reports reader)
open IdentityOperandTransport (FanFreeResult)
open CompleteKeySpecification (Contract)
open DiscardedSourceHistories (program)
open ReachableSourceReference (FrozenHalt ExpansionClosed)
open OneTraceReference (Samples Stable)
open IdentitySpineDriver (spine)
open LampingProjection (encode)

/-- Finite contexts built from identity applications and closed discarded
    arguments. The index counts all native work outside the body. -/
inductive Head : Term → Term → Nat → Prop where
  | base (t : Term) : Head t t 0
  | identity : Head t b k → Head t (spine 1 b) (2+k)
  | discard : Head t b k → a.Closed → Head t (program b a) (DiscardedArgumentReference.overhead a+k)

theorem Head.closed (ctx : Head t b k) (ct : t.Closed) : b.Closed := by
  induction ctx with
  | base => exact ct
  | identity _ ih => exact IdentitySpineDriver.closed ih 1
  | discard _ arg ih => exact DiscardedArgumentReference.closed ih arg

theorem Head.normalForms (ctx : Head t b k) (ct : t.Closed) (v : Term) : b.NormalFormOf v ↔ t.NormalFormOf v := by
  induction ctx with
  | base => rfl
  | identity _ ih => exact (IdentitySpineComposition.source_nf ..).trans ih
  | discard prior _ ih => exact (DiscardedSourceHistories.normalForm (prior.closed ct) _ _).trans ih

theorem Head.certificate (ctx : Head t b k) (ct : t.Closed)
    (cert : FanFreeResult (graphOf (compileRoot allLAPP t)) v n) :
    FanFreeResult (graphOf (compileRoot allLAPP b)) v (k+n) := by
  induction ctx with
  | base => simpa using cert
  | identity prior ih =>
    have lift := IdentitySpineComposition.prepend (prior.closed ct) 1 allLAPP
      ((IdentitySpineComposition.frozen 1).1.symm ▸ ih)
    simpa only [(IdentitySpineComposition.frozen 1).2,Nat.mul_one,Nat.add_assoc] using lift
  | discard prior arg ih =>
    simpa [Nat.add_assoc] using DiscardedArgumentReference.fan_free (prior.closed ct) arg ih

def Covered (b : Term) : Prop := ∃ t k, t.Closed ∧ t.normal = true ∧ Head t b k

/-- The arbitrary-report halt used to discharge a conservative obligation.
    Its witness includes an ordinary read and the result of Flatency's actual
    graph execution. Any number of unused divergent arguments is allowed. -/
theorem accept (D : Reports) (ctx : Head t b k) (ct : t.Closed) (norm : t.normal = true) :
    ∃ n ≤ 6 * (compileRoot allLAPP t).nodes.length, ∃ fs z,
      CompleteKeySpecification.Halt D allLAPP b fs z ∧ fs.length = k+n ∧ ReadsRoot z.net t ∧
      ∃ h, NeededResultSpec.result (ctx.closed ct) h = encode t := by
  obtain ⟨n,bound,body⟩ := IdentitySpineSeeds.normal ct norm allLAPP
  have cert := ctx.certificate ct body
  have wf := compileRoot_wellFormed allLAPP _ (ctx.closed ct)
  obtain ⟨fs,z,tr,stop,_,len,rd⟩ := cert.realize (r := refInit allLAPP b) wf
  have ok := (FanFreeResultSpec.strict_iff (ctx.closed ct) cert (reader D) _).mpr tr
  have nf := (ctx.normalForms ct t).mpr ⟨.refl _,norm⟩
  exact ⟨n,bound,fs,z,⟨ok,(ref_terminal_iff _ _).mp stop⟩,len,rd,(NeededResultSpec.graph_result_iff (ctx.closed ct)).mp
    ((LampingProjection.lampingResult_iff (ctx.closed ct)).mpr nf)⟩

theorem covered_halt (D : Reports) (ok : Covered t) : FrozenHalt (reader D) t := by
  obtain ⟨v,k,cv,nf,ctx⟩ := ok
  obtain ⟨_,_,fs,z,h,_,_⟩ := accept D ctx cv nf
  exact ⟨fs,z,h.1,(ReferenceCertificate.stopped_iff (FixedReference.oracle false) z).mpr
    ((ref_terminal_iff _ _).mpr h.2)⟩

/-- Remaining backward-closure tests exclude only a syntactically generated
    class whose halting has already been proved for every report relation. -/
def Remaining (D : Reports) : Prop := ∀ {t u : Term}, t.Closed → ¬ Covered t → t.nextBeta = some u →
  FrozenHalt (reader D) u → FrozenHalt (reader D) t

theorem expansion_iff (D : Reports) : ExpansionClosed (reader D) ↔ Remaining D := by
  constructor
  · intro all_ t u ct _ edge halt
    exact all_ ct edge halt
  · intro left t u ct edge halt
    by_cases ok : Covered t
    · exact covered_halt D ok
    · exact left ct ok edge halt

theorem reference (D : Reports) (obs : ReferenceObservation) :
    Contract D obs ↔ Samples D obs ∧ CofinalLampingStandard.WithoutHaltChecks D ∧ Stable D obs ∧ Remaining D := by
  rw [CofinalLampingStandard.reference,expansion_iff]

end S8S10.PortOrigin.ConservativeHeadAcceptance
