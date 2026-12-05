import S8S10.NativeCommD0Lift
import S8S10.NativeFanPublicTrace
import S8S10.NativeAnnLastRetained
import S8S10.NativeCommSameKeyWitness

namespace S8S10.PortOrigin.NativeCommD0PublicRead

open NativeAnnLastWitness
open NativeCommReachableRoot (Reads)
open LampingReadbackConstruction (ForkKey)

abbrev reader : SourceTableSemantics.Reader :=
  CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning)

/-- The gate of the actual source-justified ANN is recovered from producer
history. It cannot be witnessed by two failed optional decodes. -/
theorem gate : NativeFanPublicTrace.Gate s4 f4 := by
  have old := NativeAnnLastRetained.keys .bothBetas
  exact .inl ⟨rfl, by
    simpa [NativeRetainedFanNames.labelKey,LampingReadbackConstruction.nativeFan]
      using old.1.trans old.2.symm⟩

/-- The actual public D0 path uses the generic public reader transfer.
The entire finite keyed read relation is preserved, not just the value
computed in the regression. -/
theorem root_equiv (ctx : FanContext.Context (Option ForkKey)) : Reads s4 ctx term ↔ Reads s5 ctx term :=
  NativeFanPublicTrace.root_equiv_step closed (NativeCommBodyFixture.public_prefix reader)
    ⟨NativeCommD0Lift.public_ann,gate⟩ ctx

/-- The post-ANN read now comes from the verified public trace step and
a pre-existing old read, not from evaluating the post-net fixture. -/
theorem post_read : Reads s5 (fun _ => []) target :=
  (root_equiv (fun _ => [])).mp ⟨40,NativeAnnLastRetained.checkpoints .rightBeta⟩

/-- The genuine alternate native COMM from precisely this state is not a
step of D0. No assertion is made about any other reader or contact. -/
theorem denies_alternate_comm : ¬ SourceTableSemantics.Fires reader source s4
    NativeCommSameKeyWitness.frame NativeCommSameKeyWitness.after := by
  intro edge
  have bad : false = true := (NativeCommD0Lift.justifies_iff false).mp (edge.2 false rfl)
  cases bad

/-- The ANN result is derived by transfer along the public step; by contrast
the actual but non-public COMM destroys that same finite read. -/
theorem public_read_contrast :
    SourceTableSemantics.Fires reader source s4 f4 s5 ∧ Reads s5 (fun _ => []) target ∧
    RefFire NativeCommSameKeyWitness.oracle s4 NativeCommSameKeyWitness.frame NativeCommSameKeyWitness.after ∧
    ¬ SourceTableSemantics.Fires reader source s4 NativeCommSameKeyWitness.frame NativeCommSameKeyWitness.after ∧
    ¬ Reads NativeCommSameKeyWitness.after (fun _ => []) target :=
  ⟨NativeCommD0Lift.public_ann, post_read, NativeCommSameKeyWitness.comm_fire,
    denies_alternate_comm, NativeCommSameKeyWitness.finite_read_failure.2⟩

end S8S10.PortOrigin.NativeCommD0PublicRead
