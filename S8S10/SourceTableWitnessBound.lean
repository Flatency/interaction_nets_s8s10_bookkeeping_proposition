import S8S10.SourceTableCofinal

namespace S8S10.PortOrigin.SourceTableWitnessBound

open Schedule (Steps Trace)
open SourceTableSemantics (Reader Compatible Fires)
open FrontCopyFanHistory (compareRequests)
open TraceSourceJoin (contacts)

/-- The bound counts source beta steps witnessing one pair, independently of
    the number of physical interactions preceding that pair. -/
def limited (R : Reader) (m : Nat) : Reader := fun t r p n xs rows =>
  xs.length ≤ m ∧ R t r p n xs rows

theorem compatible (ok : Compatible R) : Compatible (limited R m) where
  agrees ct pre read := ok.agrees ct pre read.2
  named ct pre read := ok.named ct pre read.2
  transport ct pre post live next pos neg read :=
    ⟨read.1,ok.transport ct pre post live next pos neg read.2⟩

def Witness (R : Reader) (m : Nat) (t : Term) (r : RefState) (p n : Nat) (b : Bool) : Prop :=
  ∃ xs rows, xs.length ≤ m ∧ R t r p n xs rows ∧ BindingChoice.select rows = some b

private theorem justifies_iff : SourceTableSemantics.Justifies (limited R m) t r p n b ↔ Witness R m t r p n b := by
  constructor
  · rintro ⟨xs,rows,⟨len,read⟩,pick⟩
    exact ⟨xs,rows,len,read,pick⟩
  · rintro ⟨xs,rows,len,read,pick⟩
    exact ⟨xs,rows,⟨len,read⟩,pick⟩

def EverySite (R : Reader) (m : Nat) (A : Placement) (t : Term) : Prop :=
  ∀ {k r p n}, Steps (RefStep compareRequests) k (refInit A t) r → HistoryOracle.LiveFan r p n →
    Witness R m t r p n (compareRequests r p n)

private theorem covered_iff (ok : Compatible R) (ct : t.Closed) :
    SourceTableReference.Covered (limited R m) A t ↔ EverySite R m A t := by
  have bounded := compatible (m := m) ok
  constructor
  · intro cover _ r p n pre live
    obtain ⟨fs,path,_⟩ := pre.labels
    have strict := (SourceTableNativeCoverage.native_iff bounded ct cover).mpr path
    obtain ⟨b,xs,rows,read,pick⟩ := cover strict live
    exact ⟨xs,rows,read.1,read.2,pick.trans (congrArg some (bounded.agrees ct pre read pick)).symm⟩
  · intro all _ _ _ _ past live
    have pre := ((SourceTableSemantics.explained_iff bounded ct (.nil (s := refInit A t))).mp past).1.steps
    exact ⟨_,justifies_iff.mpr (all pre live)⟩

/-- Check one completed native execution to obtain the same bound on *all*
    source witnesses needed by any schedule, including waiting redexes. -/
theorem of_halt (ok : Compatible R) (ct : t.Closed)
    (path : Trace (RefFire compareRequests) fs (refInit A t) z) (stop : ReferenceCertificate.stopped z.net = true)
    (evidence : ∀ c ∈ contacts [] fs, Witness R m t c.state c.positive c.negative c.answer) :
    EverySite R m A t :=
  (covered_iff ok ct).mp (SourceTableReference.covered_of_halt (compatible ok) ct
    (SourceTableSemantics.realize path (fun c mem => justifies_iff.mpr (evidence c mem))) stop)

/-- Without termination, the very same source-witness bound is necessary
    and sufficient along the executable cofinal checkpoints. -/
theorem on_chain (ok : Compatible R) (ct : t.Closed) :
    EverySite R m A t ↔ ∀ h, ∀ c ∈ contacts [] (ExecutableProducerSchedule.chain A t h).frames,
      Witness R m t c.state c.positive c.negative c.answer := by
  rw [← covered_iff ok ct,SourceTableCofinal.on_chain (compatible ok) ct]
  constructor
  · intro all h c member
    have path := ((SourceTableSemantics.explained_iff (compatible ok) ct (.nil (s := refInit A t))).mp (all h)).2
    exact justifies_iff.mp (path c member)
  · intro evidence h
    exact SourceTableSemantics.realize (ExecutableProducerSchedule.chain A t h).path
      (fun c member => justifies_iff.mpr (evidence h c member))

end S8S10.PortOrigin.SourceTableWitnessBound
