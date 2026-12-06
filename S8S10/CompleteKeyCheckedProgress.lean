import S8S10.CompleteKeyTerminalSchedules
import S8S10.Readback

namespace S8S10.Schedule.CheckedProgress
open Schedule (Trace Unlabelled Terminal)

/-- Existential progress along real labelled extensions. Only the chosen
extension must retain the certificate; other available edges are unrestricted. -/
def Progress (E : S → L → S → Prop) (initial : S) (Cert : List L → S → Prop) : Prop :=
  ∀ {hs r}, Trace E hs initial r → Cert hs r → ¬ Terminal (Unlabelled E) r →
    ∃ gs s, gs ≠ [] ∧ Trace E gs r s ∧ Cert (hs ++ gs) s

/-- A global prefix bound makes nonempty certified progress well founded.
The decreasing quantity is N minus the length of the actual accumulated trace. -/
theorem terminal_extension
    (bound : ∀ {hs r}, Trace E hs initial r → hs.length ≤ N)
    (progress : Progress E initial Cert)
    (pre : Trace E hs initial r) (cert : Cert hs r) :
    ∃ gs s, Trace E gs r s ∧ Cert (hs ++ gs) s ∧ Terminal (Unlabelled E) s := by
  classical
  have go : ∀ budget {hs r}, N - hs.length = budget →
      Trace E hs initial r → Cert hs r →
      ∃ gs s, Trace E gs r s ∧ Cert (hs ++ gs) s ∧ Terminal (Unlabelled E) s := by
    intro budget
    induction budget using Nat.strongRecOn with
    | ind budget ih =>
      intro hs r measure pre cert
      by_cases stop : Terminal (Unlabelled E) r
      · exact ⟨[],r,.nil,by simpa using cert,stop⟩
      obtain ⟨gs,s,nonempty,walk,next⟩ := progress pre cert stop
      have extended := pre.append walk
      have limit := bound extended
      have positive : 0 < gs.length := List.length_pos_iff.mpr nonempty
      have smaller : N - (hs ++ gs).length < budget := by
        simp only [List.length_append] at limit ⊢
        omega
      obtain ⟨tail,z,rest,kept,done⟩ := ih _ smaller rfl extended next
      exact ⟨gs ++ tail,z,walk.append rest,by simpa only [List.append_assoc] using kept,done⟩
  exact go (N - hs.length) rfl pre cert
end S8S10.Schedule.CheckedProgress

namespace S8S10.PortOrigin.CompleteKeyCheckedProgress
open Schedule (Trace Steps Unlabelled Terminal MaximalRun)
open CompleteKeyReference (Reports reader)
open CompleteKeyDecisions (fixed choose)
open SourceTableSemantics (Fires)
open CompleteKeyTerminalSchedules (Coherent seed)

/-- The supplied invariant may record the whole actual prefix. No local
fan/beta readiness predicate is imported or fixed by this interface. -/
abbrev Certificate := List Frame → RefState → Prop

abbrev Progress (D : Reports) (A : Placement) (t : Term) (Cert : Certificate) : Prop :=
  Schedule.CheckedProgress.Progress (Fires (reader D) t) (refInit A t) Cert

/-- Ordinary-read soundness is required only at certified real prefixes.
This is an explicit parameter, not an assertion that arbitrary traces satisfy it. -/
def ReadSound (D : Reports) (A : Placement) (t : Term) (Cert : Certificate) : Prop :=
  ∀ {hs r v}, Trace (Fires (reader D) t) hs (refInit A t) r → Cert hs r →
    ReadsRoot r.net v → Quot.mk Term.Beta t = Quot.mk Term.Beta v

/-- One real no-active public halt bounds all public prefixes under
complete-key coherence, without global report existence or Determined. -/
theorem prefix_bound (coh : Coherent D t)
    (wf : (refInit A t).net.WellFormed nativeSignature bd)
    (full : Trace (Fires (reader D) t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net)
    (pre : Trace (Fires (reader D) t) hs (refInit A t) r) : hs.length ≤ fs.length := by
  exact TotalProducerPolicy.prefix_bound
    (g := compileRoot A t) (base := seed A t) (choose := choose D t (compileRoot A t))
    wf (CompleteKeyTerminalSchedules.replay coh full)
    ((ref_terminal_iff _ _).mpr halt) (CompleteKeyTerminalSchedules.replay coh pre).steps

/-- A public terminal on this input is a genuine physical no-active net:
the one-halt agreement theorem rules out merely missing public permissions. -/
theorem no_active_of_terminal (coh : Coherent D t)
    (wf : (refInit A t).net.WellFormed nativeSignature bd)
    (full : Trace (Fires (reader D) t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net)
    (pre : Trace (Fires (reader D) t) hs (refInit A t) r)
    (stop : Terminal (Unlabelled (Fires (reader D) t)) r) : NoActivePair nativeSignature r.net := by
  apply (ref_terminal_iff (fixed D A t) r).mp
  intro s edge
  obtain ⟨f,fire⟩ := edge
  exact stop s ⟨f,(CompleteKeyTerminalSchedules.agrees coh wf full halt pre.steps).mp fire⟩

/-- Construct one certified real halt by existential extension choices.
The original witnessed halt need not have a certificate. The constructed
halt has the same exact length and whole graph, but need not have its history. -/
theorem certified_halt (coh : Coherent D t)
    (wf : (refInit A t).net.WellFormed nativeSignature bd)
    (full : Trace (Fires (reader D) t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net)
    (initial : Cert [] (refInit A t)) (progress : Progress D A t Cert) :
    ∃ hs r, Trace (Fires (reader D) t) hs (refInit A t) r ∧ Cert hs r ∧
      hs.length = fs.length ∧ NoActivePair nativeSignature r.net ∧ graphOf r.net = graphOf z.net := by
  obtain ⟨hs,r,path,cert,stop⟩ := Schedule.CheckedProgress.terminal_extension
    (fun pre => prefix_bound coh wf full halt pre) progress (Trace.nil (s := refInit A t)) initial
  simp only [List.nil_append] at cert
  have maximal : MaximalRun (Unlabelled (Fires (reader D) t)) (refInit A t) (some (hs.length,r)) :=
    .finite path.steps stop
  obtain ⟨u,out,same⟩ := CompleteKeyTerminalSchedules.all_schedules coh wf full halt maximal
  have pair := Option.some.inj out
  have count := congrArg Prod.fst pair
  have state := congrArg Prod.snd pair
  exact ⟨hs,r,path,cert,count,no_active_of_terminal coh wf full halt path stop,(congrArg (fun q : RefState => graphOf q.net) state).trans same⟩

/-- Transport the ORIGINAL halt's ordinary observation to the constructed
certified halt via GraphReadsRoot, not by assuming any post-read along progress. -/
theorem certified_halt_read (coh : Coherent D t)
    (wf : (refInit A t).net.WellFormed nativeSignature bd)
    (full : Trace (Fires (reader D) t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net) (ordinary : ReadsRoot z.net v)
    (initial : Cert [] (refInit A t)) (progress : Progress D A t Cert) :
    ∃ hs r, Trace (Fires (reader D) t) hs (refInit A t) r ∧ Cert hs r ∧
      hs.length = fs.length ∧ NoActivePair nativeSignature r.net ∧ ReadsRoot r.net v := by
  obtain ⟨hs,r,path,cert,count,stop,same⟩ := certified_halt coh wf full halt initial progress
  have old : GraphReadsRoot (graphOf z.net) v := ordinary
  have here : GraphReadsRoot (graphOf r.net) v := same.symm ▸ old
  exact ⟨hs,r,path,cert,count,stop,here⟩

/-- Conditional completion route for ordinary soundness of the supplied
public halt. Progress and certificate read soundness remain explicit obligations;
there is no assumption that every public edge preserves the certificate. -/
theorem ordinary_sound (coh : Coherent D t)
    (wf : (refInit A t).net.WellFormed nativeSignature bd)
    (full : Trace (Fires (reader D) t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net) (ordinary : ReadsRoot z.net v)
    (initial : Cert [] (refInit A t)) (progress : Progress D A t Cert)
    (sound : ReadSound D A t Cert) : Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  obtain ⟨hs,r,path,cert,_,_,read⟩ := certified_halt_read coh wf full halt ordinary initial progress
  exact sound path cert read
end S8S10.PortOrigin.CompleteKeyCheckedProgress
