import S8S10.CompleteKeyCheckedProgress
import S8S10.GeneralPortReference
import S8S10.DemandTransparentRead

namespace S8S10.PortOrigin.OriginalD0CheckedProgress
open Schedule (Trace Terminal Unlabelled)
open SourceTableSemantics (Fires)
open CompleteKeyCheckedProgress (Certificate ReadSound)

/-- Exactly the original confirmed raw union, lifted to complete keys. -/
abbrev reports := CompleteKeyReference.lift GeneralPortReference.meaning
abbrev reader := CompleteKeyReference.reader reports

/-- Confirmation is source independent. This asserts uniqueness, not existence. -/
theorem coherent (t : Term) : CompleteKeyTerminalSchedules.Coherent reports t := by
  intro g key a b left right
  obtain ⟨xs,w,⟨old,found,rd⟩,pick⟩ := left
  obtain ⟨ys,z,⟨other,found',rd'⟩,pick'⟩ := right
  cases Option.some.inj (found.symm.trans found')
  exact PositiveReportSupport.consistent GeneralPortReference.raw ⟨xs,w,rd,pick⟩ ⟨ys,z,rd',pick'⟩

/-- All non-fan interactions have a real public step without any report premise.
The constant oracle is used only where the frame has no pairing decision. -/
theorem nonfan_step (live : ActiveAt nativeSignature r.net i j a b)
    (nonfan : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    ∃ s, Fires reader t r (frameOf (fun _ _ _ => false) r i j a b) s := by
  obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp
    (nativeRhs_total a b live.2.2.2.1 live.2.2.2.2.1 false)
  refine ⟨_,SourceTableSemantics.of_justified
    (RefFire.fire (oracle := fun _ _ _ => false) live rule) ?_⟩
  intro d atFan
  simp [frameOf,actionOf,nonfan] at atFan

/-- Current ordinary root readability. No condition on earlier public states. -/
def Ordinary (r : RefState) : Prop :=
  ∃ fuel v, DemandTransparentRead.readAt r.net fuel [] (.pin 0) = some v

/-- The remaining native classes after the three sensitive pairs are removed. -/
def Routine (a b : Tag) : Prop :=
  ¬ (a = .lam ∧ b = .app) ∧ ¬ (a = .lam ∧ b = .dupNeg) ∧
    ¬ (a = .dupPos ∧ b = .dupNeg)

/-- Nonfront is an explicit adapter: intended clients supply actual negative
producer-record evidence. It is not inferred from a guessed key or report. -/
def Admissible (Nonfront : RefState → Nat → Prop) (r : RefState)
    (j : Nat) (a b : Tag) : Prop :=
  (a = .lam ∧ b = .app ∧ Ordinary r) ∨
  (a = .lam ∧ b = .dupNeg ∧ Nonfront r j) ∨ Routine a b

def Available (Nonfront : RefState → Nat → Prop) (r : RefState) : Prop :=
  ∃ i j a b, ActiveAt nativeSignature r.net i j a b ∧ Admissible Nonfront r j a b

/-- Exact residue of these three classes, not a claim that other certified
single steps cannot work. A residual macro may itself have length one. -/
def Remaining (Nonfront : RefState → Nat → Prop) (r : RefState) : Prop :=
  ∀ i j a b, ActiveAt nativeSignature r.net i j a b →
    (a = .lam ∧ b = .app ∧ ¬ Ordinary r) ∨
    (a = .lam ∧ b = .dupNeg ∧ ¬ Nonfront r j) ∨ (a = .dupPos ∧ b = .dupNeg)

private theorem admissible_nonfan (h : Admissible Nonfront r j a b) :
    ¬ (a = .dupPos ∧ b = .dupNeg) := by
  rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | h
  · simp
  · simp
  · exact h.2.2

/-- This is a classification of actual active sites, not of enumerated schedules. -/
theorem remaining_iff : Remaining Nonfront r ↔ ¬ Available Nonfront r := by
  classical
  constructor
  · intro rem ⟨i,j,a,b,live,allowed⟩
    have h := rem i j a b live
    rcases allowed with ⟨rfl,rfl,ord⟩ | ⟨rfl,rfl,nf⟩ | routine
    · exact (by simpa using h : ¬ Ordinary r) ord
    · exact (by simpa using h : ¬ Nonfront r j) nf
    · rcases h with ⟨x,y,_⟩ | ⟨x,y,_⟩ | h
      · exact routine.1 ⟨x,y⟩
      · exact routine.2.1 ⟨x,y⟩
      · exact routine.2.2 h
  · intro none i j a b live
    have no : ¬ Admissible Nonfront r j a b := fun h => none ⟨i,j,a,b,live,h⟩
    by_cases beta : a = .lam ∧ b = .app
    · exact Or.inl ⟨beta.1,beta.2,fun h => no (Or.inl ⟨beta.1,beta.2,h⟩)⟩
    by_cases lam : a = .lam ∧ b = .dupNeg
    · exact Or.inr (Or.inl ⟨lam.1,lam.2,fun h => no (Or.inr (Or.inl ⟨lam.1,lam.2,h⟩))⟩)
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · exact Or.inr (Or.inr fan)
    exact False.elim (no (Or.inr (Or.inr ⟨beta,lam,fan⟩)))

/-- Class-specific preservation is a separate client obligation. It refers to
old-state tests and real public steps. It does not require every edge to be ready. -/
def Preserves (Nonfront : RefState → Nat → Prop) (A : Placement) (t : Term)
    (Cert : Certificate) : Prop :=
  ∀ {hs r f s}, Trace (Fires reader t) hs (refInit A t) r → Cert hs r →
    Fires reader t r f s →
    Admissible Nonfront r f.negativeId f.action.positive f.action.negative →
    Cert (hs ++ [f]) s

/-- Convenient independent adapters for routine rules, ordinary beta, and
non-front lambda copying. Each consumes the actual public edge. -/
theorem preserves_of_classes
    (routine : ∀ {hs r f s}, Trace (Fires reader t) hs (refInit A t) r → Cert hs r →
      Fires reader t r f s → Routine f.action.positive f.action.negative → Cert (hs ++ [f]) s)
    (beta : ∀ {hs r f s}, Trace (Fires reader t) hs (refInit A t) r → Cert hs r →
      Fires reader t r f s → f.action.positive = .lam → f.action.negative = .app →
      Ordinary r → Cert (hs ++ [f]) s)
    (lam : ∀ {hs r f s}, Trace (Fires reader t) hs (refInit A t) r → Cert hs r →
      Fires reader t r f s → f.action.positive = .lam → f.action.negative = .dupNeg →
      Nonfront r f.negativeId → Cert (hs ++ [f]) s) : Preserves Nonfront A t Cert := by
  intro hs r f s pre cert edge allowed
  rcases allowed with ⟨a,b,ord⟩ | ⟨a,b,nf⟩ | plain
  · exact beta pre cert edge a b ord
  · exact lam pre cert edge a b nf
  · exact routine pre cert edge plain

/-- A justified scheduler priority: whenever one of these classes is available,
choose it and preserve the certificate, without requiring the other active sites. -/
theorem priority_step (keep : Preserves Nonfront A t Cert)
    (pre : Trace (Fires reader t) hs (refInit A t) r) (cert : Cert hs r)
    (available : Available Nonfront r) :
    ∃ f s, Fires reader t r f s ∧
      Admissible Nonfront r f.negativeId f.action.positive f.action.negative ∧
      Cert (hs ++ [f]) s := by
  obtain ⟨i,j,a,b,live,allowed⟩ := available
  obtain ⟨s,edge⟩ := nonfan_step (t := t) live (admissible_nonfan allowed)
  exact ⟨_,s,edge,allowed,keep pre cert edge allowed⟩

/-- Only the residue needs a separately proved nonempty macro. This is not an
assertion of progress, report totality, or universal local readiness. -/
def ResidualProgress (Nonfront : RefState → Nat → Prop) (A : Placement) (t : Term)
    (Cert : Certificate) : Prop :=
  ∀ {hs r}, Trace (Fires reader t) hs (refInit A t) r → Cert hs r →
    ¬ Terminal (Unlabelled (Fires reader t)) r → Remaining Nonfront r →
    ∃ gs s, gs ≠ [] ∧ Trace (Fires reader t) gs r s ∧ Cert (hs ++ gs) s

theorem progress_iff_residual (keep : Preserves Nonfront A t Cert) :
    CompleteKeyCheckedProgress.Progress reports A t Cert ↔
      ResidualProgress Nonfront A t Cert := by
  classical
  constructor
  · intro progress hs r pre cert moving _
    exact progress pre cert moving
  · intro residual hs r pre cert moving
    by_cases available : Available Nonfront r
    · obtain ⟨f,s,edge,_,next⟩ := priority_step keep pre cert available
      exact ⟨[f],s,by simp,.cons edge .nil,next⟩
    · exact residual pre cert moving (remaining_iff.mpr available)

/-- Construct a certified halt with the original halt's exact step count
and ordinary read, using the generic bounded-progress theorem unchanged. -/
theorem certified_halt_read (closed : t.Closed)
    (full : Trace (Fires reader t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net) (ordinary : ReadsRoot z.net v)
    (initial : Cert [] (refInit A t)) (keep : Preserves Nonfront A t Cert)
    (residual : ResidualProgress Nonfront A t Cert) :
    ∃ hs r, Trace (Fires reader t) hs (refInit A t) r ∧ Cert hs r ∧
      hs.length = fs.length ∧ NoActivePair nativeSignature r.net ∧ ReadsRoot r.net v := by
  have wf := reference_compiled_wellFormed (A := A) (o := fun _ _ _ => false) closed
    (Schedule.Steps.nil (s := refInit A t))
  exact CompleteKeyCheckedProgress.certified_halt_read (coherent t) wf full halt ordinary initial
    ((progress_iff_residual keep).mpr residual)

/-- Arbitrary closed input and placement, original D0, and one real ordinary
no-active halt. The invariant adapters and residual progress remain explicit. -/
theorem ordinary_sound (closed : t.Closed)
    (full : Trace (Fires reader t) fs (refInit A t) z)
    (halt : NoActivePair nativeSignature z.net) (ordinary : ReadsRoot z.net v)
    (initial : Cert [] (refInit A t)) (keep : Preserves Nonfront A t Cert)
    (residual : ResidualProgress Nonfront A t Cert)
    (sound : ReadSound reports A t Cert) : Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  have wf := reference_compiled_wellFormed (A := A) (o := fun _ _ _ => false) closed
    (Schedule.Steps.nil (s := refInit A t))
  exact CompleteKeyCheckedProgress.ordinary_sound (coherent t) wf full halt ordinary initial
    ((progress_iff_residual keep).mpr residual) sound
end S8S10.PortOrigin.OriginalD0CheckedProgress
