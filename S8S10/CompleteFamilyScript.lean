import S8S10.RepresentativePortReplay
import S8S10.LampingCurrentFamily

namespace S8S10.PortOrigin.CompleteFamilyScript

open Lamping Lambda
open LampingProjection (encode address direction familyAt)
open Source (Addr)
open RepresentativePortReplay (FamilyScript)

/-- The only selectable root is one originally marked red or a residual
    of it. Construct the upstream step proof while following the path. -/
def fire (m : Lambda.Marked) (p : Path) : Option {u // Lambda.Marked.StepAt p m u} :=
  match m,p with
  | .red l b a,[] => some ⟨_,.root l b a⟩
  | .lam b,.body::q => (fire b q).map fun u => ⟨_,.lam u.2⟩
  | .app _ f _,.fn::q => (fire f q).map fun u => ⟨_,.appL u.2⟩
  | .app _ _ a,.arg::q => (fire a q).map fun u => ⟨_,.appR u.2⟩
  | .red _ b _,.fn::.body::q => (fire b q).map fun u => ⟨_,.redL u.2⟩
  | .red _ _ a,.arg::q => (fire a q).map fun u => ⟨_,.redR u.2⟩
  | _,_ => none

def develop (m : Lambda.Marked) (ps : List Path) : Option {u // Lambda.Marked.RelativeHistory ps m u} :=
  match ps with
  | [] => some ⟨m,.nil _⟩
  | p :: tail => do
    let next ← fire m p
    let done_ ← develop next.1 tail
    return ⟨_,.cons next.2 done_.2⟩

structure Round (src mid : Lambda.Term) (prior ps : List Path) where
  selected : RedexOcc mid
  members : List Path
  family : familyAt src prior selected.val = some members
  target : Lambda.Term
  step : ParallelStep members mid target
  paths : step.paths = ps

/-- Read the family from Flatency's replay of the initial labelling.
    Ending a round requires exhausting every marked residual. Ordinary
    redexes in the endpoint may still be present. -/
def round (src mid : Lambda.Term) (prior ps : List Path) : Option (Round src mid prior ps) := do
  let some p := ps.head? | none
  if red : p ∈ redexPositions mid then
    match fam : familyAt src prior p with
    | none => none
    | some F => do
      let z ← develop (Lambda.Marked.mark F mid) ps
      if noOld : z.1.activePositions = [] then
        let complete := (Lambda.Marked.completeOld_iff F mid).mpr ⟨z.2,(Lambda.Marked.normal_iff_active_empty _).mpr noOld⟩
        return ⟨⟨p,(mem_redexPositions ..).mp red⟩,F,fam,z.1.erase,⟨ps,z.1,complete,rfl⟩,rfl⟩
      else none
  else none

abbrev path (p : Addr) := p.map direction

def verify (src mid : Lambda.Term) (prior : List Path) : List (List Addr) → Bool
  | [] => true
  | cuts :: rest =>
    let ps := cuts.map path
    (round src mid prior ps).any fun info => verify src info.target (prior ++ ps) rest

private theorem extend {src mid : Lambda.Term} (h : ParallelHistory src mid) (full : CompleteDerivation h)
    (ok : verify src mid h.derivation.paths rounds = true) :
    ∃ dst, ∃ z : ParallelHistory src dst, CompleteDerivation z ∧ z.derivation.paths = h.derivation.paths ++ rounds.flatten.map path := by
  induction rounds generalizing mid with
  | nil => exact ⟨_,h,full,by simp⟩
  | cons cuts rest ih =>
    cases hit : round src mid h.derivation.paths (cuts.map path) with
    | none => simp [verify,hit] at ok
    | some s =>
      let next := h.append (.single s.step)
      have complete : CompleteDerivation next := .step full (LampingProjection.whole_of_familyAt h s.selected s.family s.step)
      have seq : next.derivation.paths = h.derivation.paths ++ cuts.map path := by
        rw [ParallelHistory.derivation_append]
        rw [ParallelHistory.single_derivation]
        exact congrArg (h.derivation.paths ++ ·) s.paths
      obtain ⟨dst,z,whole,seq'⟩ := ih next complete (by rw [seq]; simpa [verify,hit] using ok)
      exact ⟨dst,z,whole,by simpa [seq,List.append_assoc] using seq'⟩

private theorem back (p : Addr) : address (path p) = p := by
  induction p with
  | nil => rfl
  | cons d _ ih => cases d <;> exact congrArg (_ :: ·) ih

theorem sound {t : S8S10.Term} (ok : verify (encode t) (encode t) [] rounds = true) : FamilyScript t rounds.flatten := by
  obtain ⟨dst,z,full,seq⟩ := extend (ParallelHistory.nil (encode t)) (.nil _) ok
  obtain ⟨s,_,end_⟩ := LampingProjection.replay_history z.derivation.valid
    (s := FiniteSourceHistory.initial t) (by rw [FiniteSourceHistory.initial_erase])
  subst dst
  refine ⟨_,z,full,?_⟩
  change z.derivation.paths = [] ++ rounds.flatten.map path at seq
  simp only [List.nil_append] at seq
  rw [seq,List.map_map]
  simpa using List.map_congr_left (l := rounds.flatten) (fun p _ => back p)

end S8S10.PortOrigin.CompleteFamilyScript
