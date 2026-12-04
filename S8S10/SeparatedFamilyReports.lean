import S8S10.FamilyPortReports
import S8S10.OmegaSeparatedRedex

namespace S8S10.PortOrigin.SeparatedFamilyReports

open Lamping
open Lambda (ParallelHistory RedexOcc FamilyEq CompleteFamilyStep CompleteDerivation)
open LampingProjection (encode direction address)
open LampingExactFamilyReplay (blocks)
open FiniteSourceHistory (run step initial)
open FamilyWindowCuts (paths Boundaries)
open PortHistory (History)

/-- No two different redexes currently in the same family, at any
    whole-family prefix. This source condition does not mention ports. -/
def Separated (src : Lambda.Term) : Prop :=
  ∀ {dst} (past : ParallelHistory src dst), CompleteDerivation past →
    ∀ a b : RedexOcc dst, FamilyEq ⟨dst,past,a⟩ ⟨dst,past,b⟩ → a = b

theorem of_subsingleton (h : ∀ {u}, ParallelHistory src u → Subsingleton (RedexOcc u)) : Separated src :=
  fun past _ _ _ _ => (h past).allEq _ _

theorem singleton (sep : Separated src) {past : ParallelHistory src dst} (full : CompleteDerivation past)
    (fire : Lambda.BetaAt dst p u) : CompleteFamilyStep past (Lambda.singleContraction fire) := by
  let r : RedexOcc dst := ⟨p,fire.redex⟩
  refine ⟨fun _ mem => List.mem_singleton.mp mem ▸ fire.redex,r,List.mem_singleton_self _,?_⟩
  intro s
  constructor
  · intro mem
    have eq : s = r := Subtype.ext (List.mem_singleton.mp mem)
    subst s
    exact FamilyEq.refl _
  · intro eq
    exact List.mem_singleton.mpr (congrArg Subtype.val (sep past full r s eq).symm)

def rounds (xs : List Source.Addr) : List (List Lambda.Path) := xs.map (fun p => [p.map direction])

private theorem back (p : Source.Addr) : address (p.map direction) = p := by
  induction p with
  | nil => rfl
  | cons b ps ih => cases b <;> exact congrArg (_ :: ·) ih

theorem paths_rounds (xs : List Source.Addr) : paths (rounds xs) = xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simpa [rounds,paths,back] using congrArg (p :: ·) ih

theorem cuts (h : History t q ps s) : Boundaries h (rounds ps) := by
  induction h with
  | start w legal => exact .first w legal (paths_rounds _)
  | cross old side w legal ih =>
    simpa only [rounds,List.map_append] using Boundaries.next ih side w legal (paths_rounds _)

theorem extend (sep : Separated src) {s u : Development.Marked} {xs : List Source.Addr}
    (past : ParallelHistory src (encode s.erase)) (full : CompleteDerivation past) (leg : run s xs = some u) :
    ∃ next : ParallelHistory src (encode u.erase), CompleteDerivation next ∧ blocks next = blocks past ++ rounds xs := by
  induction xs generalizing s with
  | nil =>
    obtain rfl : s = u := Option.some.inj leg
    exact ⟨past,full,by simp [rounds]⟩
  | cons p ps ih =>
    cases first : step s p with
    | none => simp [run,first] at leg
    | some v =>
      have fire := LampingProjection.beta_at first
      let now := past.append (.single (Lambda.singleContraction fire))
      have f : CompleteDerivation now := .step full (singleton sep full fire)
      obtain ⟨next,whole,eq⟩ := ih now f (by simpa [run,first] using leg)
      refine ⟨next,whole,?_⟩
      simpa only [now,LampingExactFamilyReplay.blocks_append,blocks,Lambda.ParallelHistory.single,
        rounds,List.map_cons,List.append_assoc,List.cons_append,List.nil_append] using eq

/-- Every observation of every legal source script has a witness on one
    actual initialized graph. Neither the decoder nor the source script is
    restricted, and no termination assumption enters the proof. -/
theorem reports (ct : t.Closed) (sep : Separated (encode t)) :
    ActualPortReports.raw D t g k ps w ↔ PortHistorySelection.raw D t g k ps w := by
  rw [FamilyPortReports.exact ct]
  refine ⟨FamilyPortReports.source,?_⟩
  rintro ⟨q,s,dec,h,rows⟩
  have start : encode t = encode (initial t).erase := congrArg encode (FiniteSourceHistory.initial_erase t).symm
  let past : ParallelHistory (encode t) (encode (initial t).erase) := start ▸ (.nil (encode t))
  have full : CompleteDerivation past := by
    dsimp [past]; generalize (encode (initial t).erase) = x at start ⊢; cases start; exact .nil _
  have empty : blocks past = [] := by
    dsimp [past]; generalize (encode (initial t).erase) = x at start ⊢; cases start; rfl
  obtain ⟨next,whole,eq⟩ := extend sep past full h.legal
  refine ⟨q,s,dec,h,⟨_,next,whole,?_⟩,rows⟩
  simpa only [eq,empty,List.nil_append] using cuts h

theorem reader (ct : t.Closed) (sep : Separated (encode t)) :
    SourceReportSchedules.reader (PositiveReportSupport.confirmed (ActualPortReports.raw D)) t =
      SourceReportSchedules.reader (PositiveReportSupport.confirmed (PortHistorySelection.raw D)) t := by
  funext r p n ps w
  simp only [SourceReportSchedules.reader,ConfirmedLampingSpec.confirmed_congr (fun _ _ => reports ct sep)]

theorem omega : Separated (encode ReferenceExamples.omega) := of_subsingleton OmegaSeparatedRedex.subsingleton

/-- All finite reports agree even though Ω has no normal form. -/
theorem omega_reports :
    ActualPortReports.raw D ReferenceExamples.omega g k ps w ↔
      PortHistorySelection.raw D ReferenceExamples.omega g k ps w :=
  reports (by simp [ReferenceExamples.omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]) omega

end S8S10.PortOrigin.SeparatedFamilyReports
