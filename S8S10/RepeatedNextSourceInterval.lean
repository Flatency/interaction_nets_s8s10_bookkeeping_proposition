import S8S10.RepeatedNextContact
import S8S10.FrontCopyRepeatedSchedules

namespace S8S10.PortOrigin.RepeatedNextSourceInterval

open Schedule (Trace)
open SecondMeetingBinding (Site)
open FiniteSourceHistory (run)
open RepeatedHistoryExtension (cell wire savedWindow)
open RepeatedJointHistory (rootMoves)
open GroupedReferenceProjection (charge)
open SourcePrefixReplay (accepts completeWith)
open FirstCommPhysicalPrefixes (NoMeeting)

/-- A legal script which has actually made the two copies of the callee. -/
def ExposesCalls (xs : List Source.Addr) : Prop :=
  ∃ tail u, xs = rootMoves ++ tail ∧ run RepeatedSource.afterOuter tail = some u

/-- Locate the scheduled principals by their producing sockets before inspecting
    any source cells. Neither a site, a patch, nor a default bit is an input. -/
def readCell (xs : List Source.Addr) (r : RefState) (p n : Nat) (i j : Bool) :=
  (RepeatedScheduledOrigin.locate r p n).bind fun site => cell site xs xs i j

def query (xs : List Source.Addr) : SourcePrefixReplay.Lookup :=
  fun r p n => BindingChoice.select (readCell xs r p n)

private theorem window_iff (s : Site) (i : Bool) :
    (∃ w, savedWindow s xs i = some w) ↔ ExposesCalls xs := by
  constructor
  · rintro ⟨w,hit⟩
    exact (RepeatedJointHistory.saved_iff.mp hit).2
  · intro ok
    obtain ⟨w,hit⟩ := RepeatedJointHistory.root_seen s i
    exact ⟨w,RepeatedJointHistory.saved_iff.mpr ⟨hit,ok⟩⟩

theorem cells (loc : RepeatedScheduledOrigin.locate r p n = some s) (xs : List Source.Addr) (i j : Bool) :
    readCell xs r p n i j = (if i = j then some [wire s j] else some []) ∧ ExposesCalls xs ∨
    readCell xs r p n i j = none ∧ ¬ ExposesCalls xs := by
  by_cases ok : ExposesCalls xs
  · obtain ⟨a,left⟩ := (window_iff s i).2 ok
    obtain ⟨b,right⟩ := (window_iff s j).2 ok
    exact .inl ⟨by cases i <;> cases j <;> simpa [readCell,loc] using
      RepeatedHistoryExtension.cell_value left right,ok⟩
  · have absent : savedWindow s xs i = none := by
      cases hit : savedWindow s xs i with
      | none => rfl
      | some w => exact False.elim (ok ((window_iff s i).1 ⟨w,hit⟩))
    exact .inr ⟨by simp [readCell,loc,cell,absent],ok⟩

theorem query_iff (loc : RepeatedScheduledOrigin.locate r p n = some s) :
    query xs r p n = some b ↔ ExposesCalls xs ∧ b = true := by
  by_cases ok : ExposesCalls xs
  · have diag (i j) : readCell xs r p n i j = some (if i == j then [wire s j] else []) := by
      have val := ((cells loc xs i j).resolve_right (fun h => h.2 ok)).1
      cases i <;> cases j <;> exact val
    have ann := (BindingChoice.select_eq_some_iff ..).mpr
      (RepeatedEarlyMeetings.diagonal (w := fun _ j => wire s j) diag)
    simp [query,ann,ok,eq_comm]
  · have missing := ((cells loc xs false false).resolve_left (fun h => ok h.2)).1
    constructor
    · intro picked
      have full := ((BindingChoice.select_eq_some_iff ..).mp picked).1 false false
      simp [missing] at full
    · exact fun h => (ok h.1).elim

private theorem quiet_accepts (q : SourcePrefixReplay.Lookup) (past : List Frame)
    (off : NoMeeting (fs.map charge)) : accepts q past fs = true := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih =>
    have absent : f.action.pairing = none := off _ List.mem_cons_self
    simp only [accepts,absent,Option.all_none,Bool.true_and]
    exact ih _ (fun c hc => off c (List.mem_cons_of_mem _ hc))

/-- The actual FrontCopy quotient trace selects the middle event. One set
    of native frames and one read endpoint work for every source script.
    Strict replay through the crossing succeeds exactly on legal scripts
    containing the exposing substitution, even if later steps erase its shell. -/
theorem interval (alt : Bool)
    (pre : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FirstCommSeed.raw alt)) atPair)
    (before : NoMeeting cs) (edge : Fire FrontCopyMachine.machine atPair c afterPair)
    (fan : (c.commit.bind Action.pairing).isSome = true)
    (post : Trace (Fire FrontCopyMachine.machine) ds afterPair target) (after_ : NoMeeting ds) :
    ∃ g fs f hs endpoint, ∃ s : Site, let r := RepeatedNextMeeting.afterDelay alt g fs
      graphOf g = atPair ∧ cs = fs.map charge ∧ c = charge f ∧ ds = hs.map charge ∧
      RepeatedScheduledOrigin.locate r f.positiveId f.negativeId = some s ∧
      query rootMoves r f.positiveId f.negativeId = c.commit.bind Action.pairing ∧
      c.commit.bind Action.pairing = some true ∧
      (∀ xs, (∀ fallback, Trace (RefFire (completeWith (query xs) fallback)) (fs ++ f :: hs)
        (FirstCommSeed.state alt) endpoint) ↔ ExposesCalls xs) ∧
      (∀ depth, FirstCommReadback.atFuel endpoint depth = GroupedKeyedObservation.atFuel target depth) ∧
      ∀ t, RetainedRoot.physical target t ↔ (IntervalRoot.reference FirstCommReadback.keyAt).denotes endpoint t := by
  obtain ⟨g,u,h,fs,f,hs,s,_,atG,paid,step,_,cost,_,atH,last,res⟩ :=
    FrontCopyRepeatedSchedules.from_quotient alt pre before edge fan post after_
  let r := RepeatedNextMeeting.afterDelay alt g fs
  have loc := (RepeatedScheduledOrigin.locate_iff s).mpr res.origin
  have ann : f.action.pairing = some true := by rw [res.patch]; rfl
  have paidAnn : c.commit.bind Action.pairing = some true := by simpa [cost,charge] using ann
  have exposed : ExposesCalls rootMoves := ⟨[],_,by simp,rfl⟩
  refine ⟨g,fs,f,hs,_,s,atG,paid,cost,last,loc,((query_iff loc).2 ⟨exposed,rfl⟩).trans paidAnn.symm,
    paidAnn,?_,atH ▸ res.fuel,atH ▸ res.root⟩
  intro xs
  rw [← SourcePrefixReplay.accepts_iff res.reference,SourcePrefixReplay.accepts_append,
    quiet_accepts _ _ (paid ▸ before),Bool.true_and,accepts,
    quiet_accepts _ _ (last ▸ after_),Bool.and_true,ann,Option.all_some,beq_iff_eq,step.1]
  exact (query_iff loc).trans (by simp)

end S8S10.PortOrigin.RepeatedNextSourceInterval
