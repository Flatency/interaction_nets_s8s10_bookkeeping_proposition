import S8S10.SocketRowExposures

namespace S8S10.PortOrigin.SocketRowCompatibility

open Source (Addr)
open BinaryCopyExamples (openTickets)
open LambdaSocketRows (Answer locate now)
open SocketRowHistory (At)
open SocketRowExposures (lastRow trail at_end)
open FiniteSourceHistory (run step check initial successors)
open Development (Marked)

private abbrev input := Source.openSource
private abbrev start := initial input
def wanted (i : Bool) := if i then [Source.outerSite i,Source.innerSite false,Source.outerSite i]
  else [Source.outerSite i,Source.innerSite false]
def script (i : Bool) := if i then OpenLocalHistory.outerFirst else OpenLocalHistory.innerFirst

/-- Both rows can individually have the indicated complete word. -/
theorem separately (i : Bool) : ∃ a, At input openTickets (script i) i a ∧ trail a false = some (wanted i) := by
  have got : ((lastRow input openTickets (script i) i).bind (trail · false)) = some (wanted i) := by
    cases i <;> decide +kernel
  obtain ⟨a,read,word⟩ := Option.bind_eq_some_iff.mp got
  exact ⟨a,at_end read,word⟩

private def avoids (i : Bool) (s : Marked) := ((do
  let row ← locate input s openTickets i
  let a ← now row s
  trail a false) != some (wanted i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem first_split : (successors start).all
    (fun u => check (avoids false) 11 u || check (avoids true) 11 u) = true := by decide +kernel

private theorem missing (i : Bool) : locate input start openTickets i = none := by cases i <;> decide +kernel

private theorem before (at_ : At input openTickets (q :: qs) i a)
    (fire : step start q = some u) (never : check (avoids i) 11 u = true) :
    trail a false ≠ some (wanted i) := by
  obtain ⟨pre,rest,s,row,eq,ran,found,seen⟩ := at_
  cases pre with
  | nil => cases ran; rw [missing] at found; contradiction
  | cons p ps =>
    cases List.cons.inj eq |>.1
    obtain ⟨v,go,tail⟩ := Option.bind_eq_some_iff.mp ran
    cases Option.some.inj (fire.symm.trans go)
    have ok := FiniteSourceHistory.check_sound never (FiniteSourceHistory.reach_of_run tail)
    simpa [avoids,found,seen] using ok

/-- Any prefix exposing a row must share the same initial beta as the
    entire script. Whichever beta that is, one of these two words is lost. -/
theorem not_joint (xs : List Addr) : ¬ ∀ i, ∃ a, At input openTickets xs i a ∧ trail a false = some (wanted i) := by
  intro both
  cases xs with
  | nil =>
    obtain ⟨_,⟨pre,rest,s,row,eq,ran,found,_⟩,_⟩ := both false
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    cases ran; rw [missing] at found; contradiction
  | cons q qs =>
    obtain ⟨a,lh,lw⟩ := both false
    obtain ⟨b,rh,rw_⟩ := both true
    obtain ⟨pre,rest,s,row,eq,ran,found,_⟩ := lh
    cases pre with
    | nil => cases ran; rw [missing] at found; contradiction
    | cons p ps =>
      cases List.cons.inj eq |>.1
      obtain ⟨u,fire,_⟩ := Option.bind_eq_some_iff.mp ran
      have ok := List.all_eq_true.mp first_split u (FiniteSourceHistory.mem_successors.mpr ⟨_,fire⟩)
      rcases Bool.or_eq_true_iff.mp ok with l | r
      · obtain ⟨c,ch,cw⟩ := both false
        exact before ch fire l cw
      · exact before rh fire r rw_

end S8S10.PortOrigin.SocketRowCompatibility
