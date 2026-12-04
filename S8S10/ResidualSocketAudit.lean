import S8S10.LampingResidualSocketMeaning

namespace S8S10.PortOrigin.ResidualSocketAudit

open Source (Addr)
open SourceMarkWords (words code)
open Development (Marked)
open LampingResidualSockets (window locate)
open FiniteSourceHistory (initial run step Reach redexAddresses)
open LampingPrefixMeaning (Fits)

private def present (s : Marked) (old : Addr) := (words s).any fun w => w.getLast? == some old

private theorem last_part {parts : List (List Addr)} (last : parts.flatten.getLast? = some old) :
    ∃ w ∈ parts, w.getLast? = some old := by
  induction parts with
  | nil => contradiction
  | cons w ws ih =>
    cases h : ws.flatten.getLast? with
    | none => exact ⟨w,by simp,by simpa [h] using last⟩
    | some q =>
      have eq : q = old := by simpa [h] using last
      obtain ⟨v,mem,ends⟩ := ih (eq ▸ h)
      exact ⟨v,List.mem_cons_of_mem _ mem,ends⟩

private theorem was_present (path : Reach s u) (found : locate u old = some q) : present s old = true := by
  obtain ⟨mark,atQ,origin⟩ := Option.map_eq_some_iff.mp (LampingResidualSockets.locate_spec found).1
  obtain ⟨parts,_,mem,word⟩ := SourceMarkWords.factors path (SourceMarkWords.word_mem atQ)
  have last : parts.flatten.getLast? = some old := by simp [word,code,origin]
  obtain ⟨w,inside,atEnd⟩ := last_part last
  exact List.any_eq_true.mpr ⟨w,mem w inside,by simp [atEnd]⟩

private theorem all_located {f : Addr → Option Addr} {ps qs : List Addr} (hit : ps.mapM f = some qs) :
    ∀ x ∈ ps, ∃ y, f x = some y := by
  induction ps generalizing qs with
  | nil => simp
  | cons p ps ih =>
    rw [List.mapM_cons] at hit
    obtain ⟨y,found,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tail,all,_⟩ := Option.bind_eq_some_iff.mp rest
    intro x mem
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ⟨_,found⟩
    · exact ih all x hm

/-- An initial use address on any required socket cannot be recreated
    once it has disappeared from the surviving source occurrences. -/
private def viable (s : Marked) (pins : LampingCommonCut.Ports) := pins.pos.first.uses.all (present s)

private theorem viable_before (path : Reach s u) (hit : window u pins = some w) : viable s pins = true := by
  obtain ⟨moved,rel,_⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨pin,mapped,_⟩ := Option.bind_eq_some_iff.mp rel
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp mapped
  obtain ⟨_,uses,_⟩ := Option.bind_eq_some_iff.mp rest
  exact List.all_eq_true.mpr fun x mem => (all_located uses x mem).elim fun _ atX => was_present path atX

def audit (pins : LampingCommonCut.Ports) (d : Bool) : Nat → Marked → Bool
  | 0,s => !viable s pins || ((window s pins).all (fun w => decide (Fits (w.rows s.erase) d)) && (redexAddresses s).isEmpty)
  | n+1,s => !viable s pins || ((window s pins).all (fun w => decide (Fits (w.rows s.erase) d)) &&
      (redexAddresses s).all fun q => (step s q).any (audit pins d n))

private theorem at_window (pass : audit pins d fuel s = true) (ran : run s ps = some u)
    (hit : window u pins = some w) : Fits (w.rows u.erase) d := by
  have alive := viable_before (FiniteSourceHistory.reach_of_run ran) hit
  induction fuel generalizing s ps with
  | zero =>
    simp only [audit,alive,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.isEmpty_iff] at pass
    cases ps with
    | nil => cases ran; simpa [hit] using pass.1
    | cons p ps =>
      obtain ⟨_,fire,_⟩ := Option.bind_eq_some_iff.mp ran
      have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,fire⟩
      simp [pass.2] at mem
  | succ n ih =>
    simp only [audit,alive,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at pass
    cases ps with
    | nil => cases ran; simpa [hit] using pass.1
    | cons p ps =>
      obtain ⟨v,fire,rest⟩ := Option.bind_eq_some_iff.mp ran
      have next := pass.2 p (FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,fire⟩)
      exact ih (by simpa [fire] using next) rest (viable_before (FiniteSourceHistory.reach_of_run rest) hit)

theorem sound (hp : LampingCommonCut.ports g pair = some pins) (pass : audit pins d fuel (initial t) = true)
    (read : LampingResidualSocketMeaning.Observed t g pair xs) : Fits xs d := by
  obtain ⟨_,found,_,_,obs⟩ := read
  cases Option.some.inj (hp.symm.trans found)
  obtain ⟨u,ran,rest⟩ := Option.bind_eq_some_iff.mp obs
  obtain ⟨w,hit,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact at_window pass ran hit

end S8S10.PortOrigin.ResidualSocketAudit
