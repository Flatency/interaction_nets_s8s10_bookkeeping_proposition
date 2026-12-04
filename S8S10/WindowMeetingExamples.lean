import S8S10.SourceWindowEvidence
import S8S10.MeetingSourceWitness
import S8S10.OpenFrontPorts
import S8S10.ReferenceContinuation

namespace S8S10.PortOrigin.WindowMeetingExamples

open Development (Marked)
open Source (Addr)
open SourceWindowBinding (read probe inWindow)
open FiniteSourceHistory (Reach step)

theorem repeated_recorded (seen : RepeatedHistoryMeeting.Seen moves call part) :
    SourceWindowBinding.Recorded RepeatedSource.source moves [part] := by
  obtain ⟨saved,logged,mem⟩ := seen
  have legal := FiniteSourceHistory.log_legal (emit := RepeatedHistoryMeeting.emit call) moves RepeatedSource.initial
  rw [logged] at legal
  refine ⟨Option.isSome_iff_exists.mp legal.symm,?_⟩
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  obtain ⟨front,p,tail,before,after,eq,ran,beta,atEvent⟩ := (FiniteSourceHistory.mem_log_iff logged).mp mem
  unfold RepeatedHistoryMeeting.emit at atEvent
  split at atEvent
  · exact ⟨front,p,tail,before,after,p,eq,ran,beta,atEvent⟩
  · contradiction

def repeatedWire (call branch : Bool) : SourceWindowBinding.Wire :=
  ⟨⟨RepeatedSource.sharedInnerCut ++ [.fn,.body],[RepeatedSource.siteF call]⟩,
    RepeatedLocalHistory.occurrence branch,RepeatedLocalHistory.binder branch⟩

/-- The endpoint addresses are local to a saved contractum. The root mark
    still distinguishes the two dynamic invocations of the same lambda. -/
theorem repeated_read_calls (seen : RepeatedHistoryMeeting.Seen moves call part) (posCall negCall i j : Bool) :
    read RepeatedSource.source (some [part]) (some (RepeatedMeetings.expected .binder posCall i))
      (some (RepeatedMeetings.expected .body negCall j)) =
    some (if call == posCall && call == negCall && i == j then [repeatedWire call i] else []) := by
  obtain ⟨_,ok,hit⟩ := seen
  obtain ⟨_,cut,_,t,u,_,ran,fired,recorded⟩ := (FiniteSourceHistory.mem_log_iff ok).mp hit
  unfold RepeatedHistoryMeeting.emit at recorded
  split at recorded
  · rename_i key
    rw [RepeatedLocalHistory.subtree_after_step fired,RepeatedLocalHistory.contractumAt,
      RepeatedLocalHistory.event_shape (FiniteSourceHistory.reach_of_run ran) key] at recorded
    cases call <;> cases recorded <;> cases posCall <;> cases negCall <;> cases i <;> cases j <;> decide
  · contradiction

theorem repeated_read (seen : RepeatedHistoryMeeting.Seen moves call part) (i j : Bool) :
    read RepeatedSource.source (some [part]) (some (RepeatedMeetings.expected .binder call i))
      (some (RepeatedMeetings.expected .body call j)) =
    some (if i == j then [repeatedWire call i] else []) := by
  simpa using repeated_read_calls seen call call i j

def openWire (i j : Bool) : SourceWindowBinding.Wire :=
  ⟨⟨Source.originalY,[Source.outerSite i]⟩,(OpenLocalHistory.expected i j).occurrence,[]⟩

/-- Include both saved windows, even if the first is gone before the second
    is born. Port marks determine which of them contributes a lexical wire. -/
def openWindows (moves : List Addr) : Option (List Marked) := do
  return [(← OpenLocalHistory.window moves false).term,(← OpenLocalHistory.window moves true).term]

private def valid (s : Marked) : Bool :=
  [false,true].all fun owner => (OpenLocalHistory.shellWindow s owner).all fun w =>
    RepeatedLocalHistory.subtree s w.atPath == some w.term && [false,true].all fun i => [false,true].all fun j =>
      inWindow (OpenFrontPorts.positive i) (OpenFrontPorts.negative j) w.term ==
        (if owner == i then [openWire i j] else [])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : FiniteSourceHistory.check valid 12 OpenLocalHistory.initial = true := by decide +kernel

private theorem saved_event {moves : List Addr}
    (found : OpenLocalHistory.watch s i moves = some (some w)) :
    ∃ front p tail before after, moves = front ++ p :: tail ∧
      FiniteSourceHistory.run s front = some before ∧ step before p = some after ∧
      OpenLocalHistory.shellWindow after i = some w := by
  induction moves generalizing s with
  | nil => simp [OpenLocalHistory.watch] at found
  | cons p ps ih =>
    cases hs : step s p with
    | none => simp [OpenLocalHistory.watch,hs] at found
    | some t =>
      cases hl : OpenLocalHistory.watch t i ps with
      | none => simp [OpenLocalHistory.watch,hs,hl] at found
      | some later =>
        have carry (eq : later = some w) := ih (eq ▸ hl)
        have extend (eq : later = some w) : ∃ front q tail before after, p :: ps = front ++ q :: tail ∧
            FiniteSourceHistory.run s front = some before ∧ step before q = some after ∧
            OpenLocalHistory.shellWindow after i = some w := by
          obtain ⟨front,q,tail,before,after,hist,ran,beta,atWindow⟩ := carry eq
          exact ⟨p :: front,q,tail,before,after,by simp [hist],by simpa [FiniteSourceHistory.run,hs] using ran,
            beta,atWindow⟩
        by_cases birth : OpenLocalHistory.birth s p i = true
        · cases hw : OpenLocalHistory.shellWindow t i with
          | none => exact extend (by simpa [OpenLocalHistory.watch,hs,hl,birth,hw] using found)
          | some v =>
            obtain rfl : v = w := by simpa [OpenLocalHistory.watch,hs,hl,birth,hw] using found
            exact ⟨[],p,ps,s,t,rfl,rfl,hs,hw⟩
        · exact extend (by simpa [OpenLocalHistory.watch,hs,hl,birth] using found)

private theorem reach_step (path : Reach s t) (beta : step t p = some u) : Reach s u := by
  induction path with
  | refl => exact .cons beta (.refl _)
  | cons hs _ ih => exact .cons hs (ih beta)

private theorem frame_evidence (saved : OpenLocalHistory.window moves owner = some w) :
    (∃ front p tail before after, moves = front ++ p :: tail ∧
      FiniteSourceHistory.run OpenLocalHistory.initial front = some before ∧ step before p = some after ∧
      RepeatedLocalHistory.subtree after w.atPath = some w.term) ∧
    ∀ i j, inWindow (OpenFrontPorts.positive i) (OpenFrontPorts.negative j) w.term =
      (if owner == i then [openWire i j] else []) := by
  have logged : OpenLocalHistory.watch OpenLocalHistory.initial owner moves = some (some w) := by
    cases h : OpenLocalHistory.watch OpenLocalHistory.initial owner moves <;>
      simp_all [OpenLocalHistory.window]
  obtain ⟨front,p,tail,before,after,eq,ran,beta,atWindow⟩ := saved_event logged
  have reach := reach_step (FiniteSourceHistory.reach_of_run ran) beta
  have mem (b : Bool) : b ∈ [false,true] := by cases b <;> decide
  have hw := List.all_eq_true.mp (FiniteSourceHistory.check_sound checked reach) owner (mem owner)
  simp only [atWindow,Option.all_some] at hw
  simp only [Bool.and_eq_true] at hw
  obtain ⟨sub,cells⟩ := hw
  exact ⟨⟨front,p,tail,before,after,eq,ran,beta,beq_iff_eq.mp sub⟩,
    fun i j => beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp cells i (mem i)) j (mem j))⟩

theorem open_recorded (h : openWindows moves = some parts) :
    SourceWindowBinding.Recorded Source.openSource moves parts := by
  unfold openWindows at h
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have seen : OpenLocalHistory.Exposes moves := fun i => by cases i <;> simp [hw,hv]
  obtain ⟨last,ran,_⟩ := seen.legal
  refine ⟨⟨last,ran⟩,?_⟩
  intro part mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  all_goals
    first | obtain ⟨_,_,_,_,_,eq,r,b,sub⟩ := (frame_evidence hw).1; exact ⟨_,_,_,_,_,_,eq,r,b,sub⟩
          | obtain ⟨_,_,_,_,_,eq,r,b,sub⟩ := (frame_evidence hv).1; exact ⟨_,_,_,_,_,_,eq,r,b,sub⟩

theorem open_read (seen : OpenLocalHistory.Exposes moves) (i j : Bool) :
    read Source.openSource (openWindows moves) (some (OpenFrontPorts.positive i))
      (some (OpenFrontPorts.negative j)) = some [openWire i j] := by
  obtain ⟨w₀,h₀⟩ := Option.isSome_iff_exists.mp (seen false)
  obtain ⟨w₁,h₁⟩ := Option.isSome_iff_exists.mp (seen true)
  rw [openWindows,h₀,h₁]
  change some (inWindow _ _ w₀.term ++ (inWindow _ _ w₁.term ++ [])) = _
  rw [(frame_evidence h₀).2 i j,(frame_evidence h₁).2 i j]
  cases i <;> rfl

open Lineage (Input)
open FanResidualReplay (Exchanges Run endpoint residualId)

/-- Report the actual binding witness in each occupied cell of each table.
    The two sources may have retained different marked subtrees. -/
structure MeetingAgreement (I : Input) (leftSaved rightSaved : Option (List Marked))
    (l t : RefState) (p n p' n' : Nat) (d : Bool) (wire : Bool → Bool → SourceWindowBinding.Wire) : Prop where
  active : ActiveAt nativeSignature t.net p' n' .dupPos .dupNeg
  cells : ∀ i j, let result := some (if Patch.supports d i j then [wire i j] else [])
    probe I leftSaved l p n i j = result ∧ probe I rightSaved t p' n' i j = result

theorem MeetingAgreement.choices (m : MeetingAgreement I leftSaved rightSaved l t p n p' n' d wire) :
    BindingChoice.select (probe I leftSaved l p n) = some d ∧
    BindingChoice.select (probe I rightSaved t p' n') = some d :=
  ⟨SourceWindowBinding.select_routes d wire (fun i j => (m.cells i j).1),
    SourceWindowBinding.select_routes d wire (fun i j => (m.cells i j).2)⟩

private theorem compare (pre : Schedule.Steps (RefStep o) k ⟨I.net,[]⟩ a)
    (reg : FanNativeWires.Regular a.net) (edits : Exchanges I a xs ws ys)
    (run : Run I a xs l) (pair : ActiveAt nativeSignature l.net p n .dupPos .dupNeg)
    (left : ∀ i j, probe I leftSaved l p n i j = some (if Patch.supports d i j then [wire i j] else []))
    (fresh : ∀ i j, probe I rightSaved l p n i j = some (if Patch.supports d i j then [wire i j] else [])) :
    MeetingAgreement I leftSaved rightSaved l (endpoint I a ys) p n
      (residualId I a ws p) (residualId I a ws n) d wire := by
  obtain ⟨live,same⟩ := SourceWindowBinding.exchanged pre reg edits run pair
  exact ⟨live,fun i j => ⟨left i j,by rw [same,fresh]⟩⟩

/-- Recognize the call only on the original run. Any two finite source
    histories exposing that call supply the same diagonal lexical bindings. -/
theorem repeated_exchange (rows : List Development.Row)
    (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial a)
    (reg : FanNativeWires.Regular a.net)
    (edits : Exchanges { RepeatedEveryPrefix.sourceInput with rows } a xs ws ys)
    (run : Run { RepeatedEveryPrefix.sourceInput with rows } a xs l)
    (exposed : RepeatedRecognition.Exposes l p n call)
    (seen : RepeatedHistoryMeeting.Seen moves call part)
    (other : RepeatedHistoryMeeting.Seen moves' call part') :
    let I := { RepeatedEveryPrefix.sourceInput with rows }
    MeetingAgreement I (some [part]) (some [part']) l (endpoint I a ys) p n
      (residualId I a ws p) (residualId I a ws n) true (fun i _ => repeatedWire call i) := by
  obtain ⟨_,full⟩ := join_reference_runs pre run.actual
  have cells {moves part} (h : RepeatedHistoryMeeting.Seen moves call part) (i j : Bool) :
      probe { RepeatedEveryPrefix.sourceInput with rows } (some [part]) l p n i j =
        some (if Patch.supports true i j then [repeatedWire call i] else []) := by
    simp only [probe,Lineage.atPort_change_rows,Patch.supports_ann,
      (RepeatedEveryPrefix.ports_without_rows full exposed i).1,
      (RepeatedEveryPrefix.ports_without_rows full exposed j).2]
    exact repeated_read h i j
  exact compare pre reg edits run exposed.1 (cells seen) (cells other)

/-- Recognition of the first open crossing is required only on the left.
    Exchange transports the meeting, including cases where another crossing
    would have been visible earlier on the right. -/
theorem open_exchange (rows : List Development.Row)
    (pre : Schedule.Steps (RefStep o) k Trace.openStart a)
    (reg : FanNativeWires.Regular a.net)
    (edits : Exchanges { OpenFrontPorts.input with rows } a xs ws ys)
    (run : Run { OpenFrontPorts.input with rows } a xs l)
    (first : Trace.NoEarlierFan l) (pair : ActiveAt nativeSignature l.net p n .dupPos .dupNeg)
    (seen : OpenLocalHistory.Exposes moves) (other : OpenLocalHistory.Exposes moves') :
    let I := { OpenFrontPorts.input with rows }
    MeetingAgreement I (openWindows moves) (openWindows moves') l (endpoint I a ys) p n
      (residualId I a ws p) (residualId I a ws n) false openWire := by
  obtain ⟨_,full⟩ := join_reference_runs pre run.actual
  have cells {moves} (h : OpenLocalHistory.Exposes moves) (i j : Bool) :
      probe { OpenFrontPorts.input with rows } (openWindows moves) l p n i j =
        some (if Patch.supports false i j then [openWire i j] else []) := by
    simp only [probe,Lineage.atPort_change_rows,Patch.supports_comm,if_true,
      (OpenFrontPorts.ports full first pair i).1,(OpenFrontPorts.ports full first pair j).2]
    exact open_read h i j
  exact compare pre reg edits run pair (cells seen) (cells other)

end S8S10.PortOrigin.WindowMeetingExamples
