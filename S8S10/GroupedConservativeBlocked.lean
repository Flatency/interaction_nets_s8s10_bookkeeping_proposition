import S8S10.GroupedConservativeGap

namespace S8S10.PortOrigin.GroupedConservativeBlocked

open GroupedConservativeAudit (seed g atStep)
open GroupedConservativeGap (pos neg missing pair window_choice)
open GroupedSelfLive (src closed nf)
open SourceReportSchedules (reader Selects)
open SourceTableSemantics (Fires Justifies)
open GroupedResidualReports (interpretation)
open FrontCopyFanHistory (compareRequests)
open ProducerBindingTransport (key)
open Schedule (Trace Steps MaximalRun Unlabelled Terminal)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

/-- Postpone the two meetings without affecting any other active pair. -/
def next (r : RefState) : Option RefState := do
  let m ← (First.moves r.net).find? (fun m => m.i != 84 && m.i != 88)
  let rhs ← nativeRhs (compareRequests r m.i m.j) m.a m.b
  return ⟨contract nativeSignature r.net m.i m.j m.a m.b rhs,frameOf compareRequests r m.i m.j m.a m.b :: r.past⟩

private theorem edge (hit : next r = some s) : RefStep compareRequests r s := by
  obtain ⟨m,mem,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rhs,rule,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  exact ⟨_,RefFire.fire ((First.mem_moves r.net _).mp (List.mem_of_find?_eq_some mem)) rule⟩

def tick (r : RefState) := (next r).getD r
def after (n : Nat) := Nat.repeat tick n (atStep 39)
abbrev stop := after 16
abbrev frames := stop.past.reverse

private theorem advances (n : Nat) : ∃ k, Steps (RefStep compareRequests) k (atStep 39) (after n) := by
  induction n with
  | zero => exact ⟨0,.nil⟩
  | succ n ih =>
    obtain ⟨k,pre⟩ := ih
    change ∃ k, Steps _ k _ ((next (after n)).getD (after n))
    cases h : next (after n) with
    | none => exact ⟨k,pre⟩
    | some s =>
      have e := pre.snoc (edge h)
      exact ⟨k+1,e⟩

private theorem native : Trace (RefFire compareRequests) frames seed stop := by
  obtain ⟨_,tail_⟩ := advances 16
  obtain ⟨fs,t,_⟩ := tail_.labels
  have path := (GroupedConservativeAudit.raw 39).append t
  rw [show frames = GroupedConservativeAudit.frames 39 ++ fs by simp [frames,FixedReference.past_of_trace path,seed,refInit]]
  exact path

private def known (c : SourceHistoryJoin.Contact) :=
  let k := key c.state c.positive c.negative
  (k == some GroupedConservativeAudit.first && !c.answer) ||
    ([GroupedConservativeGap.WindowSite.left,.right,.nested,.final_].any (fun z => k == some (pair z)) && c.answer)

theorem legal : Trace (Fires (reader interpretation) src) frames seed stop := by
  apply SourceTableSemantics.realize native
  have yes : (TraceSourceJoin.contacts [] frames).all known = true := by decide +kernel
  intro c mem
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil native c mem
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp yes c mem) with one | later
  · obtain ⟨id,bit⟩ := Bool.and_eq_true_iff.mp one
    rw [SharedInputGraphSpec.named _ (beq_iff_eq.mp id),RefState.initialNet_of_steps pre]
    exact GroupedConservativeAudit.first_choice.mpr (by simpa using bit)
  · obtain ⟨any_,bit⟩ := Bool.and_eq_true_iff.mp later
    obtain ⟨z,_,id⟩ := List.any_eq_true.mp any_
    rw [SharedInputGraphSpec.named _ (beq_iff_eq.mp id),RefState.initialNet_of_steps pre]
    exact (window_choice z).mpr bit

theorem named (b : Bool) : key stop (pos b) (neg b) = some (missing b) := by cases b <;> decide +kernel

theorem remaining : First.moves stop.net = [⟨84,97,.dupPos,.dupNeg⟩,⟨88,101,.dupPos,.dupNeg⟩] := by decide +kernel
theorem live (b : Bool) : HistoryOracle.LiveFan stop (pos b) (neg b) := by cases b <;> decide +kernel

private theorem terminal_of (R : SourceTableSemantics.Reader) (off : ∀ b d, ¬ Justifies R src stop (pos b) (neg b) d) :
    Terminal (Unlabelled (Fires R src)) stop := by
  rintro _ ⟨_,⟨d,edge⟩,why⟩
  cases edge with
  | @fire i j a nTag rhs active rule =>
    have mem := (First.mem_moves stop.net ⟨i,j,a,nTag⟩).mpr active
    rw [remaining] at mem
    rcases List.mem_cons.mp mem with h | h
    · cases h
      exact off false d (why d rfl)
    · cases List.mem_singleton.mp h
      exact off true d (why d rfl)

theorem deadlock : MaximalRun (Unlabelled (Fires (reader interpretation) src)) seed (some (55,stop)) := by
  refine .finite ((show frames.length = 55 by decide +kernel) ▸ legal.steps) (terminal_of _ ?_)
  intro b d
  rw [SharedInputGraphSpec.named _ (named b),RefState.initialNet_of_steps native.steps]
  exact GroupedConservativeGap.source_gap b d

theorem body_deadlock : MaximalRun (Unlabelled (Fires (reader BodyReportExtension.meaning) src)) seed (some (55,stop)) := by
  refine .finite ((show frames.length = 55 by decide +kernel) ▸ (BodyReportExtension.trace closed legal).steps) (terminal_of _ ?_)
  intro b d
  rw [SharedInputGraphSpec.named _ (named b),RefState.initialNet_of_steps native.steps]
  rintro ⟨_,_,rd,_⟩
  exact GroupedConservativeGap.body_no_report b rd

private def stamp (c : SourceHistoryJoin.Contact) := (c.state.past.length,c.positive,c.negative,c.answer)

/-- The comparison oracle can complete after the two missing choices.
    This certificate records the underlying uncoloured trace separately. -/
theorem native_comparison :
    (TraceSourceJoin.contacts [] (GroupedConservativeAudit.frames 61)).map stamp =
      [(20,50,11,false),(21,63,54,true),(22,62,55,true),(38,80,93,true),
       (39,84,97,true),(40,88,101,true),(54,32,64,true)] ∧
    (GroupedConservativeAudit.frames 61).length = 61 ∧ NoActivePair nativeSignature (atStep 61).net ∧
    Readback.graphRoot? (graphOf (atStep 61).net) = some nf := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  apply (ref_terminal_iff compareRequests _).mp
  apply ReferenceDriver.next_none.mp
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

open LineageRootObservation (Cursor visit read)
/-- A failed required visit is a certificate for every larger read fuel. -/
def blocked [DecidableEq K] (g : Net Tag) (keys : Nat → Option K) : Nat → Cursor K → Bool
  | 0,_ => false
  | n+1,c =>
    match visit g keys c with
    | none => true
    | some (.var _) => false
    | some (.lam t) | some (.hop t) => blocked g keys n t
    | some (.app f a) => blocked g keys n f || blocked g keys n a

theorem blocked_sound [DecidableEq K] {g : Net Tag} {keys : Nat → Option K} (cert : blocked g keys k c = true) :
    ∀ fuel, read g keys fuel c = none := by
  induction k generalizing c with
  | zero => contradiction
  | succ k ih =>
    intro fuel
    cases fuel with
    | zero => rfl
    | succ fuel =>
      cases v : visit g keys c with
      | none => simp [LineageRootObservation.read,v]
      | some node =>
        cases node <;> simp only [blocked,v] at cert <;> simp only [LineageRootObservation.read,v]
        case var => contradiction
        case lam => simp [ih cert fuel]
        case hop => exact ih cert fuel
        case app =>
          rcases Bool.or_eq_true_iff.mp cert with a | b
          · simp [ih a fuel]
          · simp [ih b fuel]

/-- A syntactically required endpoint gets stuck before consulting a fan key. -/
def stoppedVisit (g : Net Tag) : Nat → Endpoint → Bool
  | 0,_ => false
  | n+1,e =>
    match Readback.view g e with
    | .abstraction k => stoppedVisit g n (.port k 2)
    | .application f a => stoppedVisit g n f || stoppedVisit g n a
    | .stuck => match Readback.mate g e with
      | some (.port _ 0) => false
      | _ => true
    | _ => false

theorem stoppedVisit_blocks [DecidableEq K] {g : Net Tag} (keys : Nat → Option K) (env : List Nat) (context : FanContext.Context K)
    (failed : stoppedVisit g n e = true) : blocked g keys n ⟨env,context,e⟩ = true := by
  induction n generalizing env context e with
  | zero => contradiction
  | succ n ih =>
    cases seen : Readback.view g e <;> simp only [stoppedVisit,seen] at failed <;> try contradiction
    case abstraction k => simpa [blocked,LineageRootObservation.visit,seen] using ih (k :: env) context failed
    case application f a =>
      simp only [blocked,LineageRootObservation.visit,seen]
      rcases Bool.or_eq_true_iff.mp failed with left | right
      · simp [ih env context left]
      · simp [ih env context right]
    case stuck =>
      cases mate : Readback.mate g e with
      | none => simp [blocked,LineageRootObservation.visit,seen,mate]
      | some p =>
        cases p with
        | pin => simp [blocked,LineageRootObservation.visit,seen,mate]
        | port m slot =>
          cases slot with
          | zero => simp [mate] at failed
          | succ j => simp [blocked,LineageRootObservation.visit,seen,mate]

private theorem no_denotation_of (r : RefState)
    (bare : Readback.graphRoot? (graphOf r.net) = none)
    (together : SoleFanAncestry.separate r.past = false)
    (failed : stoppedVisit r.net 4 (.pin 0) = true)
    (t : Term) : ¬ ResidualRequestReadback.observation.denotes r t := by
  change ¬ RetainedRoot.atRoot (graphOf r.net) (IntervalRoot.shared ResidualRequestAlignment.keyAt r) t
  simp only [RetainedRoot.atRoot,bare,IntervalRoot.shared,together,Bool.false_eq_true,if_false]
  rintro ⟨fuel,hit⟩
  have no := blocked_sound (stoppedVisit_blocks (ResidualRequestAlignment.keyAt r) [] (fun _ => []) failed) fuel
  exact Option.noConfusion (no.symm.trans hit)

theorem no_denotation (t : Term) : ¬ ResidualRequestReadback.observation.denotes stop t :=
  no_denotation_of stop (by decide +kernel) (by decide +kernel) (by decide +kernel) t

end S8S10.PortOrigin.GroupedConservativeBlocked
