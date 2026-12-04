import S8S10.ForkChainReplay

namespace S8S10.PortOrigin.SourceCoverageTrace

open Schedule (Steps Trace)
open ForkChainSpec (Supported query oracle)
open FrontCopyFanHistory (compareRequests)
open GroupedReferenceProjection (charge)

/-- A native interaction with independent evidence for its actual fan
    decision. Ordinary steps have no source-evidence obligation. -/
def Checked (t : Term) (r : RefState) (f : Frame) (u : RefState) : Prop :=
  (∃ prior, RefFire prior r f u) ∧
    ∀ b, f.action.pairing = some b → Supported t r f.positiveId f.negativeId b

/-- Zero-based offset of the first fan commitment at which all source
    observers are silent. The test asks only whether a witness exists. -/
def firstGap (past : List Frame) : List Frame → Option Nat
  | [] => none
  | f :: fs =>
    if f.action.pairing.isSome &&
        (query HistoryOracle.witness ⟨f.before,past⟩ f.positiveId f.negativeId).isNone then some 0
    else (firstGap (f :: past) fs).map Nat.succ

theorem candidate_bit (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) (evidence : Supported t r p n b) : compareRequests r p n = b := by
  rcases evidence with (old | residual) | chain
  · exact ((IdentityForkOracle.combined_answer HistoryOracle.witness ct pre).mp
      ((SourceHistoryCompletion.combined_iff HistoryOracle.witness ct pre).mpr old)).2
  · exact (ThreeUseSourceCompletion.residual_sound ct pre live
      (ThreeUseSourceCompletion.residual_iff.mpr residual)).2.1
  · have hit := (ForkChainSpec.chain_iff ct pre).mpr chain
    obtain ⟨m,loc,_⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨ans,localBit⟩ := ForkChainMeeting.classified ct pre loc
    exact localBit.trans (Option.some.inj (ans.symm.trans hit))

private theorem switched (edge : Checked t r f u) (other : Oracle)
    (agree : ∀ i j b, HistoryOracle.LiveFan r i j → Supported t r i j b → other r i j = b) :
    RefFire other r f u := by
  obtain ⟨⟨o,step⟩,evidence⟩ := edge
  cases step with
  | @fire i j a b rhs active patch =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan
      have eq := agree i j (o r i j) active (evidence _ rfl)
      simpa only [frameOf,eq] using (RefFire.fire (oracle := other) active (eq ▸ patch))
    · exact FixedReference.switch_nonfan (.fire active patch) (by simp [frameOf,actionOf,fan]) other

/-- Replay a checked suffix from a reachable candidate state under any
    source developments and any totalization, even if the earlier prefix
    used a different oracle. -/
theorem replay (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (Checked t) fs r u) (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s)
    (fallback : Oracle) : Trace (RefFire (oracle provide fallback)) fs r u := by
  induction path generalizing k with
  | nil => exact .nil
  | cons step _ ih =>
    have native := switched step compareRequests (fun _ _ _ => candidate_bit ct pre)
    exact .cons (switched step _ (fun _ _ _ _ => ForkChainSpec.oracle_of_supported provide ct pre))
      (ih (pre.snoc ⟨_,native⟩))

private theorem one (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (edge : RefFire compareRequests r f u) :
    Checked t r f u ↔ (f.action.pairing.isSome &&
      (query HistoryOracle.witness r f.positiveId f.negativeId).isNone) = false := by
  cases edge with
  | @fire i j a b rhs active patch =>
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan
      change _ ↔ (true && (query HistoryOracle.witness r i j).isNone) = false
      cases ans : query HistoryOracle.witness r i j with
      | none =>
        refine ⟨fun h => ?_,by simp⟩
        have found := (ForkChainSpec.query_iff HistoryOracle.witness ct pre).mpr (h.2 _ rfl)
        change query HistoryOracle.witness r i j = some _ at found
        rw [ans] at found
        contradiction
      | some d =>
        have src := (ForkChainSpec.query_iff HistoryOracle.witness ct pre).mp ans
        have bit := candidate_bit ct pre active src
        refine ⟨fun _ => rfl,fun _ => ⟨⟨_,.fire active patch⟩,?_⟩⟩
        intro b action
        exact (bit.symm.trans (Option.some.inj action)) ▸ src
    · have off : (frameOf compareRequests r i j a b).action.pairing = none := by simp [frameOf,actionOf,fan]
      exact ⟨fun _ => by simp [off],fun _ => ⟨⟨_,.fire active patch⟩,fun b h => by simp [off] at h⟩⟩

private theorem checked_no_gap (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (Checked t) fs r u) : firstGap r.past fs = none := by
  induction path generalizing k with
  | nil => rfl
  | @cons r f v fs u checked _ ih =>
    have edge := switched checked compareRequests (fun _ _ _ => candidate_bit ct pre)
    have before : f.before = r.net := by cases edge; rfl
    have after_ : v.past = f :: r.past := by cases edge; rfl
    have ok := (one ct pre edge).mp checked
    simp only [firstGap,before,ok,Bool.false_eq_true,if_false,← after_,ih (pre.snoc ⟨_,edge⟩),Option.map_none]

theorem gap_none (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u) : firstGap r.past fs = none ↔ Trace (Checked t) fs r u := by
  refine ⟨?_,checked_no_gap ct pre⟩
  induction path generalizing k with
  | nil => exact fun _ => .nil
  | @cons r f v fs u edge tail ih =>
    have before : f.before = r.net := by cases edge; rfl
    have after_ : v.past = f :: r.past := by cases edge; rfl
    have state : (⟨f.before,r.past⟩ : RefState) = r := by rw [before]
    have next := ih (pre.snoc ⟨_,edge⟩)
    rw [firstGap,state,← after_]
    split <;> rename_i test
    · simp
    · simp only [Option.map_eq_none_iff]
      exact fun rest => .cons ((one ct pre edge).mpr (Bool.eq_false_iff.mpr test)) (next rest)

/-- A reported gap is a live fan pair in the supplied execution. Every
    earlier frame is certified. No evidence in the combined source relation
    supports either bit at this pair, regardless of the source development. -/
theorem gap_at (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u) (gap : firstGap r.past fs = some index) :
    ∃ earlier s f v tail, fs = earlier ++ f :: tail ∧ earlier.length = index ∧
      Trace (Checked t) earlier r s ∧ RefFire compareRequests s f v ∧
      Trace (RefFire compareRequests) tail v u ∧ HistoryOracle.LiveFan s f.positiveId f.negativeId ∧
      ¬ ∃ b, Supported t s f.positiveId f.negativeId b := by
  induction path generalizing k index with
  | nil => contradiction
  | @cons r f v fs u edge tail ih =>
    have before : f.before = r.net := by cases edge; rfl
    have after_ : v.past = f :: r.past := by cases edge; rfl
    have state : (⟨f.before,r.past⟩ : RefState) = r := by rw [before]
    rw [firstGap,state,← after_] at gap
    split at gap <;> rename_i test
    · obtain rfl := Option.some.inj gap
      obtain ⟨fan,miss⟩ := Bool.and_eq_true_iff.mp test
      have live : HistoryOracle.LiveFan r f.positiveId f.negativeId := by
        cases edge with
        | @fire i j a b rhs active patch =>
          by_cases both : a = .dupPos ∧ b = .dupNeg
          · obtain ⟨rfl,rfl⟩ := both
            exact active
          · simp [frameOf,actionOf,both] at fan
      refine ⟨[],r,f,v,fs,rfl,rfl,.nil,edge,tail,live,?_⟩
      rintro ⟨b,src⟩
      simp [(ForkChainSpec.query_iff HistoryOracle.witness ct pre).mpr src] at miss
    · obtain ⟨j,off,rfl⟩ := Option.map_eq_some_iff.mp gap
      obtain ⟨xs,s,e,w,ys,eq,len,ok,step,last,live,absent⟩ := ih (pre.snoc ⟨_,edge⟩) off
      exact ⟨f :: xs,s,e,w,ys,congrArg (f :: ·) eq,congrArg Nat.succ len,
        .cons ((one ct pre edge).mpr (Bool.eq_false_iff.mpr test)) ok,step,last,live,absent⟩

/-- At an unsupported live site the two constant fallbacks produce distinct
    native frames at the *same* principals. This does not assert that both
    resulting wirings preserve lambda binding. -/
theorem missing_choices (ct : t.Closed) (pre : Steps (RefStep prior) k (refInit A t) r)
    (live : HistoryOracle.LiveFan r p n) (missing : ¬ ∃ b, Supported t r p n b)
    (provide : (s : HistoryOracle.Site) → HistoryOracle.Observation s) (b : Bool) :
    ∃ f u, RefFire (oracle provide (fun _ _ _ => b)) r f u ∧ f.positiveId = p ∧
      f.negativeId = n ∧ f.action.pairing = some b := by
  have none_ : query provide r p n = none := by
    cases res : query provide r p n with
    | none => rfl
    | some d => exact (missing ⟨d,(ForkChainSpec.query_iff provide ct pre).mp res⟩).elim
  let o := oracle provide (fun _ _ _ => b)
  obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl (o r p n))
  exact ⟨_,_,RefFire.fire (oracle := o) live rule,rfl,rfl,by simp [frameOf,actionOf,o,oracle,none_]⟩

/-- Recover the actual charges and a native history from a quotient schedule.
    Successful scans replay under every completion of the source oracle.
    A failing scan returns a certified strict prefix of that same schedule. -/
theorem physical (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode r)) target) :
    ∃ fs u, Trace (RefFire compareRequests) fs r u ∧ cs = fs.map charge ∧
      graphOf (FrontCopyReplay.decode u) = target ∧
      (∀ fuel, FrontCopyTerminal.atFuel u fuel = GroupedKeyedObservation.atFuel target fuel) ∧
      (∀ term, AmbientCopySpec.reference.denotes u term ↔ AmbientCopySpec.physical target term) ∧
      (firstGap r.past fs = none → ∀ provide fallback, Trace (RefFire (oracle provide fallback)) fs r u) ∧
      ∀ i, firstGap r.past fs = some i →
        ∃ xs s f v ys, fs = xs ++ f :: ys ∧ xs.length = i ∧ Trace (Checked t) xs r s ∧
          RefFire compareRequests s f v ∧ Trace (RefFire compareRequests) ys v u ∧
          HistoryOracle.LiveFan s f.positiveId f.negativeId ∧ ¬ ∃ b, Supported t s f.positiveId f.negativeId b := by
  obtain ⟨fs,u,native,cost,net,bounded,_⟩ := FrontCopyPrefixRead.lift ct pre path
  exact ⟨fs,u,native,cost,net,bounded,fun _ => net ▸ Iff.rfl,
    fun ok => replay ct pre ((gap_none ct pre native).mp ok),fun _ => gap_at ct pre native⟩

end S8S10.PortOrigin.SourceCoverageTrace
