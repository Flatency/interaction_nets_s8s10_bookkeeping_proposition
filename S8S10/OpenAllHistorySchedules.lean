import S8S10.OpenEncounterHistory

namespace S8S10.PortOrigin.OpenAllHistorySchedules

open Source (Addr openSource)
open OpenEncounterHistory (Encounter locate)
open ProducerBindingTransport (Key key)
open FrontCopyFanHistory (compareRequests)
open OpenWindowFronts (normalize)
open IdentityOperandCells (mapCells)
open OpenLocalHistory (window innerFirst)
open OpenPlacementResult (closed)
open SourceTableSemantics (Reader Compatible Fires)
open Schedule (Steps Trace)
open LastSplitDecision (policy)

/-- A socket already present in the source needs only a legal continuation.
    For a copied lambda each script must expose the outer use assigned to it. -/
def Admits (plan : Encounter) (scripts : Bool → List Addr) : Prop :=
  match plan with
  | .socket _ => ∀ i, ∃ u, FiniteSourceHistory.run (FiniteSourceHistory.initial openSource) (scripts i) = some u
  | .column | .front _ => ∀ i, (window (scripts i) i).isSome = true

theorem admits_of_windows (plan : Encounter) (seen : ∀ i, (window (scripts i) i).isSome = true) : Admits plan scripts := by
  cases plan with
  | socket s => exact fun i => SourceSocketHistory.window_run (seen i)
  | column | front _ => exact seen

private theorem normalize_read (ok : Admits plan scripts)
    (ready : ∀ i j, (plan.reference g pair i j).isSome = true) :
    mapCells normalize (plan.read g pair scripts) = mapCells normalize (plan.reference g pair) := by
  cases plan with
  | socket s => exact congrArg (mapCells normalize) (SourceSocketHistory.saved s ok ready)
  | column | front _ => exact OpenEncounterHistory.normalized _ ready ok

/-- The matched completed execution is used only to prove that recognition
    succeeds and to audit the independently computed source decision. -/
theorem recognized (pre : Steps (RefStep compareRequests) k (refInit A openSource) r)
    (live : HistoryOracle.LiveFan r p n) :
    ∃ pair plan, key r p n = some pair ∧ locate r.initialNet pair = some plan ∧
      BindingChoice.select (plan.reference r.initialNet pair) = some (compareRequests r p n) := by
  obtain ⟨z,found,_⟩ := OpenPlacementResult.certificate A
  have full := LocalTerminalDriver.frames found
  have named (c) (mem : c ∈ TraceSourceJoin.contacts [] z.past.reverse) :
      (key c.state c.positive c.negative).isSome = true := by
    obtain ⟨_,_,name,_,_⟩ := OpenEncounterHistory.checked found mem
    simp [name]
  obtain ⟨c,mem,pair,there,here⟩ := ProducerScheduleCoverage.matches_live closed full
    (ReferenceDriver.sound found).2 named pre live
  obtain ⟨_,plan,donor,site,pick⟩ := OpenEncounterHistory.checked found mem
  cases Option.some.inj (there.symm.trans donor)
  obtain ⟨_,old⟩ := TraceSourceJoin.reached (.nil (s := refInit A openSource)) full c mem
  have base := (RefState.initialNet_steps pre).trans (RefState.initialNet_steps old).symm
  obtain ⟨active,bit⟩ := TraceContactCommit.realized full c mem
  have same := (OnePrincipalCorrespondence.waiting (side := .pos) closed pre old live active
    (ProducerBindingTransport.key_iff.mp here).1 (ProducerBindingTransport.key_iff.mp donor).1).2.trans bit
  exact ⟨_,plan,here,base ▸ site,by rw [base,same]; exact pick⟩

theorem observations (pick : BindingChoice.select (plan.reference g pair) = some b) (ok : Admits plan scripts) :
    mapCells normalize (plan.read g pair scripts) = mapCells normalize (plan.reference g pair) ∧
      BindingChoice.select (plan.read g pair scripts) = some b ∧
      ∀ d, PreservesBinding (BindingChoice.binding (plan.read g pair scripts)) d ↔ d = b := by
  have table := normalize_read ok ((BindingChoice.select_eq_some_iff ..).mp pick).1
  have selected := congrArg BindingChoice.select table
  simp only [IdentityOperandCells.select_mapCells,pick] at selected
  exact ⟨table,selected,((BindingChoice.select_eq_some_iff ..).mp selected).2⟩

/-- All effective placements. The producing sockets determine one query
    before either source script is supplied or the waiting fan is fired. -/
theorem every_site (pre : Steps (RefStep compareRequests) k (refInit A openSource) r) (live : HistoryOracle.LiveFan r p n) :
    ∃ pair plan, key r p n = some pair ∧ locate r.initialNet pair = some plan ∧
      ∀ xs ys, Admits plan xs → Admits plan ys →
        mapCells normalize (plan.read r.initialNet pair xs) = mapCells normalize (plan.read r.initialNet pair ys) ∧
        ∀ d, PreservesBinding (BindingChoice.binding (plan.read r.initialNet pair xs)) d ↔ d = compareRequests r p n := by
  obtain ⟨pair,plan,here,site,pick⟩ := recognized pre live
  exact ⟨pair,plan,here,site,fun _ _ left right =>
    ⟨(observations pick left).1.trans (observations pick right).1.symm,(observations pick left).2.2⟩⟩

def Read : Reader := fun t r p n xs rows =>
  t = openSource ∧ HistoryOracle.LiveFan r p n ∧ ∃ pair plan, key r p n = some pair ∧
    locate r.initialNet pair = some plan ∧ Admits plan (fun _ => xs) ∧ rows = plan.read r.initialNet pair (fun _ => xs)

theorem compatible : Compatible Read where
  named _ _ h _ := by
    obtain ⟨_,_,_,_,here,_⟩ := h
    simp [here]
  transport _ pre post _ active pos neg h := by
    obtain ⟨src,_,pair,plan,here,site,ok,rows⟩ := h
    obtain ⟨px,nx⟩ := ProducerBindingTransport.key_iff.mp here
    have base := (RefState.initialNet_steps post).trans (RefState.initialNet_steps pre).symm
    exact ⟨src,active,pair,plan,ProducerBindingTransport.key_iff.mpr
      ⟨pos.symm.trans px,neg.symm.trans nx⟩,base ▸ site,ok,base ▸ rows⟩
  agrees := by
    intro A t k r p n xs rows d _ pre h sel
    obtain ⟨rfl,live,pair,plan,here,site,ok,rfl⟩ := h
    obtain ⟨_,_,left,right,pick⟩ := recognized pre live
    cases Option.some.inj (left.symm.trans here)
    cases Option.some.inj (right.symm.trans site)
    exact Option.some.inj ((observations pick ok).2.1.symm.trans sel)

theorem local_exact (A : Placement) : SourceDecisionView.Exact Read (fun B t => B = A ∧ t = openSource)
    (LocalFanPatch.view policy) (LocalFanPatch.decision policy) := by
  obtain ⟨z,found,_,_,accept,_⟩ := OpenPlacementResult.certificate A
  have full := LocalTerminalDriver.frames found
  apply LocalFanPatch.exact_of_halt policy compatible closed (SourceTableSemantics.realize full ?_)
    ((ReferenceCertificate.stopped_iff ..).mpr (ReferenceDriver.sound found).2) accept
  intro c mem
  obtain ⟨pair,plan,here,site,pick⟩ := OpenEncounterHistory.checked found mem
  have ok := admits_of_windows plan (scripts := fun _ => innerFirst) OpenLocalHistory.orders_expose.1
  exact ⟨innerFirst,_,⟨rfl,(TraceContactCommit.realized full c mem).1,pair,plan,here,site,ok,rfl⟩,
    (observations pick ok).2.1⟩

/-- Same encounter on two native schedules and four independently chosen
    row histories. Only producer identity is compared across the executions. -/
theorem across (pre : Steps (RefStep compareRequests) k (refInit A openSource) r)
    (post : Steps (RefStep compareRequests) j (refInit A openSource) u)
    (one : HistoryOracle.LiveFan r p n) (two : HistoryOracle.LiveFan u a b)
    (same : ProducerBindingTransport.Same r p n u a b) :
    ∃ pair plan, key r p n = some pair ∧ key u a b = some pair ∧
      locate r.initialNet pair = some plan ∧ locate u.initialNet pair = some plan ∧
      ∀ xs ys, Admits plan xs → Admits plan ys →
        mapCells normalize (plan.read r.initialNet pair xs) = mapCells normalize (plan.read u.initialNet pair ys) ∧
          compareRequests r p n = compareRequests u a b := by
  obtain ⟨pair,l,rh⟩ := same
  obtain ⟨_,plan,hp,hg,pick⟩ := recognized pre one
  cases Option.some.inj (hp.symm.trans l)
  obtain ⟨_,other,hn,hs,pick'⟩ := recognized post two
  cases Option.some.inj (hn.symm.trans rh)
  have base := (RefState.initialNet_steps pre).trans (RefState.initialNet_steps post).symm
  rw [←base] at hs pick'
  cases Option.some.inj (hs.symm.trans hg)
  refine ⟨_,_,l,rh,hg,base ▸ hg,?_⟩
  intro xs ys sx sy
  rw [←base]
  exact ⟨(observations pick sx).1.trans (observations pick' sy).1.symm,Option.some.inj (pick.symm.trans pick')⟩

end S8S10.PortOrigin.OpenAllHistorySchedules
