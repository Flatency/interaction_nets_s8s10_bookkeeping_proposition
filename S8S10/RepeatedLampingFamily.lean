import S8S10.LampingFamilyAccess
import S8S10.DynamicSourceCut
import S8S10.RepeatedHistoryMeeting
import S8S10.RepeatedCoverageFrontier

namespace S8S10.PortOrigin.RepeatedLampingFamily

open Lamping
open RepeatedSource (source afterOuter sharedInnerCut)
open RepeatedLocalHistory (underLambda binder occurrence)
open RepeatedRecognition (Exposes birthKey callKey)
open LampingProjection (encode direction AccessBinds FamilyAccess)

private theorem outer : Lambda.BetaAt (encode source) [] (encode afterOuter.erase) := ⟨_,_,rfl,rfl⟩
def first := Lambda.singleContraction outer

def cut (i : Bool) : Lambda.Path := (underLambda i).map direction
def original : Lambda.RedexOcc (encode source) :=
  ⟨sharedInnerCut.map direction,_,rfl,by trivial⟩

/-- Flatency's computation uses passive occurrence traces under the outer
    substitution. It receives only the single original redex address. -/
theorem copies : first.residualSet [original.val] = [cut false,cut true] := by decide

def runBoth (i : Bool) := FiniteSourceHistory.run afterOuter [underLambda i,underLambda (!i)]
def developed := (runBoth false).get (by decide)

theorem both_orders (i : Bool) : runBoth i = some developed := by cases i <;> decide

private theorem developed_eq : (Lambda.Marked.dev (Lambda.Marked.mark (first.residualSet [original.val])
    (encode afterOuter.erase))).erase = encode developed.erase := by decide

/-- Developing just one dynamic copy is a legitimate source beta. As a
    singleton selection it fails maximality at this very same prefix. -/
theorem singleton_incomplete (i : Bool) (one : Lambda.ParallelStep [cut i] (encode afterOuter.erase) t) :
    ¬ Lambda.CompleteFamilyStep (.single first) one := by
  intro partialFamily
  have present (i : Bool) : cut i ∈ first.residualSet [original.val] := by
    rw [copies]; cases i <;> simp
  let r (b : Bool) : Lambda.RedexOcc (encode afterOuter.erase) :=
    ⟨cut b,first.residualSet_valid _ (present b)⟩
  have whole := LampingProjection.residual_family first original (LampingProjection.developSelection _ _)
    (by rw [copies]; simp)
  have same := whole.same_family (r i) (r (!i)) (present i) (present (!i))
  have alias := List.mem_singleton.mp (partialFamily.maximal (r i) (r (!i)) (List.mem_singleton_self _) same)
  exact (show cut (!i) ≠ cut i by cases i <;> decide) alias

/-- Resolve the two physical parents in the source state immediately after
    the outer beta. No node number is used as a source address. -/
def physicalCutAt (s : Development.Marked) (r : RefState) (p n : Nat) : Option Source.Addr := do
  let key ← birthKey r.past p n
  DynamicSourceCut.locate s key

abbrev physicalCut := physicalCutAt afterOuter

theorem physical_cut (live : Exposes r p n i) : physicalCut r p n = some (underLambda i) := by
  simp only [physicalCut,physicalCutAt,live.2]
  cases i <;> decide

private theorem binding (i j k l : Bool) :
    Source.binderAt developed.erase (underLambda i ++ occurrence j) =
      some (underLambda k ++ binder l) ↔ i = k ∧ j = l := by
  cases i <;> cases j <;> cases k <;> cases l <;> decide

/-- Locate a copied lambda or the occurrence at its body socket by the
    full mark extracted from the physical auxiliary. A body need not
    always be a variable; the binding query checks the observed shape. -/
def pinAddress (r : RefState) (node : Nat) (bit : Bool) : Option Source.Addr := do
  let pin ← Lineage.atPort RepeatedEveryPrefix.sourceInput ⟨r⟩ node bit
  let copied := Lineage.inserted pin.request pin.target
  let mark := match pin.side with
    | .binder => copied
    | .body => {copied with origin := copied.origin ++ [.body]}
  SourceMarkWords.address? developed (SourceMarkWords.code mark)

theorem pins (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pair : Exposes r p n i) (j : Bool) :
    pinAddress r p j = some (underLambda i ++ binder j) ∧
    pinAddress r n j = some (underLambda i ++ occurrence j) := by
  simp only [pinAddress,(RepeatedEveryPrefix.ports_without_rows pre pair j).1,
    (RepeatedEveryPrefix.ports_without_rows pre pair j).2]
  cases i <;> cases j <;> decide

/-- Retrieve the actual source event from a supplied finite script. Its
    address can move after application of the callee. Resolve the physical
    meeting's parent marks in the state in which that event occurred. -/
theorem saved_cut (live : Exposes r p n i) (saved : RepeatedHistoryMeeting.Seen moves i part) :
    ∃ ps cut rest s u, moves = ps ++ cut :: rest ∧ FiniteSourceHistory.run RepeatedSource.initial ps = some s ∧
      physicalCutAt s r p n = some cut ∧ FiniteSourceHistory.step s cut = some u ∧
      RepeatedLocalHistory.subtree u cut = some part := by
  obtain ⟨_,log,mem⟩ := saved
  obtain ⟨ps,cut,rest,s,u,split,run,fire,emit⟩ := (FiniteSourceHistory.mem_log_iff log).mp mem
  unfold RepeatedHistoryMeeting.emit at emit
  split at emit <;> try contradiction
  rename_i named
  refine ⟨ps,cut,rest,s,u,split,run,?_,fire,emit⟩
  simp only [physicalCutAt,live.2]
  exact (DynamicSourceCut.locate_iff (FiniteSourceHistory.reach_of_run run)).mpr
    ⟨named,Option.isSome_iff_exists.mpr ⟨u,fire⟩⟩

def PinBinds (after_ : AG.ActualNet (AG.Boundary (encode source)))
    (row : RefState) (p : Nat) (col : RefState) (n : Nat) (l j : Bool) : Prop :=
  ∃ owner use, pinAddress row p l = some owner ∧ pinAddress col n j = some use ∧
    AccessBinds after_.net (.inl ()) use owner

theorem pin_binds_iff (matching : AG.Matches after_.net (.inl ()) (encode developed.erase))
    (left : Schedule.Steps (RefStep o) k RepeatedTrace.initial row) (r : Exposes row p n i)
    (right : Schedule.Steps (RefStep q) h RepeatedTrace.initial col) (s : Exposes col a b m) :
    PinBinds after_ row p col b l j ↔ i = m ∧ l = j := by
  simp [PinBinds,(pins left r l).1,(pins right s j).2,
    LampingProjection.accessBinds_iff _ _ matching,binding]
  exact and_congr eq_comm eq_comm

/-- The two dynamic cuts belong to one actual beta fibre. Query its
    successor using the four auxiliaries from independently scheduled
    S8S10 meetings. Mixed branches and mixed calls are tested as well. -/
theorem two_calls :
    ∃ before after_, FamilyAccess (encode source) (encode afterOuter.erase) (encode developed.erase)
      [cut false,cut true] before after_ ∧
      ∀ {o k row p n i q h col a b m}, Schedule.Steps (RefStep o) k RepeatedTrace.initial row →
        Exposes row p n i → Schedule.Steps (RefStep q) h RepeatedTrace.initial col → Exposes col a b m →
        physicalCut row p n = some (underLambda i) ∧ physicalCut col a b = some (underLambda m) ∧
        ∀ l j, PinBinds after_ row p col b l j ↔ i = m ∧ l = j := by
  have h := LampingProjection.realize_copies
    ((LampingProjection.index_scoped source 0).mpr RepeatedCoverageFrontier.closed)
    outer original (by change first.residualSet _ ≠ []; rw [copies]; simp)
  obtain ⟨before,after_,stage⟩ := h
  rw [show Lambda.singleContraction outer = first from rfl] at stage
  rw [developed_eq] at stage
  refine ⟨before,after_,copies ▸ stage,?_⟩
  intro o k row p n i q h col a b m left r right s
  exact ⟨physical_cut r,physical_cut s,fun _ _ => pin_binds_iff stage.after_matches left r right s⟩

/-- The source-history reader and the upstream physical successor give the
    same answer for every cell of every exposing native prefix. -/
theorem histories_agree :
    ∃ before after_, FamilyAccess (encode source) (encode afterOuter.erase) (encode developed.erase)
      [cut false,cut true] before after_ ∧
      ∀ {o k r p n i moves part}, Schedule.Steps (RefStep o) k RepeatedTrace.initial r →
        Exposes r p n i → RepeatedHistoryMeeting.Seen moves i part →
        (∀ l j, RepeatedHistoryMeeting.binding part r p n l j ↔ PinBinds after_ r p r n l j) ∧
        ∀ d, PreservesBinding (PinBinds after_ r p r n) d ↔ d = true := by
  obtain ⟨before,after_,stage,rows⟩ := two_calls
  refine ⟨before,after_,stage,?_⟩
  intro o k r p n i moves part pre live saved
  have same (l j : Bool) : RepeatedHistoryMeeting.binding part r p n l j ↔ PinBinds after_ r p r n l j := by
    rw [(rows pre live pre live).2.2,RepeatedHistoryMeeting.binding,
      RepeatedHistoryMeeting.physical_wires pre live saved]
    cases l <;> cases j <;> simp
  exact ⟨same,fun d => by simpa only [PreservesBinding,same] using
    RepeatedHistoryMeeting.requires_ann pre live saved d⟩

end S8S10.PortOrigin.RepeatedLampingFamily
