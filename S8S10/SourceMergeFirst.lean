import S8S10.SourceBranchMerge
import S8S10.SourceHistoryCompatibility

namespace S8S10.PortOrigin.SourceMergeFirst

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (run log firstEvent)
open SourceBranchMerge (CrossApart Interleave)
open SourceHistoryCompatibility (report Joint)

abbrev Reader (α : Type) := Bool → Addr → Marked → Marked → Option α

abbrev localEvents (read : Reader α) : SourceHistorySearch.Emit α :=
  fun i => SourceEventExchange.event (read i)

/-- When the prefix has not saved this row, an observation on the opposite
    branch must agree with the first projected value on its owner branch.
    A silent opposite branch satisfies this test for every owner report. -/
def Agree (read : Reader α) (view : Bool → α → β) (start : Marked) (front : List Addr)
    (s : Marked) (branch : Bool → List Addr) : Prop :=
  ∀ i, report (localEvents read) view start front i = none →
    ∀ w, report (localEvents read) view s (branch (!i)) i = some w →
      report (localEvents read) view s (branch i) i = some w

private theorem reversed (order : Interleave xs ys zs) : Interleave ys xs zs := by
  induction order with
  | nil => exact .nil
  | left x _ ih => exact .right x ih
  | right x _ ih => exact .left x ih

private theorem head_of_interleave {xs ys zs : List α} (order : Interleave xs ys zs) (f : α → β)
    (agree : ∀ w, ys.head?.map f = some w → xs.head?.map f = some w) :
    zs.head?.map f = xs.head?.map f := by
  cases order with
  | nil | left => rfl
  | right y => exact (agree (f y) rfl).symm

private theorem logged (emit : Marked → Addr → Marked → Option α) (legal : run s xs = some t) :
    ∃ ls, log emit s xs = some ls :=
  Option.isSome_iff_exists.mp ((FiniteSourceHistory.log_legal _ _).trans (by simp [legal]))

variable {start : Marked}

private theorem append_report (pre : run start front = some s)
    (saved : firstEvent (emit i) start front = some old) (events : log (emit i) s xs = some ls) :
    report emit view start (front ++ xs) i = (old <|> ls.head?).map (view i) := by
  rw [report,FiniteSourceHistory.firstEvent_append pre saved]
  simp [firstEvent,events]

variable {read : Reader α} {end_ : Bool → Marked} {branch : Bool → List Addr}

/-- Every interleaving preserves both earliest projected reports. This also
    preserves an absent row when both branches are silent. Use the identity
    projection to retain the entire marked observation. -/
theorem reports (pre : run start front = some s) (legal : ∀ i, run s (branch i) = some (end_ i))
    (apart : CrossApart (branch false) (branch true)) (order : Interleave (branch false) (branch true) zs)
    (agree : Agree read view start front s branch) (i : Bool) :
    report (localEvents read) view start (front ++ zs) i =
      report (localEvents read) view start (front ++ branch i) i := by
  have oriented : Interleave (branch i) (branch (!i)) zs := by
    cases i with
    | false => exact order
    | true => exact reversed order
  have disjoint : CrossApart (branch i) (branch (!i)) := by
    cases i with
    | false => exact apart
    | true => exact fun p hp q hq => ⟨(apart q hq p hp).2,(apart q hq p hp).1⟩
  obtain ⟨ls,left⟩ := logged (localEvents read i) (legal i)
  obtain ⟨rs,right⟩ := logged (localEvents read i) (legal (!i))
  obtain ⟨_,cs,_,_,_,merged,shuffle⟩ :=
    SourceBranchMerge.replay oriented disjoint (legal i) (legal (!i)) left right
  obtain ⟨prefixLog,prior⟩ := logged (localEvents read i) pre
  have before : firstEvent (localEvents read i) start front = some prefixLog.head? := by
    simp [firstEvent,prior]
  rw [append_report pre before merged,append_report pre before left]
  cases h : prefixLog.head? with
  | some _ => rfl
  | none =>
    have empty : report (localEvents read) view start front i = none := by simp [report,before,h]
    apply head_of_interleave shuffle
    simpa [report,firstEvent,left,right] using agree i empty

/-- Construct a witness for every order from the two individual runs and
    their observations, without requiring a legal or successful merged run. -/
theorem joint (pre : run start front = some s) (legal : ∀ i, run s (branch i) = some (end_ i))
    (apart : CrossApart (branch false) (branch true)) (order : Interleave (branch false) (branch true) zs)
    (agree : Agree read view start front s branch)
    (seen : ∀ i, (report (localEvents read) view start (front ++ branch i) i).isSome = true) :
    Joint (localEvents read) view start (fun i => front ++ branch i) (front ++ zs) := by
  intro i
  obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp (seen i)
  exact ⟨w,hit,(reports pre legal apart order agree i).trans hit⟩

/-- The exact-target search succeeds within the shared prefix length plus
    the two branch lengths. It can also stop at an earlier successful prefix. -/
theorem merge_succeeds [DecidableEq β] (view : Bool → α → β)
    (pre : run start front = some s) (legal : ∀ i, run s (branch i) = some (end_ i))
    (apart : CrossApart (branch false) (branch true)) (agree : Agree read view start front s branch)
    (seen : ∀ i, (report (localEvents read) view start (front ++ branch i) i).isSome = true) :
    (SourceHistoryCompatibility.merge (localEvents read) view start (fun i => front ++ branch i)
      (front.length + (branch false).length + (branch true).length)).isSome = true := by
  apply SourceHistoryCompatibility.merge_iff.mpr
  exact ⟨_,by simp [Nat.add_assoc],joint pre legal apart (Interleave.append ..) agree seen⟩

end S8S10.PortOrigin.SourceMergeFirst
