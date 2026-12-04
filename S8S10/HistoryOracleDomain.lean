import S8S10.ReferenceSource
import S8S10.RepeatedBinderPorts
import S8S10.RepeatedIdentityPorts
import S8S10.RepeatedGridPorts

namespace S8S10.PortOrigin.HistoryOracle

inductive Site
  | repeated (call : Bool)
  | binderCross
  | openCut
  | outerIdentity
  | useGrid (use : Bool)
  deriving DecidableEq, Repr

abbrev LiveFan (r : RefState) (p n : Nat) :=
  ActiveAt nativeSignature r.net p n .dupPos .dupNeg

private instance (r p n) : Decidable (LiveFan r p n) := by
  unfold LiveFan ActiveAt Net.HasWire
  infer_instance

def Site.start : Site → RefState
  | .repeated _ | .binderCross | .outerIdentity | .useGrid _ => RepeatedTrace.initial
  | .openCut => Trace.openStart

def Site.exposed : Site → RefState → Nat → Nat → Prop
  | .repeated i, r, p, n => RepeatedRecognition.Exposes r p n i
  | .binderCross, r, p, n => LiveFan r p n ∧ RepeatedBinderPorts.matches r p n = true
  | .openCut, r, p, n => LiveFan r p n ∧ Trace.NoEarlierFan r

  | .outerIdentity, r, p, n => LiveFan r p n ∧
      RepeatedRecognition.birthKey r.past p n = some RepeatedIdentityPorts.key
  | .useGrid j, r, p, n => LiveFan r p n ∧ RepeatedGridPorts.matchesAt r p n j = true

/-- A domain of located meetings, independently of the earlier fan answers. -/
def Located (site : Site) (r : RefState) (p n : Nat) : Prop :=
  (∃ o k, Schedule.Steps (RefStep o) k site.start r) ∧ site.exposed r p n

private def eligible (s : Site) (r : RefState) (p n : Nat) : Prop :=
  r.initialNet = s.start.net ∧ s.exposed r p n

private instance (s r p n) : Decidable (eligible s r p n) := by
  unfold eligible
  cases s with
  | repeated i =>
    change Decidable (_ ∧ LiveFan r p n ∧ RepeatedRecognition.birthKey r.past p n = some _)
    infer_instance
  | binderCross =>
    change Decidable (_ ∧ LiveFan r p n ∧ RepeatedBinderPorts.matches r p n = true)
    infer_instance
  | openCut =>
    have : Decidable (Trace.NoEarlierFan r) := decidable_of_iff
      (Trace.noEarlierFanB r = true) Trace.noEarlierFanB_iff
    change Decidable (_ ∧ LiveFan r p n ∧ Trace.NoEarlierFan r)
    infer_instance

  | outerIdentity =>
    change Decidable (_ ∧ LiveFan r p n ∧ RepeatedRecognition.birthKey r.past p n = some _)
    infer_instance
  | useGrid j =>
    change Decidable (_ ∧ LiveFan r p n ∧ RepeatedGridPorts.matchesAt r p n j = true)
    infer_instance

private def sites : List Site :=
  [.repeated false, .repeated true, .binderCross, .openCut, .outerIdentity, .useGrid false, .useGrid true]

/-- Inspect only structural and parent-origin tests at each registered site.
    On real histories the tests are disjoint; list order cannot break ties. -/
def locate (r : RefState) (p n : Nat) : Option Site :=
  sites.find? fun s => decide (eligible s r p n)

private theorem eligible_iff (path : Schedule.Steps (RefStep o) k ⟨g, []⟩ r) :
    eligible s r p n ↔ Located s r p n := by
  constructor
  · rintro ⟨eq, exposed⟩
    have same : g = s.start.net := (RefState.initialNet_of_steps path).symm.trans eq
    rw [same] at path
    refine ⟨⟨o,k,?_⟩,exposed⟩
    cases s <;> exact path
  · rintro ⟨⟨o',k',pre⟩,exposed⟩
    refine ⟨?_,exposed⟩
    cases s <;> exact RefState.initialNet_of_steps pre

private theorem cross_not_call (a : Located (.repeated i) r p n) (b : Located .binderCross r p n) :
    False := by
  obtain ⟨⟨_,_,pre⟩,pair⟩ := a
  have body := (RepeatedEveryPrefix.ports_without_rows pre pair false).2
  rw [RepeatedBinderPorts.negative_not_front b.2.2 false] at body
  contradiction

private theorem distinct_start (a : Located s r p n) (b : Located t r p n)
    (diff : s.start.net ≠ t.start.net) : False := by
  obtain ⟨_,_,path⟩ := a.1
  obtain ⟨_,_,path'⟩ := b.1
  have left : r.initialNet = s.start.net := by cases s <;> exact RefState.initialNet_of_steps path
  have right : r.initialNet = t.start.net := by cases t <;> exact RefState.initialNet_of_steps path'
  exact diff (left.symm.trans right)

private theorem identity_not_call (a : Located .outerIdentity r p n) (b : Located (.repeated i) r p n) :
    False := by
  have bad := Option.some.inj (a.2.2.symm.trans b.2.2)
  cases i <;> contradiction

private theorem identity_not_cross (a : Located .outerIdentity r p n) (b : Located .binderCross r p n) :
    False := by
  obtain ⟨⟨_,_,pre⟩,pair⟩ := a
  have body := (RepeatedIdentityPorts.ports pre pair.2 false).2
  rw [RepeatedBinderPorts.negative_not_front b.2.2 false] at body
  contradiction

private theorem identity_not_grid (a : Located .outerIdentity r p n) (b : Located (.useGrid j) r p n) :
    False := by
  obtain ⟨⟨_,_,pre⟩,pair⟩ := a
  have body := (RepeatedIdentityPorts.ports pre pair.2 false).2
  rw [RepeatedGridPorts.negative_not_front b.2.2 false] at body
  contradiction

private theorem call_not_grid (a : Located (.repeated i) r p n) (b : Located (.useGrid j) r p n) :
    False := by
  obtain ⟨⟨_,_,pre⟩,pair⟩ := a
  have body := (RepeatedEveryPrefix.ports_without_rows pre pair false).2
  rw [RepeatedGridPorts.negative_not_front b.2.2 false] at body
  contradiction

theorem Located.unique (a : Located s r p n) (b : Located t r p n) : s = t := by
  cases s <;> cases t
  · exact congrArg Site.repeated (RepeatedRecognition.unique_call a.2 b.2)
  · exact False.elim (cross_not_call a b)
  · exact False.elim (distinct_start b a RefState.open_ne_repeated)
  · exact False.elim (identity_not_call b a)
  · exact False.elim (call_not_grid a b)
  · exact False.elim (cross_not_call b a)
  · rfl
  · exact False.elim (distinct_start b a RefState.open_ne_repeated)
  · exact False.elim (identity_not_cross b a)
  · exact False.elim (RepeatedGridPorts.not_binder_cross b.2.2 a.2.2)
  · exact False.elim (distinct_start a b RefState.open_ne_repeated)
  · exact False.elim (distinct_start a b RefState.open_ne_repeated)
  · rfl
  · exact False.elim (distinct_start a b RefState.open_ne_repeated)
  · exact False.elim (distinct_start a b RefState.open_ne_repeated)
  · exact False.elim (identity_not_call a b)
  · exact False.elim (identity_not_cross a b)
  · exact False.elim (distinct_start b a RefState.open_ne_repeated)
  · rfl
  · exact False.elim (identity_not_grid a b)
  · exact False.elim (call_not_grid b a)
  · exact False.elim (RepeatedGridPorts.not_binder_cross a.2.2 b.2.2)
  · exact False.elim (distinct_start b a RefState.open_ne_repeated)
  · exact False.elim (identity_not_grid b a)
  · exact congrArg Site.useGrid (RepeatedGridPorts.unique_use a.2.2 b.2.2)

private theorem eligible_of_locate (h : locate r p n = some s) : eligible s r p n :=
  of_decide_eq_true (List.find?_some (p := fun t => decide (eligible t r p n)) h)

theorem locate_iff (path : Schedule.Steps (RefStep o) k ⟨g, []⟩ r) :
    locate r p n = some s ↔ Located s r p n := by
  constructor
  · exact fun h => (eligible_iff path).mp (eligible_of_locate h)
  · intro known
    have mem : s ∈ sites := by cases s with
                               | repeated i | useGrid i => cases i <;> decide
                               | binderCross | openCut | outerIdentity => decide
    have present : (locate r p n).isSome = true :=
      List.find?_isSome.mpr ⟨s,mem,decide_eq_true ((eligible_iff path).mpr known)⟩
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp present
    have other : Located t r p n := (eligible_iff path).mp (eligible_of_locate h)
    exact h.trans (congrArg some (other.unique known))

theorem Located.recognized (known : Located site r p n) : locate r p n = some site := by
  obtain ⟨o,k,pre⟩ := known.1
  cases site <;> exact (locate_iff pre).mpr known

end S8S10.PortOrigin.HistoryOracle
