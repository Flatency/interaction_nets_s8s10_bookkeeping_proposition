import S8S10.SourceHistoryPrefix
import S8S10.SourceWindowExtension

namespace S8S10.PortOrigin.FanBindingPrefix

open FiniteSourceHistory (step run initial log)
open Development (Marked)
open Source (Addr)
open FanBindingSearch (Witness SourceWindow)

/-- Recover the two principal producers once, then test their four source cells
    in each marked snapshot. -/
def probe (r : RefState) (p n : Nat) : Marked → Option Bool :=
  match DynamicBinderMeeting.locate r p n with
  | some d => fun s => BindingChoice.select (d.cell s)
  | none => match FrozenFanContact.locate r p n with
    | some d => fun s => BindingChoice.select (d.cell s)
    | none => fun _ => none

theorem probe_iff (src : r.source? = some t) (legal : run (initial t) xs = some s) :
    probe r p n s = some b ↔ Witness r p n xs b := by
  cases dyn : DynamicBinderMeeting.locate r p n with
  | some d =>
    have absent : FrozenFanContact.locate r p n = none := by
      cases h : FrozenFanContact.locate r p n with
      | none => rfl
      | some e => rw [FrozenFanContact.exclusive h] at dyn; contradiction
    cases b with
    | false => simp [probe,dyn,Witness,DynamicBinderMeeting.query,src,legal]
    | true =>
      have wrong : BindingChoice.select (d.cell s) ≠ some true := fun h =>
        Bool.noConfusion ((DynamicBinderContact.answer_iff (FiniteSourceHistory.reach_of_run legal) d).mp h).2
      simp [probe,dyn,Witness,FrozenFanContact.query,absent,wrong]
  | none =>
    cases froz : FrozenFanContact.locate r p n with
    | none => cases b <;> simp [probe,dyn,froz,Witness,DynamicBinderMeeting.query,FrozenFanContact.query]
    | some d =>
      cases b with
      | true => simp [probe,dyn,froz,Witness,FrozenFanContact.query,src,legal]
      | false =>
        have wrong : BindingChoice.select (d.cell s) ≠ some false := fun h =>
          Bool.noConfusion ((FrozenFanContact.select_iff (FiniteSourceHistory.reach_of_run legal) d).mp h).2
        simp [probe,dyn,froz,Witness,DynamicBinderMeeting.query,wrong]

/-- The log starts with the initial snapshot and records successful probes in
    contraction order. An illegal contraction invalidates the entire log. -/
private def hits (read : Marked → Option Bool) (s : Marked) (xs : List Addr) :=
  (log (fun _ _ u => read u) s xs).map fun tail => (read s).toList ++ tail

private theorem hits_legal (read : Marked → Option Bool) (s : Marked) (xs : List Addr) :
    (hits read s xs).isSome = (run s xs).isSome := by
  simpa [hits] using (FiniteSourceHistory.log_legal (emit := fun _ _ u => read u) xs s)

private theorem mem_hits {read : Marked → Option Bool} (ok : hits read s xs = some bs) :
    b ∈ bs ↔ ∃ front back u, xs = front ++ back ∧ run s front = some u ∧ read u = some b := by
  obtain ⟨tail,logged,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [List.mem_append,Option.mem_toList,FiniteSourceHistory.mem_log_iff logged]
  constructor
  · rintro (h | ⟨front,p,back,v,u,rfl,early,fire,h⟩)
    · exact ⟨[],xs,s,rfl,rfl,h⟩
    · exact ⟨front ++ [p],back,u,by simp,by simp [FiniteSourceHistory.run_append,early,run,fire],h⟩
  · rintro ⟨front,back,u,rfl,early,h⟩
    rcases List.eq_nil_or_concat front with rfl | ⟨front,p,rfl⟩
    · cases early; exact .inl h
    · simp only [List.concat_eq_append] at *
      rw [FiniteSourceHistory.run_append] at early
      obtain ⟨v,path,one⟩ := Option.bind_eq_some_iff.mp early
      exact .inr ⟨front,p,back,v,u,by simp,path,by simpa [run] using one,h⟩

/-- Distinguish failed replay, a legal script with no window, and its first
    successful source answer, including one present before any contraction. -/
def observe (r : RefState) (p n : Nat) (xs : List Addr) : Option (Option Bool) := do
  let t ← r.source?
  (hits (probe r p n) (initial t) xs).map List.head?

theorem legal_iff (src : r.source? = some t) :
    (observe r p n xs).isSome = (run (initial t) xs).isSome := by
  simpa [observe,src] using hits_legal (probe r p n) (initial t) xs

private theorem mem_iff (src : r.source? = some t) (ok : hits (probe r p n) (initial t) xs = some bs) :
    b ∈ bs ↔ ∃ front back, xs = front ++ back ∧ Witness r p n front b := by
  rw [mem_hits ok]
  constructor
  · rintro ⟨front,back,u,eq,legal,h⟩
    exact ⟨front,back,eq,(probe_iff src legal).mp h⟩
  · rintro ⟨front,back,eq,h⟩
    obtain ⟨u,legal,_⟩ := (FanBindingSearch.witness_iff src).mp h
    exact ⟨front,back,u,eq,legal,(probe_iff src legal).mpr h⟩

/-- Exact per-script characterization. A hit at a prefix counts only if all
    the requested subsequent contractions also succeed. -/
theorem observe_iff (src : r.source? = some t) :
    observe r p n xs = some (some b) ↔
      (∃ u, run (initial t) xs = some u) ∧ ∃ front back, xs = front ++ back ∧ Witness r p n front b := by
  cases ok : hits (probe r p n) (initial t) xs with
  | none =>
    have illegal := hits_legal (probe r p n) (initial t) xs
    simp [ok] at illegal
    simp [observe,src,ok,illegal]
  | some bs =>
    have legal : ∃ u, run (initial t) xs = some u := Option.isSome_iff_exists.mp
      ((hits_legal (probe r p n) (initial t) xs).symm.trans (by simp [ok]))
    rw [← mem_iff src ok]
    simp [observe,src,ok,legal]
    cases bs with
    | nil => simp
    | cons a as =>
      have same {bit} (m : bit ∈ a :: as) : FanBindingSearch.support r p n = some bit := by
        obtain ⟨front,_,_,h⟩ := (mem_iff src ok).mp m
        exact FanBindingSearch.support_iff.mpr ⟨front,h⟩
      constructor
      · intro h
        obtain rfl : a = b := by simpa using h
        simp
      · intro m
        have eq := Option.some.inj ((same (List.mem_cons_self ..)).symm.trans (same m))
        simp [eq]

/-- The prefix witness names a reachable marked beta window and its two
    producer descriptions, independently of the executable cell selector. -/
theorem observe_window_iff (src : r.source? = some t) :
    observe r p n xs = some (some b) ↔
      (∃ u, run (initial t) xs = some u) ∧
      ∃ front back s, xs = front ++ back ∧ run (initial t) front = some s ∧ SourceWindow r p n s b := by
  rw [observe_iff src]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨front,back,eq,h⟩
    obtain ⟨s,legal,w⟩ := (FanBindingSearch.witness_iff src).mp h
    exact ⟨front,back,s,eq,legal,w⟩
  · rintro ⟨front,back,s,eq,legal,w⟩
    exact ⟨front,back,eq,(FanBindingSearch.witness_iff src).mpr ⟨s,legal,w⟩⟩

theorem support_iff : FanBindingSearch.support r p n = some b ↔
    ∃ xs, observe r p n xs = some (some b) := by
  rw [FanBindingSearch.support_iff]
  constructor
  · rintro ⟨xs,h⟩
    have origin : ∃ t, r.source? = some t := by
      cases b <;> obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h <;>
        obtain ⟨t,src,_⟩ := Option.bind_eq_some_iff.mp rest <;> exact ⟨t,src⟩
    obtain ⟨t,src⟩ := origin
    obtain ⟨u,legal,_⟩ := (FanBindingSearch.witness_iff src).mp h
    exact ⟨xs,(observe_iff src).mpr ⟨⟨u,legal⟩,xs,[],by simp,h⟩⟩
  · rintro ⟨xs,h⟩
    obtain ⟨_,src,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨front,_,_,seen⟩ := ((observe_iff src).mp h).2
    exact ⟨front,seen⟩

theorem unique (left : observe r p n xs = some (some a)) (right : observe r p n ys = some (some b)) :
    a = b := Option.some.inj ((support_iff.mpr ⟨xs,left⟩).symm.trans (support_iff.mpr ⟨ys,right⟩))

theorem retained (src : r.source? = some t) (legal : run (initial t) (xs ++ ys) = some u)
    (seen : observe r p n xs = some (some b)) : observe r p n (xs ++ ys) = some (some b) := by
  obtain ⟨front,back,rfl,h⟩ := ((observe_iff src).mp seen).2
  exact (observe_iff src).mpr ⟨⟨u,legal⟩,front,back ++ ys,List.append_assoc ..,h⟩

/-- The history formulation can replace precisely the dynamic/frozen disjunct
    of the public source coverage specification. -/
theorem source_iff (src : r.source? = some t) :
    (∃ xs, observe r p n xs = some (some b)) ↔
      ∃ s, FiniteSourceHistory.Reach (initial t) s ∧ SourceWindow r p n s b :=
  support_iff.symm.trans (FanBindingSearch.support_window src)

theorem grouped_window_iff (src : r.source? = some t) :
    GroupedSourceCoverage.Window t r p n ↔
      (∃ cut, OperandRequestHistory.anchor r p n = some cut ∧ GroupedOperandCoverage.SourceSite t r p n cut) ∨
      ForkChildReference.Covered r p n ∨ ∃ b xs, observe r p n xs = some (some b) := by
  unfold GroupedSourceCoverage.Window
  apply or_congr_right
  apply or_congr_right
  exact ⟨fun ⟨s,b,legal,window⟩ => ⟨b,(source_iff src).mpr ⟨s,legal,window⟩⟩,
    fun ⟨b,h⟩ => by obtain ⟨s,legal,window⟩ := (source_iff src).mp h; exact ⟨s,b,legal,window⟩⟩


/-- The existing conditional public coverage premise can equivalently use
    first observations of legal finite source histories. -/
theorem covers_iff (q : SourcePrefixReplay.Lookup) (v : PublicPrefixReplay.Observers)
    (ct : t.Closed) (A : Placement) :
    SourceWindowExtension.Covers q v A t ↔
      ∀ {k r p n}, Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k (refInit A t) r →
        HistoryOracle.LiveFan r p n → PublicPrefixReplay.base v r p n = none →
        (q r p n).isSome = true ∨
        (∃ cut, OperandRequestHistory.anchor r p n = some cut ∧ GroupedOperandCoverage.SourceSite t r p n cut) ∨
        ForkChildReference.Covered r p n ∨ ∃ b xs, observe r p n xs = some (some b) := by
  constructor <;> intro cover k r p n pre live miss
  · exact (or_congr_right (grouped_window_iff (RefState.source_of_steps ct pre))).mp (cover pre live miss)
  · exact (or_congr_right (grouped_window_iff (RefState.source_of_steps ct pre))).mpr (cover pre live miss)

end S8S10.PortOrigin.FanBindingPrefix
