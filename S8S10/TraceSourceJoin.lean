import S8S10.SourceHistoryJoin

namespace S8S10.PortOrigin.TraceSourceJoin

open SourceHistoryJoin (Contact)
open Source (Addr)
open FiniteSourceHistory (initial run)
open SourcePrefixReplay (Lookup accepts semantic)
open Schedule (Steps Trace)
open FrontCopyFanHistory (compareRequests)

/-- Recover each fan commitment at the graph and history before its own
    frame; ordinary frames still contribute to the history of later fans. -/
def contacts (past : List Frame) : List Frame → List Contact
  | [] => []
  | f :: fs =>
    (f.action.pairing.map (fun b => (⟨⟨f.before,past⟩,f.positiveId,f.negativeId,b⟩ : Contact))).toList ++
      contacts (f :: past) fs

theorem accepts_iff_contacts (q : Lookup) (past fs : List Frame) :
    accepts q past fs = true ↔ ∀ c ∈ contacts past fs, q c.state c.positive c.negative = some c.answer := by
  induction fs generalizing past with
  | nil => simp [accepts,contacts]
  | cons f fs ih =>
    cases label : f.action.pairing <;> simp [accepts,contacts,label,ih]

theorem reached (pre : Steps (RefStep o) k seed r) (tr : Trace (RefFire o) fs r u) :
    ∀ c ∈ contacts r.past fs, ∃ j, Steps (RefStep o) j seed c.state := by
  induction tr generalizing k with
  | nil => simp [contacts]
  | @cons s f v rest z fire _ ih =>
    have net : f.before = s.net := by cases fire; rfl
    have history : v.past = f :: s.past := by cases fire; rfl
    have tail := ih (pre.snoc ⟨_,fire⟩)
    have here : ∃ j, Steps (RefStep o) j seed s := ⟨_,pre⟩
    cases label : f.action.pairing <;> simpa [contacts,label,← history,net,here] using tail

theorem source_at (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (tr : Trace (RefFire o) fs r u) (c : Contact) (mem : c ∈ contacts r.past fs) :
    c.state.source? = some t := by
  obtain ⟨_,path⟩ := reached pre tr c mem
  exact RefState.source_of_steps ct path

/-- Already answered contacts must have the recorded bit. Each remaining
    contact has its own retained source observation at one common erased
    reduct. The common reduct need not be normal. -/
def Explained (q : Lookup) (t w : Term) (cs : List Contact) : Prop :=
  ∀ c ∈ cs, q c.state c.positive c.negative = some c.answer ∨
    (q c.state c.positive c.negative = none ∧ ∃ xs u,
      run (initial t) xs = some u ∧ u.erase = w ∧ c.seen xs)

theorem common_iff (source : ∀ c ∈ contacts past fs, c.state.source? = some t) :
    accepts (semantic q) past fs = true ↔ ∃ w, t.Reduces w ∧ Explained q t w (contacts past fs) := by
  classical
  rw [accepts_iff_contacts]
  constructor
  · intro acceptsAll
    let rest := (contacts past fs).filter (fun c => (q c.state c.positive c.negative).isNone)
    have witness (c : Contact) (mem : c ∈ rest) : ∃ xs, c.seen xs := by
      obtain ⟨full,miss⟩ := List.mem_filter.mp mem
      have hit := acceptsAll c full
      have empty := Option.isNone_iff_eq_none.mp miss
      exact FanBindingPrefix.support_iff.mp (by simpa [semantic,empty] using hit)
    let script (c : Contact) := if h : c ∈ rest then (witness c h).choose else []
    have seen (c : Contact) (member : c ∈ rest) : c.state.source? = some t ∧ c.seen (script c) := by
      exact ⟨source c (List.mem_filter.mp member).1,by simpa [script,member] using (witness c member).choose_spec⟩
    obtain ⟨w,beta,all⟩ := SourceHistoryJoin.preserve_contacts rest script seen
    refine ⟨w,beta,fun c mem => ?_⟩
    cases hit : q c.state c.positive c.negative with
    | some bit => exact .inl (by simpa [semantic,hit] using acceptsAll c mem)
    | none =>
      obtain ⟨tail,u,leg,erase,obs⟩ := all c (List.mem_filter.mpr ⟨mem,by simp [hit]⟩)
      exact .inr ⟨rfl,_,u,leg,erase,obs⟩
  · rintro ⟨w,_,all⟩ c mem
    rcases all c mem with hit | ⟨miss,xs,_,_,_,obs⟩
    · simp [semantic,hit]
    · simpa [semantic,miss] using (FanBindingPrefix.support_iff.mpr ⟨xs,obs⟩)

/-- Exact characterization of replay under every public fallback. The
    common ordinary endpoint is derived, with no source termination premise. -/
theorem replay_iff (sound : SourceWindowExtension.Sound q) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (tr : Trace (RefFire compareRequests) fs r u) :
    (∀ rem, Trace (RefFire (SourceWindowExtension.reference q v rem)) fs r u) ↔
      ∃ w, t.Reduces w ∧ Explained (SourceWindowExtension.base q v) t w (contacts r.past fs) := by
  rw [SourceWindowExtension.replay_iff sound v ct pre tr,← common_iff (source_at ct pre tr),
    SourcePrefixReplay.finite_prefix]
  exact ⟨fun ⟨m,ok⟩ => ⟨m,fun _ le => SourcePrefixReplay.enlarge ok le⟩,
    fun ⟨m,all⟩ => ⟨m,all m (Nat.le_refl _)⟩⟩

/-- Fully source-observed schedules replay even when other sound lookups
    have priority. Their successful answers agree at the actual reached pair. -/
theorem replay_of_observations (sound : SourceWindowExtension.Sound q) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (tr : Trace (RefFire compareRequests) fs r u)
    (saved : ∀ c ∈ contacts r.past fs, ∃ xs, c.seen xs) :
    ∀ rem, Trace (RefFire (SourceWindowExtension.reference q v rem)) fs r u := by
  apply (replay_iff sound ct pre tr).mpr
  apply (common_iff (source_at ct pre tr)).mp
  apply (accepts_iff_contacts ..).mpr
  intro c mem
  have support := FanBindingPrefix.support_iff.mpr (saved c mem)
  obtain ⟨_,path⟩ := reached pre tr c mem
  obtain ⟨xs,wit⟩ := FanBindingSearch.support_iff.mp support
  have actual : HistoryOracle.LiveFan c.state c.positive c.negative ∧
      compareRequests c.state c.positive c.negative = c.answer := by
    cases choice : c.answer with
    | false =>
      rw [choice] at wit
      exact DynamicBinderSpec.agreement ct path ⟨xs,false,wit⟩
    | true =>
      rw [choice] at wit
      exact FanBindingSearch.agreement ct path ⟨xs,wit⟩
  obtain ⟨live,bit⟩ := actual
  cases hit : SourceWindowExtension.base q v c.state c.positive c.negative with
  | none => simp [semantic,hit,support]
  | some b =>
    have old := SourceWindowExtension.semantic_sound sound v ct path live
      (show semantic (SourceWindowExtension.base q v) c.state c.positive c.negative = some b by simp [semantic,hit])
    simp [semantic,hit,old.symm.trans bit]

end S8S10.PortOrigin.TraceSourceJoin
