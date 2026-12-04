import S8S10.CofinalProducerSchedules

namespace S8S10.PortOrigin.CofinalSourceCoverage

open SourceHistoryJoin (Contact)
open TraceSourceJoin (contacts)
open CofinalProducerSchedules (Prefix Includes Horizon chain)
open SingleScheduleAudit (check named_of_answer answer_at_match)
open FrontCopyFanHistory (compareRequests)
open Schedule (Trace Steps InfiniteRun)
open HistoryOracle (LiveFan)

/-- Passing the source test is preserved downwards under inclusion of native
    detailed event multisets, at the identical source beta-search budget. -/
theorem restrict (ct : t.Closed) (a b : Prefix A t) (inc : Includes a.frames b.frames)
    (pass : check m b.frames = true) : check m a.frames = true := by
  rw [check,TraceSourceJoin.accepts_iff_contacts] at pass ⊢
  intro c mem
  have inside := inc.keys a.path b.path _ (List.mem_map_of_mem (f := ProducerScheduleCoverage.name) mem)
  obtain ⟨donor,hd,eq⟩ := List.mem_map.mp inside
  obtain ⟨_,dp⟩ := TraceSourceJoin.reached .nil b.path donor hd
  obtain ⟨_,cp⟩ := TraceSourceJoin.reached .nil a.path c mem
  obtain ⟨k,named⟩ := Option.isSome_iff_exists.mp (named_of_answer (RefState.source_of_steps ct dp) (pass donor hd))
  have left := TraceContactCommit.realized b.path donor hd
  have right := TraceContactCommit.realized a.path c mem
  exact (answer_at_match ct dp cp left.1 right.1 ⟨k,named,eq.symm.trans named⟩ (pass donor hd)).trans
    (congrArg some right.2)

def HasWindows (A : Placement) (t : Term) : Prop := ∀ {j r p n},
  Steps (RefStep compareRequests) j (refInit A t) r → LiveFan r p n →
    ∃ xs, FanBindingSearch.Witness r p n xs (compareRequests r p n)

/-- Test one nested schedule at increasing checkpoints. Each checkpoint's
    finite source budget may depend on the checkpoint. Coverage still ranges
    over every waiting fan on every finite schedule, even for divergent terms. -/
theorem coverage_iff (ct : t.Closed) (stages : Nat → Prefix A t) (cofinal : ∀ h, Horizon (stages h) h) :
    HasWindows A t ↔ ∀ h, ∃ m, check m (stages h).frames = true := by
  constructor
  · intro all h
    let run := (stages h).path
    let cs := contacts [] (stages h).frames
    let ok (c : Contact) (m : Nat) := FanBindingSearch.answer c.state c.positive c.negative m = some c.answer
    obtain ⟨m,passed⟩ := NativeUniformBudget.finite_budget cs ok (by
      intro c i j le hit
      obtain ⟨xs,bound,w⟩ := FanBindingSearch.answer_iff.mp hit
      exact FanBindingSearch.answer_iff.mpr ⟨xs,Nat.le_trans bound le,w⟩) (by
      intro c mem
      obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil run c mem
      obtain ⟨live,eq⟩ := TraceContactCommit.realized run c mem
      obtain ⟨xs,w⟩ := all pre live
      exact ⟨xs.length,FanBindingSearch.answer_iff.mpr ⟨xs,Nat.le_refl _,eq ▸ w⟩⟩)
    exact ⟨m,(TraceSourceJoin.accepts_iff_contacts ..).mpr passed⟩
  · intro checked k r p n pre live
    obtain ⟨fs,tr,_⟩ := pre.labels
    let mv : Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
    let f := frameOf compareRequests r p n .dupPos .dupNeg
    have edge := NativeCoverageTree.next_fire (o := compareRequests) (r := r) (m := mv) ((First.mem_moves ..).mpr live)
    let fired : Prefix A t := ⟨fs ++ [f],_,tr.append (.cons edge .nil)⟩
    obtain ⟨m,passed⟩ := checked fired.frames.length
    have ok := restrict ct fired _ (cofinal fired.frames.length fired.path (Nat.le_refl _)) passed
    have hist : fs.reverse = r.past := by simpa [refInit] using (FixedReference.past_of_trace tr).symm
    let c : Contact := ⟨r,p,n,compareRequests r p n⟩
    have member : c ∈ contacts [] fired.frames := by
      simp [fired,ProducerScheduleCoverage.contacts_append,hist,contacts,c,f,frameOf,actionOf]
    obtain ⟨xs,_,w⟩ := FanBindingSearch.answer_iff.mp ((TraceSourceJoin.accepts_iff_contacts ..).mp ok c member)
    exact ⟨xs,w⟩

theorem on_chain {t : Term} (A : Placement) (ct : t.Closed) :
    HasWindows A t ↔ ∀ h, ∃ m, check m (chain A ct h).frames = true :=
  coverage_iff ct _ (CofinalProducerSchedules.horizon A ct)

/-- On inputs admitting an infinite native run, the nested execution has
    unbounded length, including when its early checkpoints contain no fans. -/
theorem unbounded (ct : t.Closed) (forever : InfiniteRun (RefStep compareRequests) (refInit A t)) (h : Nat) :
    h ≤ (chain A ct h).frames.length := by
  obtain ⟨_,pre⟩ := forever.prefixOfLength h
  obtain ⟨fs,tr,len⟩ := pre.labels
  exact len ▸ ((CofinalProducerSchedules.horizon A ct h) tr (Nat.le_of_eq len)).length_le

end S8S10.PortOrigin.CofinalSourceCoverage
