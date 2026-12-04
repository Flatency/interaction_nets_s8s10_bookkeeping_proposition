import S8S10.SourceTableCopyHorizon

namespace S8S10.PortOrigin.SourceTableSearch

open Schedule (Trace Steps)
open SourceTableSemantics (Reader Fires Compatible)
open SourceTableReference (Covered)
open SourcePrefixReplay (Lookup accepts)
open FrontCopyFanHistory (compareRequests)
open TraceSourceJoin (contacts)

/-- The budget bounds the legal source prefix at one fan, independently
    of the native time, source size and readback depth. -/
structure Search (R : Reader) where
  lookup : Nat → Lookup
  exact_iff : ∀ {A t k r p n b m}, t.Closed → Steps (RefStep compareRequests) k (refInit A t) r →
    (lookup m r p n = some b ↔ ∃ xs rows, xs.length ≤ m ∧ R t r p n xs rows ∧ BindingChoice.select rows = some b)

def Search.union (left : Search P) (right : Search Q) (lp : Compatible P) (rq : Compatible Q) :
    Search (SourceTableSemantics.union P Q) where
  lookup m := SingleScheduleAudit.combine (left.lookup m) (right.lookup m)
  exact_iff := by
    intro A t k r p n b m ct pre
    cases prior : left.lookup m r p n with
    | none =>
      rw [SingleScheduleAudit.combine,prior]
      change right.lookup m r p n = some b ↔ _
      rw [right.exact_iff ct pre]
      constructor
      · rintro ⟨xs,rows,le,hit,sel⟩
        exact ⟨xs,rows,le,Or.inr hit,sel⟩
      · rintro ⟨xs,rows,le,old | new,sel⟩
        · have hit := (left.exact_iff ct pre).mpr ⟨xs,rows,le,old,sel⟩
          rw [prior] at hit; contradiction
        · exact ⟨xs,rows,le,new,sel⟩
    | some d =>
      obtain ⟨xs,rows,len,read,choice⟩ := (left.exact_iff ct pre).mp prior
      rw [SingleScheduleAudit.combine,prior]
      change some d = some b ↔ _
      rw [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨xs,rows,len,Or.inl read,choice⟩
      · rintro ⟨ys,table,_,first | second,pick⟩
        · exact (lp.agrees ct pre read choice).symm.trans (lp.agrees ct pre first pick)
        · exact (lp.agrees ct pre read choice).symm.trans (rq.agrees ct pre second pick)

theorem Search.answer_iff (s : Search R) (ok : Compatible R) (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    SourceTableReference.answer R r p n = some b ↔ ∃ m, s.lookup m r p n = some b := by
  rw [SourceTableReference.reachable_answer ok ct pre]
  constructor
  · rintro ⟨xs,rows,read,pick⟩
    exact ⟨xs.length,(s.exact_iff ct pre).mpr ⟨xs,rows,Nat.le_refl _,read,pick⟩⟩
  · rintro ⟨m,hit⟩
    obtain ⟨xs,rows,_,read,pick⟩ := (s.exact_iff ct pre).mp hit
    exact ⟨xs,rows,read,pick⟩

def Search.check (s : Search R) (budget : Nat) (fs : List Frame) := accepts (s.lookup budget) [] fs

theorem Search.trace_iff (s : Search R) (ok : Compatible R) (ct : t.Closed)
    (path : Trace (RefFire compareRequests) fs (refInit A t) u) :
    Trace (Fires R t) fs (refInit A t) u ↔ ∃ m, s.check m fs = true := by
  rw [SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t)),and_iff_right path]
  let seen (c : SourceHistoryJoin.Contact) (m : Nat) :=
    ∃ xs rows, xs.length ≤ m ∧ R t c.state c.positive c.negative xs rows ∧ BindingChoice.select rows = some c.answer
  have hits (m) : s.check m fs = true ↔ ∀ c ∈ contacts [] fs, seen c m := by
    rw [Search.check,TraceSourceJoin.accepts_iff_contacts]
    exact forall_congr' fun c => forall_congr' fun mem => by
      obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil path c mem
      exact s.exact_iff ct pre
  constructor
  · intro all
    obtain ⟨m,bounded⟩ := NativeUniformBudget.finite_budget (contacts [] fs) seen (by
      rintro c i j le ⟨xs,rows,len,read,pick⟩
      exact ⟨xs,rows,Nat.le_trans len le,read,pick⟩) (by
      intro c mem
      obtain ⟨xs,rows,read,sel⟩ := all c mem
      exact ⟨xs.length,xs,rows,Nat.le_refl _,read,sel⟩)
    exact ⟨m,(hits m).mpr bounded⟩
  · rintro ⟨m,yes⟩ c mem
    obtain ⟨xs,rows,_,read,choice⟩ := (hits m).mp yes c mem
    exact ⟨xs,rows,read,choice⟩

def Search.checkpoint (s : Search R) (A : Placement) (t : Term) (h m : Nat) :=
  s.check m (ExecutableProducerSchedule.chain A t h).frames

theorem Search.coverage_iff (s : Search R) (ok : Compatible R) (ct : t.Closed) (A : Placement) :
    Covered R A t ↔ ∀ h, ∃ m, s.checkpoint A t h m = true := by
  rw [SourceTableCofinal.on_chain ok ct A]
  exact forall_congr' fun h => s.trace_iff ok ct (ExecutableProducerSchedule.chain A t h).path

/-- One genuinely unsupported live pair forces every source budget to fail
    at every cofinal horizon that can include the firing. Earlier events on
    the cofinal schedule need not be in the order of the counterexample. -/
theorem Search.reject_of_gap (s : Search R) (ok : Compatible R) (ct : t.Closed)
    (pre : Trace (RefFire compareRequests) fs (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (miss : ¬ SourceTableSemantics.Justifies R t r p n (compareRequests r p n))
    (deep : fs.length < h) (m : Nat) : s.checkpoint A t h m = false := by
  apply Bool.eq_false_iff.mpr
  intro passed
  let b := ExecutableProducerSchedule.chain A t h
  have accepted := (s.trace_iff ok ct b.path).mpr ⟨m,passed⟩
  let mv : Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  have edge := NativeCoverageTree.next_fire (o := compareRequests) (m := mv) ((First.mem_moves ..).mpr live)
  let a : CofinalProducerSchedules.Prefix A t := ⟨_,_,pre.append (.cons edge .nil)⟩
  have inc := ExecutableProducerSchedule.horizon ct A h a.path (by simpa [a] using deep)
  have strict := (SourceTableCofinal.restrict ok ct a b inc accepted).1
  have cert := ((SourceTableSemantics.explained_iff ok ct (.nil (s := refInit A t))).mp strict).2
  have hist : fs.reverse = r.past := by simpa [refInit] using (FixedReference.past_of_trace pre).symm
  let contact : SourceHistoryJoin.Contact := ⟨r,p,n,compareRequests r p n⟩
  apply miss (cert contact ?_)
  simp [a,mv,ProducerScheduleCoverage.contacts_append,hist,TraceSourceJoin.contacts,refInit,contact,frameOf,actionOf]

end S8S10.PortOrigin.SourceTableSearch
