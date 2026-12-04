import S8S10.ProducerScheduleCoverage

namespace S8S10.PortOrigin.SingleScheduleAudit

open ProducerBindingTransport (Same key)
open TraceSourceJoin (contacts)
open SourceHistoryJoin (Contact)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace Terminal)
open FiniteSourceHistory (run initial)
open HistoryOracle (LiveFan)

theorem witness_iff (src : r.source? = some t) (dst : u.source? = some t) (base : r.initialNet = u.initialNet)
    (left : LiveFan r p n) (right : LiveFan u a b) (same : Same r p n u a b) :
    FanBindingSearch.Witness r p n xs bit ↔ FanBindingSearch.Witness u a b xs bit := by
  have eq := ProducerBindingTransport.cells base left right same
  cases path : run (initial t) xs with
  | none => simp [FanBindingSearch.witness_iff src,FanBindingSearch.witness_iff dst,path]
  | some s =>
    rw [← FanBindingPrefix.probe_iff src path,← FanBindingPrefix.probe_iff dst path,
      ← FanJointWitness.select_cells,← FanJointWitness.select_cells,eq]

theorem answer_eq (src : r.source? = some t) (dst : u.source? = some t) (base : r.initialNet = u.initialNet)
    (left : LiveFan r p n) (right : LiveFan u a b) (same : Same r p n u a b) :
    FanBindingSearch.answer r p n m = FanBindingSearch.answer u a b m := by
  apply Option.ext
  intro bit
  simp only [FanBindingSearch.answer_iff,witness_iff src dst base left right same]

theorem answer_at_match (ct : t.Closed) (old : Steps (RefStep o) i (refInit A t) s)
    (pre : Steps (RefStep o') j (refInit A t) r) (here : LiveFan s a b) (live : LiveFan r p n)
    (same : Same s a b r p n) (hit : FanBindingSearch.answer s a b m = some choice) :
    FanBindingSearch.answer r p n m = some (compareRequests r p n) := by
  have equal := answer_eq (m := m) (RefState.source_of_steps ct old) (RefState.source_of_steps ct pre)
    ((RefState.initialNet_steps old).trans (RefState.initialNet_steps pre).symm) here live same
  have moved := equal.symm.trans hit
  obtain ⟨xs,_,w⟩ := FanBindingSearch.answer_iff.mp moved
  cases choice with
  | false => simpa only [(DynamicBinderSpec.agreement ct pre ⟨xs,false,w⟩).2] using moved
  | true => simpa only [(FanBindingSearch.agreement ct pre ⟨xs,w⟩).2] using moved

theorem named_of_answer {c : Contact} (src : c.state.source? = some t)
    (passed : FanBindingSearch.answer c.state c.positive c.negative m = some c.answer) :
    (key c.state c.positive c.negative).isSome = true := by
  obtain ⟨xs,_,w⟩ := FanBindingSearch.answer_iff.mp passed
  obtain ⟨s,leg,_⟩ := (FanBindingSearch.witness_iff src).mp w
  exact ProducerBindingTransport.named_of_seen (c := c)
    ((FanBindingPrefix.observe_iff src).mpr ⟨⟨s,leg⟩,xs,[],by simp,w⟩)

/-- A source lookup names its two producers on a hit, follows them to any
    live site with the same initial net and source, and agrees with FrontCopy. -/
structure ProducerLookup (Q : SourcePrefixReplay.Lookup) : Prop where
  named : ∀ {c : Contact} {t}, c.state.source? = some t →
    Q c.state c.positive c.negative = some c.answer → (key c.state c.positive c.negative).isSome = true
  stable : ∀ {r u : RefState} {t p n a b}, r.source? = some t → u.source? = some t →
    r.initialNet = u.initialNet → LiveFan r p n → LiveFan u a b → Same r p n u a b →
    Q r p n = Q u a b
  sound : SourceWindowExtension.Sound Q

def combine (Q R : SourcePrefixReplay.Lookup) : SourcePrefixReplay.Lookup := fun r p n =>
  Q r p n <|> R r p n

theorem ProducerLookup.combine (left : ProducerLookup Q) (right : ProducerLookup R) :
    ProducerLookup (SingleScheduleAudit.combine Q R) where
  named := by
    intro c t src passed
    cases found : Q c.state c.positive c.negative with
    | none => exact right.named src (by simpa [SingleScheduleAudit.combine,found] using passed)
    | some b =>
      have same : b = c.answer := by simpa [SingleScheduleAudit.combine,found] using passed
      exact left.named src (found.trans (congrArg some same))
  stable := by
    intro r u t p n a b src dst base one two same
    simp only [SingleScheduleAudit.combine,left.stable src dst base one two same,right.stable src dst base one two same]
  sound := by
    intro A t k r p n b closed pre live passed
    cases found : Q r p n with
    | none => exact right.sound closed pre live (by simpa [SingleScheduleAudit.combine,found] using passed)
    | some bit =>
      have same : bit = b := by simpa [SingleScheduleAudit.combine,found] using passed
      exact (left.sound closed pre live found).trans same

theorem bindingLookup (m : Nat) : ProducerLookup (fun r p n => FanBindingSearch.answer r p n m) where
  named := named_of_answer
  stable := answer_eq
  sound := by
    intro A t k r p n b ct pre _ seen
    obtain ⟨ms,_,w⟩ := FanBindingSearch.answer_iff.mp seen
    cases b with
    | false => exact (DynamicBinderSpec.agreement ct pre ⟨ms,false,w⟩).2
    | true => exact (FanBindingSearch.agreement ct pre ⟨ms,w⟩).2

def checkWith (Q : SourcePrefixReplay.Lookup) (fs : List Frame) := SourcePrefixReplay.accepts Q [] fs

theorem checkWith_iff (valid : ProducerLookup Q) (ct : t.Closed)
    (full : Trace (RefFire compareRequests) fs (refInit A t) z) (halt : Terminal (RefStep compareRequests) z) :
    checkWith Q fs = true ↔ NativeCoverageTree.Covered Q compareRequests (refInit A t) := by
  rw [checkWith,TraceSourceJoin.accepts_iff_contacts]
  constructor
  · intro passed
    have named (c : Contact) (mem : c ∈ contacts [] fs) : (key c.state c.positive c.negative).isSome = true := by
      obtain ⟨_,path⟩ := TraceSourceJoin.reached .nil full c mem
      exact valid.named (RefState.source_of_steps ct path) (passed c mem)
    intro k r p n pre live
    obtain ⟨c,mem,same⟩ := ProducerScheduleCoverage.matches_live ct full halt named pre live
    obtain ⟨_,path⟩ := TraceSourceJoin.reached .nil full c mem
    obtain ⟨here,_⟩ := TraceContactCommit.realized full c mem
    have eq := valid.stable (RefState.source_of_steps ct path) (RefState.source_of_steps ct pre)
      ((RefState.initialNet_steps path).trans (RefState.initialNet_steps pre).symm) here live same
    have moved := eq.symm.trans (passed c mem)
    exact moved.trans (congrArg some (valid.sound ct pre live moved).symm)
  · intro cover c mem
    obtain ⟨_,path⟩ := TraceSourceJoin.reached .nil full c mem
    obtain ⟨live,bit⟩ := TraceContactCommit.realized full c mem
    exact (cover path live).trans (congrArg some bit)

def auditWith (Q : SourcePrefixReplay.Lookup) (n : Nat) (A : Placement) (t : Term) :=
  (ReferenceDriver.finish? compareRequests n (refInit A t)).any fun r => checkWith Q r.past.reverse

theorem auditWith_eq (valid : ProducerLookup Q) (ct : t.Closed) :
    auditWith Q n A t = NativeCoverageTree.check Q compareRequests n (refInit A t) := by
  apply Bool.eq_iff_iff.mpr
  rw [NativeCoverageTree.check_iff]
  cases done_ : ReferenceDriver.finish? compareRequests n (refInit A t) with
  | none =>
    simp only [auditWith,done_,Option.any_none,Bool.false_eq_true,false_iff]
    rintro ⟨bound,_⟩
    have yes := (NativeDriverBound.finish_iff_bound ct A n).mpr (fun _ _ pre => bound pre)
    simp [done_] at yes
  | some r =>
    obtain ⟨⟨_,_,pre⟩,stop⟩ := ReferenceDriver.sound done_
    obtain ⟨fs,full,_⟩ := pre.labels
    have timeline : r.past.reverse = fs := by simp [FixedReference.past_of_trace full,refInit]
    have bound : NativeCoverageTree.Bounded compareRequests n (refInit A t) :=
      fun pre => (NativeDriverBound.finish_iff_bound ct A n).mp (by simp [done_]) _ _ pre
    simp [auditWith,done_,timeline,checkWith_iff valid ct full stop,bound]

/-- Executable test of the dynamic/frozen source lookup on one frame list. -/
def check (m : Nat) (fs : List Frame) :=
  SourcePrefixReplay.accepts (fun r p n => FanBindingSearch.answer r p n m) [] fs

theorem check_iff (ct : t.Closed) (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z) :
    check m fs = true ↔ NativeCoverageTree.Covered (fun r p n => FanBindingSearch.answer r p n m)
      compareRequests (refInit A t) := checkWith_iff (bindingLookup m) ct full halt

def audit (m n : Nat) (A : Placement) (t : Term) :=
  (ReferenceDriver.finish? compareRequests n (refInit A t)).any fun r => check m r.past.reverse

theorem audit_eq (ct : t.Closed) :
    audit m n A t = NativeCoverageTree.check (fun r p j => FanBindingSearch.answer r p j m)
      compareRequests n (refInit A t) := auditWith_eq (bindingLookup m) ct

end S8S10.PortOrigin.SingleScheduleAudit
