import S8S10.ExtendedSourceMachine
import S8S10.GroupedSourceAudit

namespace S8S10.PortOrigin.ExtendedSourceAudit

open SourcePrefixReplay (Lookup accepts)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace Terminal)
open SingleScheduleAudit (ProducerLookup)
open TraceSourceJoin (contacts)
open ExtendedSourceMachine (Read Fires)
open FiniteSourceHistory (initial step)
open SocketCausality (atNode)
open HistoryOracle (LiveFan)

/-- Inspect the two producer trees, including both auxiliary outputs on each. -/
def namedPorts (r : RefState) (p n : Nat) : Bool :=
  (ProducerBindingTransport.key r p n).any fun (x,y) => decide (∀ i : Bool,
    (SocketCausality.socket r.initialNet x i).isSome = true ∧
    (SocketCausality.socket r.initialNet y i).isSome = true)

theorem namedPorts_iff : namedPorts r p n = true ↔ GroupedOperandRead.NamedPorts r p n := by
  constructor
  · intro hit
    cases k : ProducerBindingTransport.key r p n with
    | none => simp [namedPorts,k] at hit
    | some pair =>
      obtain ⟨pos,neg⟩ := ProducerBindingTransport.key_iff.mp k
      exact ⟨pair.1,pair.2,pos,neg,by simpa [namedPorts,k] using hit⟩
  · rintro ⟨x,y,pos,neg,ok⟩
    have key : ProducerBindingTransport.key r p n = some (x,y) :=
      ProducerBindingTransport.key_iff.mpr ⟨pos,neg⟩
    simpa [namedPorts,key] using ok

/-- Locate the source beta and retain the two dynamic marks on each lexical wire. -/
def operandReport (r : RefState) (p n : Nat) : Option FanJointWitness.Cells :=
  if LiveFan r p n ∧ namedPorts r p n = true then do
    let cut ← ForkOperandReplay.locate r p n
    let t ← r.source?
    let u ← step (initial t) cut
    return GroupedOperandRead.observe r p n (initial t) u
  else none

theorem operandReport_iff (src : r.source? = some t) :
    operandReport r p n = some rows ↔ GroupedOperandRead.Read t r p n [] rows := by
  constructor
  · intro hit
    by_cases live : LiveFan r p n
    · by_cases ports : namedPorts r p n = true
      · simp [operandReport,live,ports,Option.bind_eq_bind,
          Option.bind_some,src] at hit
        obtain ⟨cut,located,h⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨u,fired,eq⟩ := Option.bind_eq_some_iff.mp h
        exact ⟨rfl,cut,u,⟨live,src,namedPorts_iff.mp ports,located,fired⟩,(Option.some.inj eq).symm⟩
      · simp [operandReport,live,ports] at hit
    · simp [operandReport,live] at hit
  · rintro ⟨_,cut,u,w,rfl⟩
    simp [operandReport,w.live,namedPorts_iff.mpr w.named,w.located,src,w.fired]

def operandAnswer : Lookup := fun r p n => (operandReport r p n).bind BindingChoice.select

theorem operandAnswer_iff (src : r.source? = some t) :
    operandAnswer r p n = some b ↔ ∃ rows, GroupedOperandRead.Read t r p n [] rows ∧
      BindingChoice.select rows = some b := by
  simp only [operandAnswer,Option.bind_eq_some_iff,operandReport_iff src]

theorem operandValid : ProducerLookup operandAnswer where
  named := by
    intro c t src hit
    obtain ⟨_,read,_⟩ := (operandAnswer_iff src).mp hit
    exact GroupedOperandRead.named read
  stable := by
    intro r u t p n a b src dst base left right same
    obtain ⟨key,k₁,k₂⟩ := same
    obtain ⟨p₁,n₁⟩ := ProducerBindingTransport.key_iff.mp k₁
    obtain ⟨p₂,n₂⟩ := ProducerBindingTransport.key_iff.mp k₂
    have pos := p₁.trans p₂.symm
    have neg := n₁.trans n₂.symm
    apply Option.ext
    intro bit
    rw [operandAnswer_iff src,operandAnswer_iff dst]
    constructor
    · rintro ⟨rows,h,s⟩
      exact ⟨rows,GroupedOperandRead.transfer h base right pos neg,s⟩
    · rintro ⟨rows,h,s⟩
      exact ⟨rows,GroupedOperandRead.transfer h base.symm left pos.symm neg.symm,s⟩
  sound := by
    intro A t k r p n b ct pre _ hit
    obtain ⟨_,read,pick⟩ := (operandAnswer_iff (RefState.source_of_steps ct pre)).mp hit
    exact GroupedOperandRead.agrees ct pre read pick

/-- The fifth branch observes the initial source window at budget zero. -/
def lookup (m : Nat) : Lookup := SingleScheduleAudit.combine (GroupedSourceAudit.lookup m) operandAnswer

theorem valid (m : Nat) : ProducerLookup (lookup m) :=
  (GroupedSourceAudit.valid m).combine operandValid

theorem lookup_iff (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    lookup m r p n = some b ↔ ∃ xs rows, xs.length ≤ m ∧ Read t r p n xs rows ∧
      BindingChoice.select rows = some b := by
  have src := RefState.source_of_steps ct pre
  constructor
  · intro hit
    cases old : GroupedSourceAudit.lookup m r p n with
    | some bit =>
      obtain rfl : bit = b := by simpa [lookup,SingleScheduleAudit.combine,old] using hit
      obtain ⟨xs,rows,len,read,sel⟩ := (GroupedSourceAudit.lookup_iff ct pre).mp old
      exact ⟨xs,rows,len,.inl read,sel⟩
    | none =>
      have op : operandAnswer r p n = some b := by simpa [lookup,SingleScheduleAudit.combine,old] using hit
      obtain ⟨rows,read,sel⟩ := (operandAnswer_iff src).mp op
      exact ⟨[],rows,Nat.zero_le _,.inr read,sel⟩
  · rintro ⟨xs,rows,len,prior | operand,sel⟩
    · have old := (GroupedSourceAudit.lookup_iff ct pre).mpr ⟨xs,rows,len,prior,sel⟩
      simp [lookup,SingleScheduleAudit.combine,old]
    · obtain rfl := operand.1
      have op := (operandAnswer_iff src).mpr ⟨rows,operand,sel⟩
      cases old : GroupedSourceAudit.lookup m r p n with
      | none => simp [lookup,SingleScheduleAudit.combine,old,op]
      | some bit =>
        obtain ⟨_,_,evidence,_⟩ := operand.2
        have same := ((GroupedSourceAudit.valid m).sound ct pre evidence.live old).symm.trans
          (GroupedOperandRead.agrees ct pre operand sel)
        simp [lookup,SingleScheduleAudit.combine,old,same]
/-- A fixed budget passes exactly when every commitment has its marked
    witness within that budget. Physical and source lengths are unrelated. -/
theorem accepts_iff (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u) :
    accepts (lookup m) r.past fs = true ↔ ∀ c ∈ contacts r.past fs, ∃ xs rows, xs.length ≤ m ∧
      Read t c.state c.positive c.negative xs rows ∧ BindingChoice.select rows = some c.answer := by
  rw [TraceSourceJoin.accepts_iff_contacts]
  constructor
  · intro all c mem
    obtain ⟨_,cp⟩ := TraceSourceJoin.reached pre path c mem
    exact (lookup_iff ct cp).mp (all c mem)
  · intro all c mem
    obtain ⟨_,cp⟩ := TraceSourceJoin.reached pre path c mem
    exact (lookup_iff ct cp).mpr (all c mem)

/-- A finite strict schedule is exactly a native schedule whose submitted
    frames pass at a single finite source budget. No source normal form or
    terminal graph is needed, and each fan may use a different script. -/
theorem trace_iff (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    Trace (Fires t) fs r u ↔ Trace (RefFire compareRequests) fs r u ∧
      ∃ m, accepts (lookup m) r.past fs = true := by
  rw [SourceTableSemantics.explained_iff ExtendedSourceMachine.compatible ct pre]
  apply and_congr_right
  intro path
  constructor
  · intro all
    let bounded (c : SourceHistoryJoin.Contact) (m : Nat) := ∃ xs rows, xs.length ≤ m ∧
      Read t c.state c.positive c.negative xs rows ∧ BindingChoice.select rows = some c.answer
    obtain ⟨m,yes⟩ := NativeUniformBudget.finite_budget (contacts r.past fs) bounded (by
      rintro _ _ _ h ⟨xs,rows,len,src,sel⟩
      exact ⟨xs,rows,Nat.le_trans len h,src,sel⟩) (by
      intro c mem
      obtain ⟨xs,rows,src,sel⟩ := all c mem
      exact ⟨xs.length,xs,rows,Nat.le_refl _,src,sel⟩)
    exact ⟨m,(accepts_iff ct pre path).mpr yes⟩
  · rintro ⟨m,pass⟩ c mem
    obtain ⟨xs,rows,_,read,sel⟩ := (accepts_iff ct pre path).mp pass c mem
    exact ⟨xs,rows,read,sel⟩

def check (m : Nat) (fs : List Frame) := SingleScheduleAudit.checkWith (lookup m) fs
def audit (m n : Nat) (A : Placement) (t : Term) := SingleScheduleAudit.auditWith (lookup m) n A t

theorem check_iff (ct : t.Closed) (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z) : check m fs = true ↔
      NativeCoverageTree.Covered (lookup m) compareRequests (refInit A t) :=
  SingleScheduleAudit.checkWith_iff (valid m) ct full halt

theorem audit_eq (ct : t.Closed) :
    audit m n A t = NativeCoverageTree.check (lookup m) compareRequests n (refInit A t) :=
  SingleScheduleAudit.auditWith_eq (valid m) ct

theorem uniform_of_halt (ct : t.Closed) (src : Trace (Fires t) fs (refInit A t) u)
    (halt : ReferenceCertificate.stopped u.net = true) :
    ∃ m, NativeCoverageTree.Covered (lookup m) compareRequests (refInit A t) := by
  obtain ⟨full,m,passed⟩ := (trace_iff ct (.nil (s := refInit A t))).mp src
  exact ⟨m,(check_iff ct full ((ReferenceCertificate.stopped_iff ..).mp halt)).mp passed⟩

end S8S10.PortOrigin.ExtendedSourceAudit
