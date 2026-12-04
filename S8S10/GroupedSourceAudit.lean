import S8S10.GroupedForkSearch
import S8S10.GroupedSourceMachine

namespace S8S10.PortOrigin.GroupedSourceAudit

open GroupedSourceMachine (Read Fires)
open SourcePrefixReplay (Lookup accepts)
open FrontCopyFanHistory (compareRequests)
open Schedule (Steps Trace Terminal)
open SingleScheduleAudit (ProducerLookup)
open TraceSourceJoin (contacts)

/-- The source budget counts steps *before* the witnessed source beta.
    The grouped arm can always read from the initial marked term. Both
    arms obtain their decision by testing a complete table. -/
def lookup (m : Nat) : Lookup := SingleScheduleAudit.combine (SingleIdentityScheduleAudit.lookup m) GroupedForkSearch.answer

theorem valid (m : Nat) : ProducerLookup (lookup m) :=
  (SingleIdentityScheduleAudit.valid m).combine GroupedForkSearch.valid

theorem lookup_iff (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    lookup m r p n = some b ↔ ∃ xs rows, xs.length ≤ m ∧ Read t r p n xs rows ∧
      BindingChoice.select rows = some b := by
  constructor
  · intro hit
    cases old : SingleIdentityScheduleAudit.lookup m r p n with
    | some bit =>
      obtain rfl : bit = b := by simpa [lookup,SingleScheduleAudit.combine,old] using hit
      obtain ⟨xs,rows,len,read,select⟩ := (SourceReadMachine.bounded_iff ct pre).mp old
      exact ⟨xs,rows,len,.inl read,select⟩
    | none =>
      have grouped : GroupedForkSearch.answer r p n = some b := by
        simpa [lookup,SingleScheduleAudit.combine,old] using hit
      obtain ⟨rows,read,select⟩ := (GroupedForkSearch.initial_iff ct pre).mp grouped
      exact ⟨[],rows,Nat.zero_le _,.inr read,select⟩
  · rintro ⟨xs,rows,len,oldRead | groupRead,select⟩
    · have hit := (SourceReadMachine.bounded_iff ct pre).mpr ⟨xs,rows,len,oldRead,select⟩
      simp [lookup,SingleScheduleAudit.combine,hit]
    · have grouped := (GroupedForkSearch.answer_iff ct pre).mpr ⟨xs,rows,groupRead,select⟩
      cases old : SingleIdentityScheduleAudit.lookup m r p n with
      | none => simp [lookup,SingleScheduleAudit.combine,old,grouped]
      | some bit =>
        obtain ⟨_,loc,_⟩ := GroupedForkRead.value groupRead
        have same := ((SingleIdentityScheduleAudit.sound m) ct pre loc.active old).symm.trans
          (GroupedForkRead.agrees ct pre groupRead select)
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
  rw [SourceTableSemantics.explained_iff GroupedSourceMachine.compatible ct pre]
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

end S8S10.PortOrigin.GroupedSourceAudit
