import S8S10.SourceBindingAgreement
import S8S10.SingleIdentityScheduleAudit
import S8S10.FrontCopyPrefixRead

namespace S8S10.PortOrigin.SourceReadMachine

open Schedule (Trace Steps Terminal)
open SourceBindingAgreement (Read)
open SingleIdentityScheduleAudit (lookup)
open FrontCopyFanHistory (compareRequests)
open SourceHistoryJoin (Contact)
open TraceSourceJoin (contacts)

/-- A complete ordered table selects a patch using only a finite marked
    source development and the producers of the currently wired principals. -/
def Justifies (t : Term) (r : RefState) (p n : Nat) (bit : Bool) : Prop :=
  ∃ xs rows, Read t r p n xs rows ∧ BindingChoice.select rows = some bit

/-- A native interaction together with source evidence for every fan
    commitment it makes. Ordinary interactions need no source witness.
    The bit in the constant oracle only instantiates the native RHS. -/
def Fires (t : Term) (r : RefState) (f : Frame) (u : RefState) : Prop :=
  (∃ b : Bool, RefFire (fun _ _ _ => b) r f u) ∧
  ∀ b, f.action.pairing = some b → Justifies t r f.positiveId f.negativeId b

theorem bounded_iff (ct : t.Closed)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    lookup m r p n = some b ↔ ∃ xs rows, xs.length ≤ m ∧
      Read t r p n xs rows ∧ BindingChoice.select rows = some b := by
  rw [SingleIdentityScheduleAudit.lookup_iff ct pre]
  constructor
  · rintro ⟨xs,bound,seen⟩
    obtain ⟨rows,read,selected⟩ := (SourceBindingAgreement.read_iff (RefState.source_of_steps ct pre)).mpr seen
    exact ⟨xs,rows,bound,read,selected⟩
  · rintro ⟨xs,rows,bound,read,selected⟩
    exact ⟨xs,bound,(SourceBindingAgreement.read_iff (RefState.source_of_steps ct pre)).mp ⟨rows,read,selected⟩⟩

theorem agrees (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (evidence : Justifies t r p n b) : compareRequests r p n = b := by
  obtain ⟨xs,rows,read,selected⟩ := evidence
  rcases (SourceBindingAgreement.read_iff (RefState.source_of_steps ct pre)).mp ⟨rows,read,selected⟩ with old | hit
  · cases b with
    | false => exact (DynamicBinderSpec.agreement ct pre ⟨xs,false,old⟩).2
    | true => exact (FanBindingSearch.agreement ct pre ⟨xs,old⟩).2
  · exact (GeneralIdentityBindings.agreement ct pre hit).2

private theorem as_constant (edge : RefFire o r f u) : ∃ b : Bool, RefFire (fun _ _ _ => b) r f u := by
  cases edge with
  | @fire i j a b rhs active rule => exact ⟨_,RefFire.fire active rule⟩

theorem of_justified (edge : RefFire o r f u)
    (evidence : ∀ b, f.action.pairing = some b → Justifies t r f.positiveId f.negativeId b) : Fires t r f u :=
  ⟨as_constant edge,evidence⟩

/-- Soundness is proved from the source step, including at the very first
    interaction. It does not require a separately given physical run. -/
theorem native (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (edge : Fires t r f u) : RefFire compareRequests r f u := by
  obtain ⟨⟨_,step⟩,src⟩ := edge
  exact SourcePrefixReplay.switch_step step (fun b h => agrees ct pre (src b h))

def Explained (t : Term) (r : RefState) (fs : List Frame) : Prop :=
  ∀ c ∈ contacts r.past fs, Justifies t c.state c.positive c.negative c.answer

private theorem cons_iff (step : RefFire o r f v) :
    Explained t r (f :: fs) ↔
      (∀ b, f.action.pairing = some b → Justifies t r f.positiveId f.negativeId b) ∧ Explained t v fs := by
  have hist : v.past = f :: r.past := by cases step; rfl
  have net : f.before = r.net := by cases step; rfl
  cases h : f.action.pairing <;> simp [Explained,contacts,h,hist,net]

private theorem reflect (ct : t.Closed) (path : Trace (Fires t) fs r u)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    Trace (RefFire compareRequests) fs r u ∧ Explained t r fs := by
  induction path generalizing k with
  | nil => exact ⟨.nil,by simp [Explained,contacts]⟩
  | cons edge _ ih =>
    have step := native ct pre edge
    obtain ⟨rest,cert⟩ := ih (pre.snoc ⟨_,step⟩)
    exact ⟨.cons step rest,(cons_iff step).mpr ⟨edge.2,cert⟩⟩

private theorem realize (path : Trace (RefFire o) fs r u) (cert : Explained t r fs) :
    Trace (Fires t) fs r u := by
  induction path with
  | nil => exact .nil
  | cons edge _ ih =>
    have ⟨head,tail⟩ := (cons_iff edge).mp cert
    exact .cons ⟨as_constant edge,head⟩ (ih tail)

theorem explained_iff (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    Trace (Fires t) fs r u ↔ Trace (RefFire compareRequests) fs r u ∧ Explained t r fs :=
  ⟨fun src => reflect ct src pre,fun ⟨path,windows⟩ => realize path windows⟩

private theorem budget_iff (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (path : Trace (RefFire compareRequests) fs r u) :
    Explained t r fs ↔ ∃ m, SourcePrefixReplay.accepts (lookup m) r.past fs = true := by
  constructor
  · intro windows
    let bounded (c : Contact) (m : Nat) := ∃ xs rows, xs.length ≤ m ∧
      Read t c.state c.positive c.negative xs rows ∧ BindingChoice.select rows = some c.answer
    obtain ⟨m,ok⟩ := NativeUniformBudget.finite_budget (contacts r.past fs) bounded (by
      rintro c i j le ⟨xs,rows,len,seen,sel⟩; exact ⟨xs,rows,Nat.le_trans len le,seen,sel⟩) (by
      intro c mem; obtain ⟨xs,rows,seen,sel⟩ := windows c mem
      exact ⟨xs.length,xs,rows,Nat.le_refl _,seen,sel⟩)
    refine ⟨m,(TraceSourceJoin.accepts_iff_contacts ..).mpr ?_⟩
    intro c mem
    obtain ⟨_,reach⟩ := TraceSourceJoin.reached pre path c mem
    exact (bounded_iff ct reach).mpr (ok c mem)
  · rintro ⟨m,ok⟩ c mem
    obtain ⟨_,reach⟩ := TraceSourceJoin.reached pre path c mem
    obtain ⟨xs,rows,_,read,chosen⟩ := (bounded_iff ct reach).mp ((TraceSourceJoin.accepts_iff_contacts ..).mp ok c mem)
    exact ⟨xs,rows,read,chosen⟩

/-- Exact finite trace characterization from any reached history, including
    a residual history on a divergent input. The endpoint and every frame
    are identical. Source scripts at distinct contacts may differ. -/
theorem trace_iff (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    Trace (Fires t) fs r u ↔ Trace (RefFire compareRequests) fs r u ∧
      ∃ m, SourcePrefixReplay.accepts (lookup m) r.past fs = true := by
  constructor
  · intro src
    obtain ⟨path,exposed⟩ := reflect ct src pre
    exact ⟨path,(budget_iff ct pre path).mp exposed⟩
  · rintro ⟨path,checked⟩
    exact realize path ((budget_iff ct pre path).mpr checked)

/-- A source-certified run to a graph with no native active step gives
    a uniform source budget even for other schedules. Requiring a genuine
    native terminal excludes a partial reader getting stuck at an open fan. -/
theorem uniform_of_halt (ct : t.Closed) (src : Trace (Fires t) fs (refInit A t) u)
    (halt : Terminal (RefStep compareRequests) u) :
    ∃ m, NativeCoverageTree.Covered (lookup m) compareRequests (refInit A t) := by
  obtain ⟨path,m,ok⟩ := (trace_iff ct (.nil (s := refInit A t))).mp src
  exact ⟨m,(SingleIdentityScheduleAudit.check_iff ct path halt).mp ok⟩

end S8S10.PortOrigin.SourceReadMachine
