import S8S10.BodyReturnExistingSites

namespace S8S10.PortOrigin.RepeatedBirthPublicComm
open BodyReturnExistingSites (repeatedKey repeated_named repeated_live repeated_public_prefix)
open RepeatedSource (source)
open RepeatedTrace (canonical)
open FiniteSourceHistory (initial)
open Development (Mark)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem closed : source.Closed :=
  (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)

def pins := (BinderSocketBirth.decode source canonical.initialNet repeatedKey).get (by decide +kernel)
theorem decoded : BinderSocketBirth.decode source canonical.initialNet repeatedKey = some pins :=
  (Option.some_get _).symm

/-- The existing two-axis birth decoder sees both uses of f and both uses
of x before the original outer beta. These are actual decoded marks. -/
theorem coordinates :
    pins.caller = (⟨[.fn],[]⟩ : Mark) ∧
    pins.object = (⟨[.arg,.body,.fn],[]⟩ : Mark) ∧
    pins.uses.first = [⟨RepeatedSource.siteF false,[]⟩] ∧
    pins.uses.second = [⟨RepeatedSource.siteF true,[]⟩] ∧
    pins.vars.first = [⟨RepeatedSource.siteX false,[]⟩] ∧
    pins.vars.second = [⟨RepeatedSource.siteX true,[]⟩] ∧ pins.restrictTo = none := by decide +kernel

private def body := (RepeatedLocalHistory.subtree (initial source) [.fn,.body]).get (by decide +kernel)
private def arg := (RepeatedLocalHistory.subtree (initial source) [.arg]).get (by decide +kernel)

/-- Only the original beta input is checked; no post-state read value,
current pairing choice, or equality of ForkKeys is a premise. -/
def window : BinderSocketBirth.Window pins (initial source) [] where
  app := ⟨[],[]⟩
  body := body
  arg := arg
  redex := by rfl
  binder := ⟨[.body,.fn],.app (.var 0) (.var 0),by rfl,by rfl⟩
  rows := by
    intro m hm
    have members : m = (⟨RepeatedSource.siteF false,[]⟩ : Mark) ∨
        m = (⟨RepeatedSource.siteF true,[]⟩ : Mark) := by
      simpa only [BinderSocketBirth.Pins.rows,coordinates.2.2.1,coordinates.2.2.2.1,
        List.singleton_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using hm
    rcases members with rfl | rfl
    · exact ⟨[.body,.fn,.arg,.fn],rfl,rfl⟩
    · exact ⟨[.body,.arg,.fn],rfl,rfl⟩
  cols := by
    intro x hx
    have members : x = (⟨RepeatedSource.siteX false,[]⟩ : Mark) ∨
        x = (⟨RepeatedSource.siteX true,[]⟩ : Mark) := by
      simpa only [BinderSocketBirth.Pins.cols,coordinates.2.2.2.2.1,coordinates.2.2.2.2.2.1,
        List.singleton_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using hx
    rcases members with rfl | rfl
    · exact ⟨[.body,.fn,.body,.fn],0,rfl,rfl,by decide +kernel⟩
    · exact ⟨[.body,.fn,.body,.arg],0,rfl,rfl,by decide +kernel⟩

-- Same proof as VariableHistorySearch.at_start; the standalone profile keeps
-- only its original Valid definition. No substitute validity predicate is used.
private theorem initial_valid (t : Term) :
    VariableHistorySearch.Valid t [] (VariableHistorySearch.start t) := by
  refine ⟨rfl,?_,?_⟩
  · intro x h mem
    change h ∈ (if _ then _ else []) at mem
    split at mem
    next yes =>
      obtain ⟨empty,isVar⟩ := Bool.and_eq_true_iff.mp yes
      simp only [Option.any_eq_true] at isVar
      obtain ⟨a,atPos,kind⟩ := isVar
      cases a with
      | var k =>
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨.source atPos,by cases x; simp_all [SourceVariableHistory.History.variable]⟩
      | lam | app => contradiction
    next => cases mem
  · intro x live
    obtain ⟨p,k,hx,leaf⟩ := VariableCopyBirth.var_iff.mp live
    change Source.subtermAt (initial t).erase p = some (.var k) at leaf
    rw [FiniteSourceHistory.initial_erase] at leaf
    obtain rfl := Option.some.inj ((SourceVariableHistory.at_source leaf).symm.trans hx)
    exact ⟨.source p,by simp [VariableHistorySearch.start,leaf]⟩

def table := pins.before (VariableHistorySeed.answer (Source.binderAt source)
  (VariableHistorySearch.start source))

theorem birth_report : BinderSocketBirth.computed source canonical.initialNet repeatedKey [[]] table := by
  refine ⟨closed,pins,[],[],VariableHistorySearch.start source,decoded,rfl,initial_valid source,⟨window⟩,?_⟩
  have same : InputGraphBindingLookup.input source closed = Source.binderAt source :=
    funext (InputGraphBindingLookup.input_eq closed)
  rw [same]; rfl

/-- The original occurrence/owner pairs, one in each cell of a product of
the outer f uses and inner x uses. -/
theorem cell (i j : Bool) : table i j = some
    [(Lineage.inserted ⟨RepeatedSource.siteF i,[]⟩ ⟨RepeatedSource.siteX j,[]⟩,
      Lineage.inserted ⟨RepeatedSource.siteF i,[]⟩ ⟨[.arg,.body,.fn],[]⟩)] := by
  cases i <;> cases j <;> decide +kernel

theorem chooses : BindingChoice.select table = some false := by decide +kernel

theorem raw_report : GeneralPortReference.raw source canonical.initialNet repeatedKey [[]] table := by
  have early : BinderReturnReference.reports source canonical.initialNet repeatedKey [[]] table :=
    .inl (.inl (.inl (.inr birth_report)))
  exact .inl (.inl (.inl (.inl (.inl (.inl early)))))

/-- Every legal raw report, including partial or conflicting ANN reports,
has support contained in this full four-cell report. -/
theorem confirmed_report : GeneralPortReference.meaning source canonical.initialNet repeatedKey [[]] table := by
  refine ⟨raw_report,?_⟩
  intro _ _ _ i j _
  simp [BindingChoice.binding,cell]

theorem public_choice (d : Bool) : SourceReportSchedules.Selects GeneralPortReference.meaning
    source canonical.initialNet repeatedKey d ↔ d = false := by
  have yes : SourceReportSchedules.Selects GeneralPortReference.meaning source canonical.initialNet repeatedKey false :=
    ⟨[[]],table,confirmed_report,chooses⟩
  exact ⟨fun other => PositiveReportSupport.consistent GeneralPortReference.raw other yes,
    fun eq => eq ▸ yes⟩

/-- Complete producer naming is recovered from the actual compiled prefix. -/
theorem complete_named : ∃ full, CompleteMeetingKeys.key source canonical 28 15 = some full := by
  have pre := RepeatedTrace.canonical_reachable (fun _ _ _ => false)
  obtain ⟨p,hp⟩ := (CompleteMeetingKeys.resident closed pre).mp repeated_live.2.1
  obtain ⟨n,hn⟩ := (CompleteMeetingKeys.resident closed pre).mp repeated_live.2.2.1
  exact ⟨(p,n),CompleteMeetingKeys.key_iff.mpr ⟨hp,hn⟩⟩

abbrev reader := CompleteKeyReference.reader (CompleteKeyReference.lift GeneralPortReference.meaning)

theorem lifted_choice (d : Bool) : SourceTableSemantics.Justifies reader source canonical 28 15 d ↔ d = false := by
  obtain ⟨full,named⟩ := complete_named
  simp only [SourceTableSemantics.Justifies,reader,CompleteKeyReference.report_iff named,
    SourceReportSchedules.reader,repeated_named,Option.some.injEq,exists_eq_left']
  exact public_choice d

def frame : Frame := frameOf (fun _ _ _ => false) canonical 28 15 .dupPos .dupNeg
def after : RefState :=
  ⟨contract nativeSignature canonical.net 28 15 .dupPos .dupNeg
    ((nativeRhs false .dupPos .dupNeg).getD default),frame :: canonical.past⟩

theorem public_comm : SourceTableSemantics.Fires reader source canonical frame after := by
  have edge : RefFire (fun _ _ _ => false) canonical frame after := .fire repeated_live (by rfl)
  apply SourceTableSemantics.of_justified edge
  intro bit paid
  have eq : bit = false := (Option.some.inj paid).symm
  exact (lifted_choice bit).mpr eq

/-- Nine actual native edges under the lifted public reader. The eighth
state has two waiting pairs; this trace chooses 28/15 next, with COMM justified
by the original birth report rather than by an oracle commitment. -/
theorem public_prefix_comm :
    ∃ fs, Schedule.Trace (SourceTableSemantics.Fires reader source) fs
      RepeatedTrace.initial after ∧ fs.length = 9 := by
  obtain ⟨fs,pre,len⟩ := repeated_public_prefix reader
  have append_ : ∀ {r s fs}, Schedule.Trace (SourceTableSemantics.Fires reader source) fs r s →
      Schedule.Trace (SourceTableSemantics.Fires reader source) [frame] s after →
      Schedule.Trace (SourceTableSemantics.Fires reader source) (fs ++ [frame]) r after := by
    intro r s fs h last
    induction h with
    | nil => exact last
    | cons e _ ih => exact .cons e (ih last)
  exact ⟨fs ++ [frame],append_ pre (.cons public_comm .nil),by simp [len]⟩

end S8S10.PortOrigin.RepeatedBirthPublicComm
