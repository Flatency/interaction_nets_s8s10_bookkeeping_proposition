import S8S10.GroupedConservativeBlocked

namespace S8S10.PortOrigin.FrozenSevenContacts

open GroupedSelfLive (src nf closed)
open GroupedConservativeAudit (seed g atStep frames first)
open GroupedConservativeGap (WindowSite pair missing)
open SourceReportSchedules (Reports reader Selects)
open SourceTableSemantics (Fires Justifies)
open ProducerBindingTransport (Key key)
open TraceSourceJoin (contacts)
open GroupedResidualCertificate (entry)
open TerminalReportTables (Decisions)
open Schedule (Trace MaximalRun Unlabelled)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

inductive Site where
  | first
  | window (site : WindowSite)
  | missing (right : Bool)
  deriving DecidableEq

def sites : List Site :=
  [.first,.window .left,.window .right,.window .nested,.missing false,.missing true,.window .final_]

def name : Site → Key
  | .first => first
  | .window s => pair s
  | .missing b => missing b

def answer : Site → Bool
  | .first => false
  | _ => true

private theorem listed (s : Site) : s ∈ sites := by
  cases s with
  | first => decide
  | window z => cases z <;> decide
  | missing b => cases b <;> decide

/-- The order is the order of fan meetings on the 61-step witness. -/
theorem entries : (contacts [] (frames 61)).map entry = sites.map (fun s => (some (name s),answer s)) := by
  decide +kernel

theorem distinct_names : (sites.map name).Nodup := by decide +kernel

private theorem identifies {c} (mem : c ∈ contacts [] (frames 61)) :
    ∃ s, key c.state c.positive c.negative = some (name s) ∧ c.answer = answer s := by
  have hit := List.mem_map_of_mem (f := entry) mem
  rw [entries] at hit
  obtain ⟨s,_,eq⟩ := List.mem_map.mp hit
  exact ⟨s,congrArg Prod.fst eq.symm,congrArg Prod.snd eq.symm⟩

private theorem occurs (s : Site) :
    ∃ c ∈ contacts [] (frames 61), key c.state c.positive c.negative = some (name s) ∧ c.answer = answer s := by
  have hit := List.mem_map_of_mem (f := fun z => (some (name z),answer z)) (listed s)
  rw [← entries] at hit
  obtain ⟨c,mem,eq⟩ := List.mem_map.mp hit
  exact ⟨c,mem,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

def Choices (D : Reports) : Prop := ∀ s b, Selects D src g (name s) b ↔ b = answer s

/-- Following this one trace only needs its seven positive witnesses. It can
    still be followed if the reader allows another bit at one of its keys. -/
theorem trace_iff (D : Reports) :
    Trace (Fires (reader D) src) (frames 61) seed (atStep 61) ↔
      ∀ s, Selects D src g (name s) (answer s) := by
  have path := GroupedConservativeAudit.raw 61
  constructor
  · intro run s
    obtain ⟨c,mem,named,bit⟩ := occurs s
    have hit := SourceReportSchedules.explained run c mem
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil path c mem
    rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps pre,bit] at hit
    exact hit
  · intro picks
    apply SourceTableSemantics.realize path
    intro c mem
    obtain ⟨s,named,bit⟩ := identifies mem
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil path c mem
    rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps pre,bit]
    exact picks s

/-- Certifying all interleavings also requires that each of the seven keys
    exclude the opposite bit. No consistency hypothesis is made elsewhere. -/
theorem certificate_iff (D : Reports) :
    Decisions D allLAPP src (frames 61) (atStep 61) ↔ Choices D := by
  constructor
  · intro cert s b
    obtain ⟨c,mem,atSite,bit⟩ := occurs s
    obtain ⟨k,named,choices⟩ := cert.choices c mem
    cases Option.some.inj (named.symm.trans atSite)
    exact (choices b).trans (by rw [bit])
  · intro choices
    refine ⟨⟨_,GroupedConservativeAudit.raw 61⟩,GroupedConservativeBlocked.native_comparison.2.2.1,?_⟩
    intro c mem
    obtain ⟨s,named,bit⟩ := identifies mem
    exact ⟨name s,named,fun b => (choices s b).trans (by rw [bit])⟩

/-- Previously established decisions transport at the first meeting and
    the four binder windows. The two remaining keys have no old decision. -/
theorem extension_iff {D : Reports}
    (keeps : GroupedResidualRegression.Preserves GroupedResidualReports.interpretation D src g) :
    Decisions D allLAPP src (frames 61) (atStep 61) ↔
      ∀ side b, Selects D src g (missing side) b ↔ b = true := by
  rw [certificate_iff]
  constructor
  · exact fun choices side b => choices (.missing side) b
  · intro fresh site b
    cases site with
    | first =>
      exact (keeps ⟨false,GroupedConservativeAudit.first_comm⟩).trans GroupedConservativeAudit.first_choice
    | window z =>
      have old := (GroupedConservativeGap.window_choice z).mpr rfl
      exact (keeps ⟨true,old⟩).trans (GroupedConservativeGap.window_choice z)
    | missing side => exact fresh side b

theorem preserves_of_body {D : Reports}
    (keeps : GroupedResidualRegression.Preserves BodyReportExtension.meaning D src g) :
    GroupedResidualRegression.Preserves GroupedResidualReports.interpretation D src g := by
  intro k b occupied
  obtain ⟨d,hit⟩ := occupied
  have same (x : Bool) : Selects BodyReportExtension.meaning src g k x ↔
      Selects GroupedResidualReports.interpretation src g k x := BodyReportExtension.preserves closed ⟨d,hit⟩
  exact (keeps ⟨d,(same d).mpr hit⟩).trans (same b)

/-- A conservative extension of the body reader has the same two obligations. -/
theorem body_extension_iff {D : Reports}
    (keeps : GroupedResidualRegression.Preserves BodyReportExtension.meaning D src g) :
    Decisions D allLAPP src (frames 61) (atStep 61) ↔
      ∀ side b, Selects D src g (missing side) b ↔ b = true := extension_iff (preserves_of_body keeps)

/-- Identify any waiting fan along any reader-admitted prefix on this
    input, even if it was not the next move of the recorded schedule. -/
theorem waiting (choices : Choices D) (pre : Trace (Fires (reader D) src) fs seed r)
    (live : HistoryOracle.LiveFan r p n) :
    ∃ s, key r p n = some (name s) ∧ ∀ b, Justifies (reader D) src r p n b ↔ b = answer s := by
  have cert := (certificate_iff D).mpr choices
  have raw := (SourceAllowedRuns.AgreesFrom.prefixes (cert.agrees closed)).mp pre.steps
  obtain ⟨c,mem,k,there,here⟩ := cert.enabled closed raw live
  obtain ⟨s,named,_⟩ := identifies mem
  cases Option.some.inj (there.symm.trans named)
  refine ⟨s,here,fun b => ?_⟩
  rw [SharedInputGraphSpec.named _ here,RefState.initialNet_of_steps raw]
  exact choices s b

theorem covered (choices : Choices D) : SourceTableReference.Covered (reader D) allLAPP src := by
  intro fs r p n pre live
  obtain ⟨s,_,exactBit⟩ := waiting choices pre live
  exact ⟨_,(exactBit (answer s)).mpr rfl⟩

theorem maximal (choices : Choices D) (run : MaximalRun (Unlabelled (Fires (reader D) src)) seed out) :
    ∃ z, out = some (61,z) ∧ graphOf z.net = graphOf (atStep 61).net ∧
      Readback.graphRoot? (graphOf z.net) = some nf ∧
      ∀ v, ResidualRequestReadback.observation.denotes z v ↔ LampingProjection.LampingResult src v := by
  obtain ⟨z,fin,graph⟩ := ((certificate_iff D).mpr choices).maximal closed run
  obtain ⟨_,len,_,root⟩ := GroupedConservativeBlocked.native_comparison
  have readback := (congrArg Readback.graphRoot? graph).trans root
  refine ⟨z,len ▸ fin,graph,readback,fun v => ?_⟩
  change RetainedRoot.atRoot (graphOf z.net) _ v ↔ LampingProjection.LampingResult src v
  simp only [RetainedRoot.atRoot,readback,LampingProjection.lampingResult_iff closed]
  exact ⟨fun h => h ▸ GroupedSelfLive.normalized,fun h => GroupedSelfLive.normalized.unique h⟩

namespace Alternative

/-- Node numbers specify the witness schedule only. Admission of that schedule
    below is checked against the seven producer keys. -/
private def oracle (l r : Bool) : Oracle := fun _ p n =>
  if p == 50 && n == 11 then false else if p == 84 && n == 97 then l else if p == 88 && n == 101 then r else true

def cost (l r : Bool) := 61 + (if l then 0 else 6) + (if r then 0 else 6)
def stop (l r : Bool) := Nat.repeat (ReferenceDriver.tick (oracle l r)) (cost l r) seed
abbrev labels (l r : Bool) := (stop l r).past.reverse

def bit (l r : Bool) : Site → Bool
  | .missing false => l
  | .missing true => r
  | s => answer s

private theorem raw (l r : Bool) : Trace (RefFire (oracle l r)) (labels l r) seed (stop l r) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix (oracle l r) (cost l r) seed
  obtain ⟨fs,path,_⟩ := pre.labels
  change Trace (RefFire (oracle l r)) fs seed (stop l r) at path
  rw [show labels l r = fs by simp [labels,FixedReference.past_of_trace path,seed,refInit]]
  exact path

theorem entries (l r : Bool) : (contacts [] (labels l r)).map entry =
    sites.map (fun s => (some (name s),bit l r s)) := by cases l <;> cases r <;> decide +kernel

private theorem terminal (l r : Bool) : NoActivePair nativeSignature (stop l r).net := by
  apply (ref_terminal_iff (oracle l r) _).mp
  apply ReferenceDriver.next_none.mp
  apply Option.isNone_iff_eq_none.mp
  cases l <;> cases r <;> decide +kernel

theorem maximal_of_picks (picks : ∀ s, Selects D src g (name s) (bit l r s)) :
    MaximalRun (Unlabelled (Fires (reader D) src)) seed (some (cost l r,stop l r)) := by
  have path : Trace (Fires (reader D) src) (labels l r) seed (stop l r) := by
    apply SourceTableSemantics.realize (raw l r)
    intro c mem
    change c ∈ contacts [] (labels l r) at mem
    have hit := List.mem_map_of_mem (f := entry) mem
    rw [entries l r] at hit
    obtain ⟨s,_,eq⟩ := List.mem_map.mp hit
    have named : key c.state c.positive c.negative = some (name s) := congrArg Prod.fst eq.symm
    have ans : c.answer = bit l r s := congrArg Prod.snd eq.symm
    obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil (raw l r) c mem
    rw [SharedInputGraphSpec.named _ named,RefState.initialNet_of_steps pre,ans]
    exact picks s
  have len : (labels l r).length = cost l r := by cases l <;> cases r <;> decide +kernel
  apply MaximalRun.finite (len ▸ path.steps)
  rintro z ⟨f,⟨b,edge⟩,_⟩
  exact (ref_terminal_iff (fun _ _ _ => b) _).mpr (terminal l r) z ⟨f,edge⟩

private theorem check_blocked : ∀ l r : Bool, (l && r) = false →
    (Readback.graphRoot? (graphOf (stop l r).net)).isNone = true ∧
    SoleFanAncestry.separate (stop l r).past = false ∧
    GroupedConservativeBlocked.blocked (stop l r).net (ResidualRequestAlignment.keyAt (stop l r))
      5 ⟨[],fun _ => [],.pin 0⟩ = true := by decide +kernel

/-- One COMM at the two holes leads to a 67-step halt. Two COMM decisions
    lead to a 73-step halt. For all three endpoints the retained reader
    fails for every fuel. -/
theorem no_denotation (wrong : (l && r) = false) (v : Term) :
    ¬ ResidualRequestReadback.observation.denotes (stop l r) v := by
  obtain ⟨bare,together,failed⟩ := check_blocked l r wrong
  change ¬ RetainedRoot.atRoot (graphOf (stop l r).net)
    (IntervalRoot.shared ResidualRequestAlignment.keyAt (stop l r)) v
  simp only [RetainedRoot.atRoot,Option.isNone_iff_eq_none.mp bare,IntervalRoot.shared,together,
    Bool.false_eq_true,if_false]
  rintro ⟨fuel,hit⟩
  exact Option.noConfusion ((GroupedConservativeBlocked.blocked_sound failed fuel).symm.trans hit)

end Alternative

/-- A preserving reader admits the common prefix at which both missing
    producers are simultaneously waiting. -/
theorem prefix39 (keeps : GroupedResidualRegression.Preserves GroupedResidualReports.interpretation D src g) :
    Trace (Fires (reader D) src) (frames 39) seed (atStep 39) := by
  have path := GroupedConservativeAudit.raw 39
  apply SourceTableSemantics.realize path
  intro c mem
  obtain ⟨ps,w,⟨k,named,rd⟩,sel⟩ := SourceReportSchedules.explained GroupedConservativeGap.legal c mem
  obtain ⟨_,pre⟩ := TraceSourceJoin.reached .nil path c mem
  have base := RefState.initialNet_of_steps pre
  rw [base] at rd
  have old : Selects GroupedResidualReports.interpretation src g k c.answer := ⟨ps,w,rd,sel⟩
  rw [SharedInputGraphSpec.named _ named,base]
  exact (keeps ⟨_,old⟩).mpr old

/-- Require each maximal run on this input to finish with a denoted source
    normal form. The cost is left unspecified in this predicate. -/
def Correct (D : Reports) : Prop := ∀ {out}, MaximalRun (Unlabelled (Fires (reader D) src)) seed out →
    ∃ n z, out = some (n,z) ∧ ∃ v, ResidualRequestReadback.observation.denotes z v ∧
      LampingProjection.LampingResult src v

/-- With the five established decisions preserved, coverage and correctness
    force the two ANN choices. The other three combinations have native,
    fully admitted terminal counterexamples if their bits are selected. -/
theorem covered_correct_iff (keeps : GroupedResidualRegression.Preserves GroupedResidualReports.interpretation D src g) :
    SourceTableReference.Covered (reader D) allLAPP src ∧ Correct D ↔
      ∀ side b, Selects D src g (missing side) b ↔ b = true := by
  constructor
  · rintro ⟨cover,correct⟩
    have available (side : Bool) : ∃ b, Selects D src g (missing side) b := by
      obtain ⟨b,hit⟩ := cover (prefix39 keeps) (GroupedConservativeGap.both_live side)
      rw [SharedInputGraphSpec.named _ (GroupedConservativeGap.same_state side),
        RefState.initialNet_of_steps (GroupedConservativeAudit.raw 39).steps] at hit
      exact ⟨b,hit⟩
    have forced {l r} (left : Selects D src g (missing false) l) (right : Selects D src g (missing true) r) :
        l = true ∧ r = true := by
      apply Bool.and_eq_true_iff.mp
      cases eq : l && r with
      | true => rfl
      | false =>
        have picks (s : Site) : Selects D src g (name s) (Alternative.bit l r s) := by
          cases s with
          | first => exact (keeps ⟨false,GroupedConservativeAudit.first_comm⟩).mpr GroupedConservativeAudit.first_comm
          | window z =>
            have old := (GroupedConservativeGap.window_choice z).mpr rfl
            exact (keeps ⟨true,old⟩).mpr old
          | missing side => cases side with | false => exact left | true => exact right
        obtain ⟨_,z,fin,v,seen,_⟩ := correct (Alternative.maximal_of_picks (l := l) (r := r) picks)
        have same : Alternative.stop l r = z := (Prod.mk.inj (Option.some.inj fin)).2
        exact (Alternative.no_denotation eq v (same.symm ▸ seen)).elim
    obtain ⟨l,left⟩ := available false
    obtain ⟨r,right⟩ := available true
    obtain ⟨rfl,rfl⟩ := forced left right
    intro side b
    cases side with
    | false => exact ⟨fun h => (forced h right).1,by rintro rfl; exact left⟩
    | true => exact ⟨fun h => (forced left h).2,by rintro rfl; exact right⟩
  · intro bits
    have choices := (certificate_iff D).mp ((extension_iff keeps).mpr bits)
    refine ⟨covered choices,fun run => ?_⟩
    obtain ⟨z,fin,_,_,reads⟩ := maximal choices run
    have result := (LampingProjection.lampingResult_iff closed).mpr GroupedSelfLive.normalized
    exact ⟨61,z,fin,nf,(reads nf).mpr result,result⟩

end S8S10.PortOrigin.FrozenSevenContacts
