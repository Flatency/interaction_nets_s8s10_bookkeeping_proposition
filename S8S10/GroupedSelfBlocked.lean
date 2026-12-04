import S8S10.GroupedSelfConsequences

namespace S8S10.PortOrigin.GroupedSelfBlocked

open GroupedSelfLive (src place meeting)
open GroupedSelfConsequences (seed after fires)
open FiniteSourceHistory (initial run step redexAddresses)
open Source (Addr)
open SourceReportSchedules (Selects reader)
open SourceTableSemantics (Justifies)
open ResidualCutReference (reports)
open ProducerBindingTransport (key)
open Schedule (Trace Unlabelled MaximalRun)

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

private def gate : Addr := Source.innerRedex ++ [.arg]
private def afterGate := (step (initial src) gate).get (by decide +kernel)
private theorem check_prefix (ps qs) (s : Lamping.Lambda.Labelled.LTerm) :
    AffineOccurrenceTransport.check s (ps ++ qs) = true → AffineOccurrenceTransport.check s ps = true := by
  induction ps generalizing s with
  | nil => simp [AffineOccurrenceTransport.check]
  | cons p ps ih =>
    simp only [List.cons_append,AffineOccurrenceTransport.check]
    split <;> simp_all +contextual

private theorem affine_prefix (h : AffineOccurrenceTransport.affine t (xs ++ ys) = true) :
    AffineOccurrenceTransport.affine t xs = true := by
  unfold AffineOccurrenceTransport.affine AffineOccurrenceTransport.paths at *
  rw [List.map_append] at h
  exact check_prefix _ _ _ h

/-- Before the outer and inner duplicators, only the affine gate may
    contract. A rejected prefix cannot become affine by adding steps. -/
theorem affine_runs (aff : AffineOccurrenceTransport.affine src ps = true) (ran : run (initial src) ps = some s) :
    (ps = [] ∧ s = initial src) ∨ (ps = [gate] ∧ s = afterGate) := by
  cases ps with
  | nil => exact Or.inl ⟨rfl,(Option.some.inj ran).symm⟩
  | cons p ps =>
    obtain ⟨s₁,one,rest⟩ := Option.bind_eq_some_iff.mp ran
    have red := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,one⟩
    have fixed : p = [] ∨ p = Source.innerRedex ∨ p = gate := by
      simpa only [show redexAddresses (initial src) = [[],Source.innerRedex,gate] by rfl,
        List.mem_cons,List.not_mem_nil,or_false] using red
    have first := affine_prefix (xs := [p]) (ys := ps) aff
    have atGate : p = gate := by
      rcases fixed with rfl | rfl | yes
      · exact Bool.noConfusion ((show AffineOccurrenceTransport.affine src [[]] = false by decide +kernel).symm.trans first)
      · exact Bool.noConfusion ((show AffineOccurrenceTransport.affine src [Source.innerRedex] = false by decide +kernel).symm.trans first)
      · exact yes
    subst p
    have same : s₁ = afterGate := Option.some.inj (one.symm.trans (Option.some_get _).symm)
    subst s₁
    cases ps with
    | nil => exact Or.inr ⟨rfl,(Option.some.inj rest).symm⟩
    | cons p ps =>
      obtain ⟨s₂,two,_⟩ := Option.bind_eq_some_iff.mp rest
      have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,two⟩
      have fixed : p = [] ∨ p = Source.innerRedex := by
        simpa only [show redexAddresses afterGate = [[],Source.innerRedex] by rfl,
          List.mem_cons,List.not_mem_nil,or_false] using mem
      have second := affine_prefix (xs := [gate,p]) (ys := ps) aff
      rcases fixed with rfl | rfl
      · exact Bool.noConfusion ((show AffineOccurrenceTransport.affine src [gate,[]] = false by decide +kernel).symm.trans second)
      · exact Bool.noConfusion ((show AffineOccurrenceTransport.affine src [gate,Source.innerRedex] = false by decide +kernel).symm.trans second)

/-- After the first COMM, discharge every available ordinary interaction. -/
def moves : List S8S10.PortOrigin.Trace.Move :=
  [⟨24,15,.dupPos,.eraNeg⟩,⟨10,21,.lapp,.dupNeg⟩,⟨22,35,.lam,.dupNeg⟩,
   ⟨38,30,.dupPos,.eraNeg⟩,⟨23,34,.lam,.dupNeg⟩,⟨44,31,.dupPos,.eraNeg⟩,
   ⟨3,17,.lam,.nfrcNeg⟩,⟨4,50,.lapp,.nfrcNeg⟩,⟨5,51,.lapp,.app⟩,
   ⟨49,53,.nfrcPos,.app⟩,⟨57,54,.nfrcPos,.app⟩,⟨60,52,.nfrcPos,.nfrcNeg⟩,
   ⟨19,59,.lam,.nfrcNeg⟩,⟨33,62,.lapp,.nfrcNeg⟩,⟨37,63,.lam,.app⟩,
   ⟨43,41,.lam,.eraNeg⟩,⟨65,47,.eraPos,.eraNeg⟩,⟨61,27,.nfrcPos,.dupNeg⟩,
   ⟨18,56,.lam,.nfrcNeg⟩,⟨32,72,.lapp,.nfrcNeg⟩,⟨36,73,.lam,.app⟩,
   ⟨42,40,.lam,.eraNeg⟩,⟨75,46,.eraPos,.eraNeg⟩,⟨71,26,.nfrcPos,.dupNeg⟩]
def stop := S8S10.PortOrigin.Trace.runScript (after false) moves
abbrev frames := stop.past.reverse
def p (b : Bool) := if b then 29 else 28
def n (b : Bool) := if b then 45 else 39
def pair (b : Bool) := (key stop (p b) (n b)).get (by cases b <;> decide +kernel)

theorem named (b : Bool) : key stop (p b) (n b) = some (pair b) := (Option.some_get _).symm

theorem remaining : First.moves stop.net = [⟨29,45,.dupPos,.dupNeg⟩,⟨28,39,.dupPos,.dupNeg⟩] := by decide +kernel

theorem live (b : Bool) : HistoryOracle.LiveFan stop (p b) (n b) := by cases b <;> decide +kernel

/-- Neither remaining pair has any report. In the residual reader only
    the two possible affine snapshots need a finite check. -/
theorem no_report (b : Bool) (xs w) : ¬ reports src seed.net (pair b) xs w := by
  rintro ((old|copied)|⟨ps,s,e,aff,ran,hit,_,_⟩)
  · exact ReturnCoverageAudit.missing_no_report GroupedSelfLive.closed (by cases b <;> decide +kernel) old
  · have pin := (CopiedPinSeparation.pins_defined copied false false).1
    have off : (DynamicCopySockets.pin seed.net (pair b).1 false).isSome = false := by cases b <;> decide +kernel
    simp [off] at pin
  · rcases affine_runs aff ran with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · have off : (ResidualInitialCut.read seed.net (pair b) (initial src)).isNone = true := by cases b <;> decide +kernel
      simp [hit] at off
    · have off : (ResidualInitialCut.read seed.net (pair b) afterGate).isNone = true := by cases b <;> decide +kernel
      simp [hit] at off

theorem missing (b d : Bool) : ¬ Justifies (reader reports) src stop (p b) (n b) d := by
  rw [SharedInputGraphSpec.named _ (named b),show stop.initialNet = seed.net by decide +kernel]
  exact fun ⟨xs,w,rd,_⟩ => no_report b xs w rd

/-- After the initial six unconditional steps, only the COMM at (20,25)
    needs a reader decision to reach this state. -/
theorem path_if (R : SourceTableSemantics.Reader) (firstOK : Justifies R src meeting 20 25 false) :
    Trace (SourceTableSemantics.Fires R src) frames seed stop := by
  let o : Oracle := fun _ _ _ => false
  have go := S8S10.PortOrigin.Trace.script_reachable o (after false) moves (by decide +kernel)
  obtain ⟨fs,tail_,_⟩ := go.labels
  change Trace (RefFire o) fs (after false) stop at tail_
  let first := GroupedSelfConsequences.frame false
  have past : stop.past.reverse = meeting.past.reverse ++ first :: fs := by
    simp only [FixedReference.past_of_trace tail_,List.reverse_append,List.reverse_reverse]
    change (first :: meeting.past).reverse ++ fs = _
    simp
  rw [show frames = _ from past]
  have comm : SourceTableSemantics.Fires R src meeting first (after false) := by
    obtain ⟨raw,_⟩ := GroupedSelfLive.fire false
    refine ⟨raw,fun b bit => ?_⟩
    have e : false = b := Option.some.inj bit
    exact e ▸ firstOK
  refine (GroupedSelfLive.legal R).append (.cons comm (SourceTableSemantics.realize tail_ ?_))
  intro c mem
  have get : fs = frames.drop (after false).past.length := by
    have eq : frames = (meeting.past.reverse ++ [first]) ++ fs := by rw [List.append_assoc]; exact past
    have len : (after false).past.length = (meeting.past.reverse ++ [first]).length := by rfl
    rw [eq,len,List.drop_left]
  change c ∈ TraceSourceJoin.contacts (after false).past fs at mem
  rw [get,show TraceSourceJoin.contacts (after false).past (frames.drop (after false).past.length) = [] by rfl] at mem
  contradiction

theorem path : Trace fires frames seed stop :=
  path_if _ (GroupedSelfLive.justified false)

theorem terminal_if (R : SourceTableSemantics.Reader)
    (absent : ∀ b d, ¬ Justifies R src stop (p b) (n b) d) :
    Schedule.Terminal (Unlabelled (SourceTableSemantics.Fires R src)) stop := by
  rintro z ⟨f,⟨b,edge⟩,why⟩
  cases edge with
  | @fire i j a nTag rhs active rule =>
    have mem := (First.mem_moves stop.net ⟨i,j,a,nTag⟩).mpr active
    rw [remaining] at mem
    rcases List.mem_cons.mp mem with h | h
    · cases h
      exact absent true b (why b rfl)
    · cases List.mem_singleton.mp h
      exact absent false b (why b rfl)

theorem terminal_reader : Schedule.Terminal (Unlabelled fires) stop :=
  terminal_if _ missing

theorem deadlock : MaximalRun (Unlabelled fires) seed (some (31,stop)) ∧
    HistoryOracle.LiveFan stop 28 39 ∧ HistoryOracle.LiveFan stop 29 45 :=
  ⟨.finite ((show frames.length = 31 by decide +kernel) ▸ path.steps) terminal_reader,live false,live true⟩

theorem not_covered : ¬ SourceDecisionView.Covered (reader reports) ReachableSourceReference.closedInputs := by
  intro h
  let site : SourceDecisionView.Site (reader reports) ReachableSourceReference.closedInputs :=
    ⟨place,src,GroupedSelfLive.closed,frames,stop,28,39,path,live false⟩
  obtain ⟨b,yes⟩ := h site
  exact missing false b yes

/-- In the 37-step native replay the two ANN choices following COMM name the
    very same pairs as at the deadlock. Neither bit has source evidence. -/
theorem replay_blocked :
    let sites := TraceSourceJoin.contacts [] (GroupedSelfConsequences.frames false)
    sites.map (fun c => key c.state c.positive c.negative) =
      [some GroupedSelfLive.pair,some (pair false),some (pair true)] := by decide +kernel

private theorem empty_tail (tr : Trace E xs r z) (halt : Schedule.Terminal (Unlabelled E) r) : xs = [] := by
  cases tr with
  | nil => rfl
  | cons h _ => exact (halt _ ⟨_,h⟩).elim

theorem distinct_lengths : frames.length = 31 ∧ (GroupedSelfConsequences.frames true).length = 35 := by decide +kernel

/-- These two source-admitted maximal traces cannot satisfy the finite
    agreement law, even without assigning any meaning to either endpoint. -/
theorem no_finite_law : ¬ SourceFiniteAgreement.Law (reader reports) := by
  intro law
  obtain ⟨xs,ys,r,z,l,h,perm,_,_⟩ := law GroupedSelfLive.closed place .nil path GroupedSelfConsequences.ann_trace
  have hAnn : Schedule.Terminal (Unlabelled fires) (GroupedSelfConsequences.last true) := by
    cases GroupedSelfConsequences.ann_maximal with | finite _ ht => exact ht
  have eq := perm.length_eq
  simp only [empty_tail l terminal_reader,empty_tail h hAnn,List.append_nil,List.length_map,
    distinct_lengths.1,distinct_lengths.2] at eq
  contradiction

/-- No local graph machine can replay both reader-terminal histories from
    one initial state to physical halts with exactly their visible commits.
    The conclusion allows arbitrary records, manager tags and silent steps. -/
theorem no_terminal_replays (B : Implementation R M) {s t u : Live B}
    (left : Trace (LiveFire B) xs s t) (right : Trace (LiveFire B) ys s u)
    (endL : Schedule.Terminal (RunStep B) t) (endR : Schedule.Terminal (RunStep B) u)
    (commitsL : xs.filterMap Charge.commit = frames.map Frame.action)
    (commitsR : ys.filterMap Charge.commit = (GroupedSelfConsequences.frames true).map Frame.action) : False := by
  have same := ((PhysicalSquare.same_cost left right endL endR 0).2.1.filterMap Charge.commit).length_eq
  simp only [commitsL,commitsR,List.length_map,distinct_lengths.1,distinct_lengths.2] at same
  contradiction

end S8S10.PortOrigin.GroupedSelfBlocked
