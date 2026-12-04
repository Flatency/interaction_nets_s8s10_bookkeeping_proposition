import S8S10.PortHistoryDecoder
import S8S10.PortHistorySelection

namespace S8S10.PortOrigin.PortHistoryExposure

open Source (Addr)
open GroupedLambdaSockets (Sockets)
open PortHistory (Window Plan History sourceRead)
private abbrev decoder := PortHistoryDecoder.decode
open ProducerBindingTransport (key Key)
open SourceReportSchedules (Selects)
open SparseGroupedSource (wires)
open FiniteSourceHistory (initial run)
open Schedule (Trace)

set_option maxRecDepth 200000
set_option maxHeartbeats 12000000

def dup : Term := .lam (.app (.var 0) (.var 0))
def program : Term := .app GroupedSelfLive.outer (.lam (.app dup (.app dup GroupedSelfLive.gated)))
def place : Placement := fun p => p == [] || p == [.arg,.body] || p == [.arg,.body,.arg]
theorem closed : program.Closed := by simp [program,dup,GroupedSelfLive.outer,GroupedSelfLive.gated,Term.Closed,Term.Scoped]

abbrev comm : Oracle := fun _ _ _ => false
abbrev seed := refInit place program
def state (n : Nat) := Nat.repeat (ReferenceDriver.tick comm) n seed
abbrev stop := state 49
def name : Key := (key stop 161 137).get (by decide +kernel)
def firstName : Key := (key (state 47) 100 129).get (by decide +kernel)
theorem named : key stop 161 137 = some name := (Option.some_get _).symm
theorem first_named : key (state 47) 100 129 = some firstName := (Option.some_get _).symm

theorem native (n : Nat) : Trace (RefFire comm) (state n).past.reverse seed (state n) := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix comm n seed
  obtain ⟨fs,tr,_⟩ := pre.labels
  change Trace (RefFire comm) fs seed (state n) at tr
  have back : (state n).past = fs.reverse := by simpa only [seed,refInit,List.append_nil] using FixedReference.past_of_trace tr
  exact (show (state n).past.reverse = fs by simp [back]).symm ▸ tr

/-- Exactly two earlier fan decisions occur along the 49 native
    driver ticks. The first one differs from the usual native baseline. -/
theorem encounters : stop.past.length = 49 ∧ HistoryOracle.LiveFan stop 161 137 ∧
    (TraceSourceJoin.contacts [] stop.past.reverse).map (fun c =>
      (c.state.past.length,c.positive,c.negative,c.answer,FrontCopyFanHistory.compareRequests c.state c.positive c.negative)) =
      [(47,100,129,false,true),(48,157,133,false,false)] := by decide +kernel

private def innerPath : Addr := [.arg,.body,.arg,.arg,.fn]
private def innerUse (i : Bool) : Addr := [.arg,.body,.arg,.fn,.body,if i then .arg else .fn]
private def middleUse (i : Bool) : Addr := [.arg,.body,.fn,.body,if i then .arg else .fn]
private def axis (origin : Addr) (trail : Bool → List Addr) : GroupedLambdaSockets.Axis :=
  ⟨[⟨origin,trail false⟩],[⟨origin,trail true⟩]⟩
private def tickets (trail : Bool → List Addr) : Sockets :=
  ⟨axis innerPath (fun i => [innerUse i]),axis (innerPath ++ [.body]) trail⟩

def first := tickets (fun i => [innerUse i])
def second := tickets (fun i => [middleUse i,innerUse true])
def third := tickets (fun i => [GroupedResidualPins.outerUse i,middleUse true,innerUse true])
abbrev plan := Plan.cross (.cross (.start (.body first)) true (.body second)) true (.body third)

private def triple : Plan → Option (Sockets × Sockets × Sockets)
  | .cross (.cross (.start (.body x)) true (.body y)) true (.body z) => some (x,y,z)
  | _ => none

private theorem triple_iff : triple q = some (a,b,c) ↔ q = .cross (.cross (.start (.body a)) true (.body b)) true (.body c) := by
  constructor
  · intro h
    unfold triple at h
    split at h <;> try contradiction
    cases h; rfl
  · rintro rfl; rfl

theorem decoded : decoder seed.net name = some plan := by
  have check : (decoder seed.net name).bind triple = some (first,second,third) := by decide +kernel
  obtain ⟨q,hit,h⟩ := Option.bind_eq_some_iff.mp check
  exact hit.trans (congrArg some (triple_iff.mp h))

theorem first_decoded : decoder seed.net firstName = some (.start (.body first)) := by
  apply PortHistoryDecoder.start_body <;> decide +kernel

/-- Contract the inner duplicator, its enclosing duplicator and the outer
    application. All three source windows can be taken at this one snapshot. -/
def script : List Addr := [[.arg,.body,.arg],[.arg,.body],[]]
def snapshot := (run (initial program) script).get (by decide +kernel)
theorem ran : run (initial program) script = some snapshot := (Option.some_get _).symm
def account : History program plan script snapshot :=
  ((History.start (.body first) ran).cross true (.body second) (ds := []) (by rfl)).cross true (.body third) (ds := []) (by rfl)

def lengths (s : PortHistory.Table) := [false,true].flatMap fun i => [false,true].map fun j =>
  ((s.visible i j).map List.length,(s.wires i j).length)

theorem source_cells :
    lengths ((Window.body first).source program snapshot) = [(some 4,4),(some 0,0),(some 0,0),(some 4,4)] ∧
    lengths (((Window.body first).source program snapshot).extend ((Window.body second).source program snapshot) snapshot true) =
      [(some 0,0),(some 0,0),(some 2,2),(some 2,2)] ∧
    lengths (account.read (sourceRead program)) = [(some 0,0),(some 0,0),(some 1,1),(some 1,1)] := by decide +kernel

/-- The first native COMM has affirmative diagonal source evidence for ANN.
    Static fork separation excludes contrary wires on every legal script. -/
theorem first_choice (b : Bool) :
    Selects (PositiveReportSupport.confirmed (PortHistorySelection.raw decoder)) program seed.net firstName b ↔ b = true := by
  have ann : Selects (PositiveReportSupport.confirmed (PortHistorySelection.raw decoder)) program seed.net firstName true := by
    apply PositiveReportSupport.ann_iff.mpr
    exact ⟨(PortHistorySelection.raw_iff first_decoded).mpr ⟨_,_,History.start (.body first) ran,by decide +kernel⟩,
      PortHistorySelection.no_cross first_decoded (fun i j ne => by cases i <;> cases j <;> first | contradiction | decide +kernel)⟩
  exact ⟨fun yes => PositiveReportSupport.consistent _ yes ann,fun e => e ▸ ann⟩

/-- After crossing column 1 of the diagonal first window, row 0 is
    permanently empty, including after any source reductions between windows. -/
theorem row_empty (h : History program plan ps s) (j : Bool) (z : PortHistory.Wire) :
    z ∉ (h.read (sourceRead program)).wires false j := by
  intro mem
  cases h with
  | cross mid _ _ _ =>
    obtain ⟨_,a,_,am⟩ := PortHistory.Table.extend_mem.mp mem
    cases mid with
    | cross beginning _ _ _ =>
      obtain ⟨_,b,_,bm⟩ := PortHistory.Table.extend_mem.mp am
      cases beginning with
      | start _ legal => exact SparseForkSeparation.no_wire (by decide +kernel :
          SparseForkSeparation.separated program first false true = true) b ⟨_,_,legal,bm⟩

theorem no_choice (b : Bool) : ¬ Selects (PortHistorySelection.raw decoder) program seed.net name b := by
  rw [PortHistorySelection.raw_iff decoded]
  rintro ⟨_,_,hist,sel⟩
  have fits := (((BindingChoice.select_eq_some_iff _ _).mp sel).2 b).mpr rfl
  have positive := (fits false false).mp (by cases b <;> rfl)
  obtain ⟨ws,read,yes⟩ := (Option.any_eq_true ..).mp positive
  obtain ⟨z,hz⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using yes)
  rw [PortHistorySelection.visible hist read] at hz
  exact row_empty hist false z hz

namespace Admitted

open FrontCopyFanHistory (compareRequests)
open SourceTableSemantics (Fires)
open SourceReportSchedules (reader)
open TraceSourceJoin (contacts)
open PortHistorySelection (raw)
open PositiveReportSupport (confirmed)
open Schedule (Steps MaximalRun Unlabelled)

abbrev meaning := confirmed (raw decoder)
def lastState := Nat.repeat (ReferenceDriver.tick compareRequests) 112 seed
abbrev frames := lastState.past.reverse

theorem native : Trace (RefFire compareRequests) frames seed lastState := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 112 seed
  obtain ⟨fs,tr,_⟩ := pre.labels
  change Trace (RefFire compareRequests) fs seed lastState at tr
  have back : lastState.past = fs.reverse := by simpa only [seed,refInit,List.append_nil] using FixedReference.past_of_trace tr
  exact (show frames = fs by simp [frames,back]).symm ▸ tr

def sameCheckpoint : (p : Plan) → History program p script snapshot
  | .start w => .start w ran
  | .cross q b w => (sameCheckpoint q).cross b w (ds := []) (by rfl)

private def checkPlan (p : Plan) (b : Bool) :=
  BindingChoice.select ((sameCheckpoint p).read (sourceRead program)).visible == some b &&
  (!b || (SparseForkSeparation.separated program p.last.tickets false true &&
    SparseForkSeparation.separated program p.last.tickets true false))

private theorem choice (got : decoder seed.net k = some p) (ok : checkPlan p d = true) :
    ∀ b, Selects meaning program seed.net k b ↔ b = d := by
  obtain ⟨occ,sep⟩ := Bool.and_eq_true_iff.mp ok
  have witness : PortHistorySelection.Witness program p d := ⟨script,snapshot,sameCheckpoint p,beq_iff_eq.mp occ⟩
  have has : Selects meaning program seed.net k d := by
    cases d
    · exact (PortHistorySelection.comm_iff got).mpr witness
    · simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true] at sep
      refine PositiveReportSupport.ann_iff.mpr ⟨(PortHistorySelection.raw_iff got).mpr witness,PortHistorySelection.no_cross got ?_⟩
      intro i j ne
      cases i <;> cases j <;> first | contradiction | exact sep.1 | exact sep.2
  exact fun _ => ⟨fun other => PositiveReportSupport.consistent _ other has,fun e => e ▸ has⟩

private def tables (c : SourceHistoryJoin.Contact) := (key c.state c.positive c.negative).any fun k =>
  (decoder seed.net k).any fun p => checkPlan p c.answer

set_option maxHeartbeats 0 in
private theorem checked : (contacts [] frames).all tables = true := by decide +kernel

theorem snapshot_selection {c} (mem : c ∈ contacts [] frames) :
    ∃ k q, key c.state c.positive c.negative = some k ∧ PortHistoryDecoder.decode seed.net k = some q ∧
      BindingChoice.select ((sameCheckpoint q).read (sourceRead program)).visible = some c.answer := by
  obtain ⟨k,id_,h⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp checked c mem)
  obtain ⟨q,got,bit⟩ := (Option.any_eq_true ..).mp h
  exact ⟨k,q,id_,got,beq_iff_eq.mp (Bool.and_eq_true_iff.mp bit).1⟩

def value : Term := .lam (.app (.app (.var 0) dup) dup)
theorem normalized : program.NormalFormOf value := Term.normalizeFor_sound (fuel := 60) (by decide +kernel)

theorem stops : NoActivePair nativeSignature lastState.net ∧ lastState.past.length = 112 ∧
    Readback.graphRoot? (graphOf lastState.net) = some value := by
  refine ⟨(ref_terminal_iff compareRequests _).mp ((ReferenceCertificate.stopped_iff ..).mp (by decide +kernel)),?_⟩
  decide +kernel

/-- The same three legal source beta steps supply all fourteen joint tables.
    Every ANN also uses separation of both off-diagonal cells on every history. -/
theorem certificate : TerminalReportTables.Decisions meaning place program frames lastState := by
  refine ⟨⟨_,native⟩,stops.1,?_⟩
  intro c member
  obtain ⟨k,id_,h⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp checked c member)
  obtain ⟨p,got,ok⟩ := (Option.any_eq_true ..).mp h
  exact ⟨k,id_,choice got ok⟩

abbrev Site := Nat × Nat × Nat × List Bool
def site? (c : SourceHistoryJoin.Contact) : Option Site := do
  let k ← key c.state c.positive c.negative
  let q ← decoder seed.net k
  let cols := PortHistoryDecoder.columns q
  guard (cols.length ≥ 2)
  return (c.state.past.length,c.positive,c.negative,cols)

def sites : List Site := [(73,176,76,[true,true]),(74,175,80,[false,true]),
  (76,178,88,[true,false]),(77,177,92,[false,false])]

set_option maxHeartbeats 0 in
theorem profile : (contacts [] frames).length = 14 ∧ (contacts [] frames).filterMap site? = sites ∧
    ((contacts [] frames).filter (fun c => (site? c).isSome)).all (fun c => c.answer) = true := by decide +kernel

/-- Each of the four depth-two contacts occurs on a prefix admitted by the
    source reader. The bit follows from its source witnesses and exclusions. -/
theorem exposure (at_ : u ∈ sites) : ∃ r k q,
    Steps (Unlabelled (Fires (reader meaning) program)) u.1 seed r ∧ HistoryOracle.LiveFan r u.2.1 u.2.2.1 ∧
    key r u.2.1 u.2.2.1 = some k ∧ decoder seed.net k = some q ∧ PortHistoryDecoder.columns q = u.2.2.2 ∧
    ∀ b, Selects meaning program seed.net k b ↔ b = true := by
  rw [← profile.2.1] at at_
  obtain ⟨c,hc,got⟩ := List.mem_filterMap.mp at_
  obtain ⟨k,atK,h⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨q,atQ,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp h
  cases tail
  have src := certificate.paths.1
  obtain ⟨n,pre⟩ := TraceSourceJoin.reached (seed := seed) .nil src c hc
  have path : Steps (Unlabelled (Fires (reader meaning) program)) n seed c.state :=
    (SourceAllowedRuns.AgreesFrom.prefixes (certificate.agrees closed)).mpr pre
  obtain ⟨fs,tr,len⟩ := pre.labels
  have L : c.state.past.length = n := by simp [FixedReference.past_of_trace tr,seed,refInit,len]
  have live := (TraceContactCommit.realized src c hc).1
  have yes := List.all_eq_true.mp profile.2.2 c (List.mem_filter.mpr ⟨hc,Option.isSome_iff_exists.mpr ⟨_,got⟩⟩)
  obtain ⟨name_,found,chosen⟩ := certificate.choices c hc
  cases Option.some.inj (found.symm.trans atK)
  exact ⟨c.state,k,q,by simpa only [L] using path,live,atK,atQ,rfl,fun b => (chosen b).trans (congrArg (b = ·) yes).to_iff⟩

theorem maximal (path : MaximalRun (Unlabelled (Fires (reader meaning) program)) seed out) :
    ∃ z, out = some (112,z) ∧ Readback.graphRoot? (graphOf z.net) = some value ∧
      ∀ v, ResidualRequestReadback.observation.denotes z v ↔ v = value := by
  obtain ⟨z,done_,graph⟩ := certificate.maximal closed path
  have seen := (congrArg Readback.graphRoot? graph).trans stops.2.2
  exact ⟨z,by simpa only [frames,List.length_reverse,stops.2.1] using done_,seen,fun v => by
    change RetainedRoot.atRoot _ _ _ ↔ _
    simp [RetainedRoot.atRoot,seen,eq_comm]⟩

end Admitted

end S8S10.PortOrigin.PortHistoryExposure
