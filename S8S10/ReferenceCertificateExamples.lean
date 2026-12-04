import S8S10.ReferenceCertificate
import S8S10.GroupedCompletedExamples
import S8S10.GroupedThreeUseReference

namespace S8S10.ReferenceCertificateExamples

open PortOrigin
open PortOrigin.Source (Addr)
open FiniteSourceHistory (initial)

/-- Each pair chooses a physical redex. The lineage replay checks the site
    and derives the active fan choice from its source rows. -/
def repeatedSites : List (Nat × Nat) :=
 [(2,1),(3,0),(4,20),(5,21),(19,23),(27,24),(30,22),(11,10),(31,8),(30,6),(12,33),(35,29),
  (34,26),(13,37),(43,38),(42,40),(14,45),(47,39),(46,41),(44,15),(57,48),(56,49),(16,36),
  (57,55),(60,50),(56,54),(64,52),(58,59),(62,63),(61,51),(69,70),(66,67),(65,53),(70,71),
  (32,17),(9,71),(72,73),(7,70),(71,72)]

def openSites : List (Nat × Nat) :=
 [(1,0),(2,14),(3,15),(4,18),(5,19),(7,6),(23,21),(9,8),(10,26),(27,22),(12,11),(34,29),
  (33,30),(41,31),(25,36),(48,40),(47,44),(17,45),(47,32),(52,20),(24,51),(28,54),(42,55),
  (53,46),(57,56),(35,13),(39,61),(43,60),(38,65),(58,67),(66,63),(37,64),(48,70),(69,62)]

/-- Source redex positions are relative to the term immediately before the
    indicated β contraction. Consecutive positions may therefore coincide. -/
def repeatedMoves : List Addr :=
  [[],[.body,.fn,.arg],[.body,.fn,.arg],[.body,.fn,.arg],
   [.body,.arg],[.body,.arg],[.body,.arg]]

def openMoves : List Addr :=
  [[],[.body,.fn],[.body,.fn],[.body,.fn],[.body,.arg,.body],[.body,.arg,.body]]

/-- The two selected source cuts supply the rows used by the older lineage
    oracle. At every fan the replay insists on a unique supported choice. -/
def openInput : Lineage.Input :=
  { OpenFrontPorts.input with rows := Development.rows Source.openSource [[],Source.innerRedex] }

private def endpoint (I : Lineage.Input) (sites : List (Nat × Nat)) : RefState :=
  ((Lineage.replay I sites).getD default).ref

private theorem played (live : (Lineage.replay I sites).isSome) :
    Schedule.Steps (RefStep (Lineage.oracle I)) sites.length ⟨I.net,[]⟩ (endpoint I sites) := by
  obtain ⟨state,hit⟩ := Option.isSome_iff_exists.mp live
  simpa [endpoint,hit] using Lineage.replay_sound hit

def repeatedEnd := endpoint RepeatedMeetings.input repeatedSites

def openEnd := endpoint openInput openSites

/-- Both the concrete reference path and the exact source-only certificate
    are part of the result. -/
structure Accepted (o : Oracle) (A : Placement) (t nf : Term) (n : Nat) (r : RefState)
    (moves : List Addr) : Prop where
  reachable : Schedule.Steps (RefStep o) n (refInit A t) r
  passed : ReferenceCertificate.check r moves = some nf
  terminal : Schedule.Terminal (RefStep o) r

private theorem accepted (closed : t.Closed) (reached : Schedule.Steps (RefStep o) n (refInit A t) r)
    (passed : ReferenceCertificate.check r moves = some nf) : Accepted o A t nf n r moves :=
  ⟨reached,passed,((ReferenceCertificate.exists_check_iff closed reached).mp ⟨moves,passed⟩).1⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem repeated : Accepted (Lineage.oracle RepeatedMeetings.input) RepeatedTrace.placement
    RepeatedSource.source HistoryOracle.RepeatedFullRuns.normalForm 39 repeatedEnd repeatedMoves := by
  apply accepted
  · exact (no_unresolved_iff_closed RepeatedTrace.placement _).mp (by decide +kernel)
  · exact played (I := RepeatedMeetings.input) (sites := repeatedSites) (by decide +kernel)
  · decide +kernel

theorem open_copy : Accepted (Lineage.oracle openInput) Source.openPlace Source.openSource
    GroupedCompletedExamples.openNormal 34 openEnd openMoves := by
  apply accepted
  · exact (no_unresolved_iff_closed Source.openPlace _).mp (by decide +kernel)
  · exact played (I := openInput) (sites := openSites) (by decide +kernel)
  · decide +kernel

def threeMoves : List Addr := [[],[.fn],[]]

/-- The same three source addresses certify the final state of every maximal
    reference schedule of the three-use term, independently of its past. -/
theorem three_all (run : Schedule.MaximalRun (RefStep GroupedThreeUseReference.oracle)
    GroupedThreeUseReference.start outcome) :
    ∃ r, outcome = some (12,r) ∧
      Accepted GroupedThreeUseReference.oracle allLAPP ThreeUseLocalDomain.source
        GroupedThreeUseRuns.nf 12 r threeMoves := by
  obtain ⟨r,fs,g,last,trace,halt,root,raw,rEq,cost⟩ := GroupedThreeUseReference.every_reference_schedule run
  have work := zeroManager_trace_cost GroupedThreeUseRuns.initial (GroupedThreeUseRuns.trace_physical raw)
  have len : fs.length = 12 := by simpa using (work.symm.trans cost)
  have path : Schedule.Steps (RefStep GroupedThreeUseReference.oracle) 12
      (refInit allLAPP ThreeUseLocalDomain.source) r := len ▸ trace.steps
  have decode := RefState.source_of_steps ThreeUseLocalDomain.closed path
  have stopped := (ReferenceCertificate.stopped_iff _ _).mpr halt
  have read := (Readback.graphRoot_spec (graphOf r.net) GroupedThreeUseRuns.nf).mp root
  have history : ((FiniteSourceHistory.run (initial ThreeUseLocalDomain.source) threeMoves).map
      Development.Marked.erase) = some GroupedThreeUseRuns.nf := by decide +kernel
  obtain ⟨window,steps,nf⟩ := Option.map_eq_some_iff.mp history
  refine ⟨r,last,path,?_,halt⟩
  simp [ReferenceCertificate.check,stopped,decode,read,steps,nf,guard,GroupedThreeUseRuns.nf,Term.normal]

end S8S10.ReferenceCertificateExamples
