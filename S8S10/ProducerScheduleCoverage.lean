import S8S10.ProducerBindingTransport
import S8S10.TraceContactCommit
import S8S10.ProducerEventDiamond
import S8S10.ProducerHistoryMachine

namespace S8S10.PortOrigin.ProducerScheduleCoverage

open ProducerHistoryMachine (Record decode labels machine)
open ProducerEventDiamond (Edge Formed)
open ProducerBindingTransport (Key key Same)
open TraceSourceJoin (contacts)
open SourceHistoryJoin (Contact)
open Schedule (Steps Trace Terminal)
open FrontCopyFanHistory (compareRequests)

abbrev Event := ProducerEventDiamond.Event Record Empty

def name (c : Contact) := key c.state c.positive c.negative

def events (past : List Frame) : List Frame → List Event
  | [] => []
  | f :: fs =>
    let r : RefState := ⟨f.before,past⟩
    ⟨.core f.action.positive (labels r f.positiveId f.action.positive),
     .core f.action.negative (labels r f.negativeId f.action.negative),
     GroupedReferenceProjection.charge f⟩ :: events (f :: past) fs

/-- Retain a failed producer lookup as an entry in the multiset. Only
    ordinary steps are omitted; losing an unrecognised fan is impossible. -/
def project (e : Event) : Option (Option Key) :=
  match e.pos,e.neg with
  | .core .dupPos p,.core .dupNeg n => some (do return (← p.2,← n.2))
  | _,_ => none

theorem detailed (ct : t.Closed) (pre : Steps (RefStep compareRequests) k (refInit A t) r)
    (tr : Trace (RefFire compareRequests) fs r u) :
    Trace (Edge machine) (events r.past fs) (graphOf (ProducerHistoryMachine.decode r)) (graphOf (ProducerHistoryMachine.decode u)) := by
  induction tr generalizing k with
  | nil => exact .nil
  | @cons r f s fs u edge _ ih =>
    have before : f.before = r.net := by cases edge; rfl
    have past : s.past = f :: r.past := by cases edge; rfl
    obtain ⟨patch,live,chosen,commit,after_⟩ := ProducerHistoryMachine.occurrence ct pre edge
    rw [events,before,← past]
    refine .cons ?_ (ih (pre.snoc ⟨_,edge⟩))
    rw [after_]
    simpa only [commit,noManagers,GroupedReferenceProjection.charge] using
      (Edge.fire (B := machine) live chosen)

theorem project_trace (tr : Trace (RefFire o) fs r u) :
    (events r.past fs).filterMap project = (contacts r.past fs).map name := by
  induction tr with
  | nil => rfl
  | @cons r f s fs u edge _ ih =>
    have past : s.past = f :: r.past := by cases edge; rfl
    cases edge with
    | @fire i j a b rhs active selected =>
      by_cases fan : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := fan
        simpa only [events,contacts,← past,List.filterMap_cons,frameOf,actionOf,project,name,key,labels] using
          congrArg (_ :: ·) ih
      · have noFan (p n : Record) (charge : Charge) :
            project ⟨.core a p,.core b n,charge⟩ = none := by
          unfold project
          split <;> simp_all
        simpa [events,contacts,← past,frameOf,actionOf,fan,noFan] using ih

private theorem formed (ct : t.Closed) :
    Formed [.neg] (graphOf (ProducerHistoryMachine.decode (refInit A t))) :=
  ⟨_,rfl,ProducerHistoryMachine.implementation.initialWF A t ct⟩

/-- A single completed schedule bounds the multiset of producer pairs even
    on prefixes of other schedules. Initial allocation names never appear
    in a successful key. -/
theorem prefix_keys (ct : t.Closed) (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z) (pre : Trace (RefFire compareRequests) ps (refInit A t) r) :
    ∃ rest, ((contacts [] fs).map name).Perm ((contacts [] ps).map name ++ rest) := by
  obtain ⟨tail,_,perm⟩ := ProducerEventDiamond.machine_prefix (formed ct) (detailed ct .nil full)
    (ProducerHistoryMachine.terminal ct full.steps halt) (detailed ct .nil pre)
  exact ⟨tail.filterMap project,by simpa only [List.filterMap_append,project_trace full,project_trace pre] using (perm.filterMap project)⟩

theorem complete_keys (ct : t.Closed) (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z) (other : Trace (RefFire compareRequests) ps (refInit A t) r)
    (end_ : Terminal (RefStep compareRequests) r) :
    ((contacts [] fs).map name).Perm ((contacts [] ps).map name) := by
  have labels := (ProducerEventDiamond.machine_completed (formed ct) (detailed ct .nil full)
    (detailed ct .nil other) (ProducerHistoryMachine.terminal ct full.steps halt)
    (ProducerHistoryMachine.terminal ct other.steps end_)).2
  simpa only [project_trace full,project_trace other] using labels.filterMap project

theorem contacts_append (past fs gs : List Frame) :
    contacts past (fs ++ gs) = contacts past fs ++ contacts (fs.reverse ++ past) gs := by
  induction fs generalizing past with
  | nil => simp [contacts]
  | cons f fs ih => simp [contacts,ih,List.append_assoc]

/-- Identify a waiting pair, even if a scheduler has not fired it yet.
    Fire just that pair after the supplied prefix to put its two producers
    into the terminal multiset. No bit or source table is used to match it. -/
theorem matches_live (ct : t.Closed) (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z)
    (named : ∀ c ∈ contacts [] fs, (key c.state c.positive c.negative).isSome = true)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    ∃ c ∈ contacts [] fs, Same c.state c.positive c.negative r p n := by
  obtain ⟨ps,path,_⟩ := pre.labels
  let m : Trace.Move := ⟨p,n,.dupPos,.dupNeg⟩
  let f := frameOf compareRequests r p n .dupPos .dupNeg
  have edge : RefFire compareRequests r f (NativeCoverageTree.next compareRequests r m) :=
    NativeCoverageTree.next_fire (o := compareRequests) (r := r) (m := m) ((First.mem_moves ..).mpr live)
  have extend := path.append (Trace.cons edge .nil)
  obtain ⟨rest,perm⟩ := prefix_keys ct full halt extend
  have hist : ps.reverse = r.past := by simpa [refInit] using (FixedReference.past_of_trace path).symm
  have mem : key r p n ∈ (contacts [] (ps ++ [f])).map name := by
    simp [contacts_append,contacts,hist,f,frameOf,actionOf,name]
  have inFull := perm.mem_iff.mpr (List.mem_append_left rest mem)
  obtain ⟨c,member,eq⟩ := List.mem_map.mp inFull
  obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp (named c member)
  exact ⟨c,member,k,found,eq.symm.trans found⟩

/-- One completed run carrying source-script evidence at each of its fans
    suffices for every schedule from this same compiled input. -/
theorem covered (ct : t.Closed) (full : Trace (RefFire compareRequests) fs (refInit A t) z)
    (halt : Terminal (RefStep compareRequests) z)
    (named : ∀ c ∈ contacts [] fs, (key c.state c.positive c.negative).isSome = true)
    (seen : ∀ c ∈ contacts [] fs, ∃ xs, c.seen xs) : SourceWindowExtension.Covers q v A t := by
  intro k r p n pre live _
  obtain ⟨c,mem,same⟩ := matches_live ct full halt named pre live
  obtain ⟨xs,obs⟩ := seen c mem
  obtain ⟨_,before⟩ := TraceSourceJoin.reached .nil full c mem
  obtain ⟨table,rows⟩ := (TraceBindingTables.identifies_iff (RefState.source_of_steps ct before)).mpr obs
  have seed := (RefState.initialNet_steps before).trans (RefState.initialNet_steps pre).symm
  obtain ⟨_,transported⟩ := ProducerBindingTransport.transport ct pre seed
    (TraceContactCommit.realized full c mem).1 live same rows
  have observed := (TraceBindingTables.identifies_iff (RefState.source_of_steps ct pre)).mp ⟨table,transported⟩
  exact Or.inr ((FanBindingPrefix.grouped_window_iff (RefState.source_of_steps ct pre)).mpr
    (.inr (.inr ⟨c.answer,xs,observed⟩)))

end S8S10.PortOrigin.ProducerScheduleCoverage
