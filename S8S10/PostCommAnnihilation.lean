import S8S10.BeforeFirstMeeting
import S8S10.SoleFanSuffix

namespace S8S10.PortOrigin.PostCommAnnihilation

open GroupedRequestMachine (Node Record erase)
open GroupedReferenceProjection (Framed)
open SoleFanAncestry (ancestor Fan)
open SoleFanPhysical (recordKey)
open SoleFanSuffix (SeedAgrees keys)
open BeforeFirstMeeting (noComm)

/-- Looking through the last part of a history and then the first part uses
    the same physical ancestor as looking through the entire history at once. -/
theorem ancestor_append (later earlier : List Frame) (n : Nat) :
    ancestor (later ++ earlier) n = (ancestor later n).bind (ancestor earlier) := by
  induction later generalizing n with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.cons_append,ancestor]
    by_cases old : n < f.before.nextId
    · by_cases used : n = f.positiveId ∨ n = f.negativeId <;> simp [old,used,ih]
    · by_cases pairing : f.action.pairing.isSome <;> simp only [old,if_false,pairing,if_true]
      · rfl
      · by_cases left : f.action.positive = .dupPos
        · simp [left,ih]
        · by_cases right : f.action.negative = .dupNeg <;> simp [left,right,ih]

/-- The actual ANN patch inserts no nodes. Every remaining node, including
    its entire BK record, is one of the old nodes outside the two principals. -/
theorem ann_survivor (edge : Framed g f h) (ann : f.action.pairing = some true)
    (live : (n,cell) ∈ h.nodes) :
    (n,cell) ∈ g.nodes ∧ ancestor [f] n = some n := by
  cases edge with
  | @fire c u action site pair fired commit =>
    obtain ⟨i,j,pa,nb⟩ := site
    cases pa with
    | manager _ m => exact nomatch m
    | core a p =>
      cases nb with
      | manager _ m => exact nomatch m
      | core b q =>
        obtain ⟨k,rule,eq⟩ := Option.bind_eq_some_iff.mp fired
        cases eq
        obtain ⟨bit,_,rest⟩ := Option.bind_eq_some_iff.mp rule
        obtain ⟨rhs,native,eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        cases Option.some.inj commit
        change (actionOf a b bit).pairing = some true at ann
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ : (a = .dupPos ∧ b = .dupNeg) ∧ bit = true := by
          by_cases both : a = .dupPos ∧ b = .dupNeg
          · exact ⟨both,by simpa [actionOf,both] using ann⟩
          · simp [actionOf,both] at ann
        have empty : rhs.nodes = [] := by
          have checked : (nativeRhs true .dupPos .dupNeg).map Net.nodes = some [] := rfl
          simpa only [native,Option.map_some,Option.some.injEq] using checked
        change (n,cell) ∈ g.nodes.filter _ ++ (rhs.nodes.map _).map _ at live
        simp only [empty,List.map_nil,List.append_nil,List.mem_filter] at live
        obtain ⟨mem,outside⟩ := live
        change (n != i && n != j) = true at outside
        obtain ⟨ni,nj⟩ := Bool.and_eq_true_iff.mp outside
        exact ⟨mem,by simp [ancestor,GroupedReferenceProjection.erase_next,Net.lt_nextId_of_mem mem,
          bne_iff_ne.mp ni,bne_iff_ne.mp nj]⟩

private theorem step (edge : Framed g f h) (off : (f.action.pairing != some false) = true)
    (live : (n,.core tag rec) ∈ h.nodes) (fan : Fan tag) :
    ∃ i a p, (i,Cell.core a p) ∈ g.nodes ∧ Fan a ∧ ancestor [f] n = some i ∧ recordKey rec = recordKey p := by
  cases eq : f.action.pairing with
  | none =>
    exact SoleFanSuffix.ancestor_record (Schedule.Trace.cons edge .nil)
      (by simp [SoleFanAncestry.separate,eq]) live fan
  | some b =>
    cases b with
    | false => simp [eq] at off
    | true =>
      obtain ⟨mem,anc⟩ := ann_survivor edge eq live
      exact ⟨n,tag,rec,mem,fan,anc,rfl⟩

/-- An arbitrary number of ANN steps may be interspersed with copies.
    Every live fan traces back to a fan of the starting graph with its key. -/
theorem ancestor_record (run : Schedule.Trace Framed fs g h) (off : noComm fs.reverse = true)
    (mem : (n,.core tag rec) ∈ h.nodes) (fan : Fan tag) :
    ∃ i a p, (i,.core a p) ∈ g.nodes ∧ Fan a ∧ ancestor fs.reverse n = some i ∧ recordKey rec = recordKey p := by
  induction run generalizing n tag rec with
  | nil => exact ⟨n,tag,rec,mem,fan,rfl,rfl⟩
  | @cons s f u tail t edge rest ih =>
    have parts : noComm tail.reverse = true ∧ (f.action.pairing != some false) = true := by
      simpa [noComm,List.reverse_cons] using off
    obtain ⟨i,a,p,mid,isFan,arrived,lastKey⟩ := ih parts.1 mem fan
    obtain ⟨j,b,q,old,orig,first,firstKey⟩ := step edge parts.2 mid isFan
    exact ⟨j,b,q,old,orig,by simp [List.reverse_cons,ancestor_append,arrived,first],lastKey.trans firstKey⟩

private theorem carry (run : Schedule.Trace Framed fs g h) (off : noComm fs.reverse = true)
    (seedAgrees : SeedAgrees g seed encode) : SeedAgrees h (keys seed fs.reverse) encode := by
  intro n tag rec mem fan
  obtain ⟨i,a,p,old,isFan,ancestry,same⟩ := ancestor_record run off mem fan
  simpa only [keys,ancestry,Option.bind_some] using same.trans (seedAgrees i a p old isFan)

theorem key_of_trace (run : Schedule.Trace Framed fs g h) (off : noComm fs.reverse = true)
    (ids : (g.nodes.map Prod.fst).Nodup) (seedAgrees : SeedAgrees g seed encode)
    (live : (n,tag) ∈ (erase h).nodes) (fan : Fan tag) :
    GroupedStackOrder.keyAt h n = (keys seed fs.reverse n).map encode :=
  SoleFanSuffix.key_of_trace (fs := []) (seed := keys seed fs.reverse) (.nil : Schedule.Trace Framed [] h h) rfl
    (ReachableNodeIds.graph_prefix (GroupedReferenceProjection.trace_physical
      (GroupedReferenceProjection.frames_raw run)).steps ids) (carry run off seedAgrees) live fan

theorem cursor_read [DecidableEq K] {seed : Nat → Option K} (run : Schedule.Trace Framed fs g h)
    (off : noComm fs.reverse = true) (ids : (g.nodes.map Prod.fst).Nodup)
    (seedAgrees : SeedAgrees g seed encode) (injective : Function.Injective encode)
    (fuel : Nat) (env : List Nat) (sink : Endpoint) :
    LineageRootObservation.read (erase h) (keys seed fs.reverse) fuel ⟨env,fun _ => [],sink⟩ =
      GroupedStackOrder.keyedRead h fuel env (fun _ => []) sink :=
  SoleFanSuffix.cursor_read (.nil : Schedule.Trace Framed [] h h) rfl
    (ReachableNodeIds.graph_prefix (GroupedReferenceProjection.trace_physical
      (GroupedReferenceProjection.frames_raw run)).steps ids) (carry run off seedAgrees) injective fuel env sink

end S8S10.PortOrigin.PostCommAnnihilation
