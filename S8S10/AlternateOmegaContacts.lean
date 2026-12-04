import S8S10.ErasedOmegaTraceRead
import S8S10.ProducerBindingTransport
import S8S10.TraceContactCommit

namespace S8S10.PortOrigin.AlternateOmegaContacts

open ErasedOmegaWindows (placement)
open ErasedOmegaCertificate (source closed)
open FrontCopyFanHistory (compareRequests)
open SourceHistoryJoin (Contact)
open ProducerBindingTransport (Key Same)
open Schedule (Trace Steps Terminal)

abbrev seed := refInit placement source

/-- Fire the first enabled fan contact if present. Otherwise take the last
    enabled interaction in the native wire enumeration. -/
private def pick (ms : List PortOrigin.Trace.Move) :=
  ms.find? (fun m => m.a == .dupPos && m.b == .dupNeg) <|> ms.getLast?

private theorem pick_mem {ms : List PortOrigin.Trace.Move} (hit : pick ms = some m) : m ∈ ms := by
  unfold pick at hit
  cases fan : ms.find? (fun m => m.a == .dupPos && m.b == .dupNeg) with
  | none =>
    exact List.mem_of_mem_getLast? (by simpa [fan] using hit)
  | some x =>
    obtain rfl : x = m := by simpa [fan] using hit
    exact List.mem_of_find?_eq_some fan

private def tick (r : RefState) : RefState :=
  ((pick (First.moves r.net)).map (NativeCoverageTree.next compareRequests r)).getD r

def endpoint := Nat.repeat tick 27 seed
def frames := endpoint.past.reverse
def pairs := TraceSourceJoin.contacts [] frames

private theorem reachable (k : Nat) : ∃ n, Steps (RefStep compareRequests) n seed (Nat.repeat tick k seed) := by
  induction k with
  | zero => exact ⟨_,.nil⟩
  | succ k ih =>
    obtain ⟨n,path⟩ := ih
    cases h : pick (First.moves (Nat.repeat tick k seed).net) with
    | none => exact ⟨n,by simpa [Nat.repeat,tick,h] using path⟩
    | some m =>
      have last := NativeCoverageTree.next_fire (o := compareRequests) (pick_mem h)
      exact ⟨_,by simpa only [Nat.repeat,tick,h,Option.map_some,Option.getD_some] using
        (path.snoc ⟨_,last⟩)⟩

theorem path : Trace (RefFire compareRequests) frames seed endpoint := by
  obtain ⟨_,pre⟩ := reachable 27
  obtain ⟨fs,tr,_⟩ := pre.labels
  have eq : frames = fs := by
    simpa only [seed,refInit,List.append_nil,List.reverse_reverse] using
      congrArg List.reverse (FixedReference.past_of_trace tr)
  exact eq ▸ tr

theorem completed : frames.length = 27 ∧ Terminal (RefStep compareRequests) endpoint ∧
    ReadsRoot endpoint.net ReferenceExamples.idTerm := by
  exact ⟨by decide +kernel,(ReferenceCertificate.stopped_iff ..).mp (by decide +kernel),
    (Readback.graphRoot_spec (graphOf endpoint.net) ReferenceExamples.idTerm).mpr (by decide +kernel)⟩

def name (c : Contact) := ProducerBindingTransport.key c.state c.positive c.negative

/-- Exchange the two sibling contacts in each generation. -/
def reorder : List α → List α
  | [a,b,c,d,e,f] => [a,c,b,d,f,e]
  | xs => xs

theorem reorder_perm (xs : List α) : (reorder xs).Perm xs := by
  unfold reorder
  split
  · next a b c d e f =>
      exact ((List.Perm.swap b c [d,f,e]).cons a).trans
        (((((List.Perm.swap e f []).cons d).cons c).cons b).cons a)
  · exact List.Perm.refl _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Compare the two independently reconstructed producer trees on each side.
    Neither the chosen pairing nor the allocated handles enter these keys. -/
theorem names :
    let old := ErasedOmegaTraceRead.pairs.map name
    old.length = 6 ∧ old.Nodup ∧ old.all Option.isSome = true ∧ pairs.map name = reorder old := by
  decide +kernel

theorem producer_permutation : (pairs.map name).Perm (ErasedOmegaTraceRead.pairs.map name) := by
  rw [names.2.2.2]
  exact reorder_perm _

/-- Every alternate pair matches actual positive and negative trees on the
    original trace. Conversely every original pair occurs on the alternate. -/
theorem matched :
    (∀ c ∈ pairs, ∃ d ∈ ErasedOmegaTraceRead.pairs, Same c.state c.positive c.negative d.state d.positive d.negative) ∧
    ∀ d ∈ ErasedOmegaTraceRead.pairs, ∃ c ∈ pairs, Same c.state c.positive c.negative d.state d.positive d.negative := by
  have all := List.all_eq_true.mp names.2.2.1
  constructor
  · intro c mem
    have old := producer_permutation.mem_iff.mp (List.mem_map_of_mem (f := name) mem)
    obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp (all _ old)
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp old
    exact ⟨d,hd,k,found,eq.trans found⟩
  · intro d mem
    have old := List.mem_map_of_mem (f := name) mem
    obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp (all _ old)
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp (producer_permutation.mem_iff.mpr old)
    exact ⟨c,hc,k,eq.trans found,found⟩

private theorem inj_on_list {xs : List α} {f : α → β} (unique : (xs.map f).Nodup)
    (ha : a ∈ xs) (hb : b ∈ xs) (eq : f a = f b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons h xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp ha with rfl | atA <;> rcases List.mem_cons.mp hb with rfl | atB
    · rfl
    · exact (absent (by rw [eq]; exact List.mem_map_of_mem (f := f) atB)).elim
    · exact (absent (by rw [← eq]; exact List.mem_map_of_mem (f := f) atA)).elim
    · exact ih tail atA atB

private theorem key_eq {a b : Contact} (same : Same a.state a.positive a.negative b.state b.positive b.negative) :
    name a = name b := by
  obtain ⟨_,x,y⟩ := same
  exact x.trans y.symm

theorem unique_original (c : Contact) (mem : c ∈ pairs) :
    ∃ d ∈ ErasedOmegaTraceRead.pairs,
      Same c.state c.positive c.negative d.state d.positive d.negative ∧
      ∀ e ∈ ErasedOmegaTraceRead.pairs,
        Same c.state c.positive c.negative e.state e.positive e.negative → e = d := by
  obtain ⟨d,hd,matched'⟩ := matched.1 c mem
  exact ⟨d,hd,matched',fun e he other => inj_on_list names.2.1 he hd
    ((key_eq other).symm.trans (key_eq matched'))⟩

private theorem first_path :
    Trace (RefFire compareRequests) ErasedOmegaTraceRead.frames seed ErasedOmegaTraceRead.terminalState := by
  obtain ⟨_,pre⟩ := ReferenceDriver.repeat_prefix compareRequests 27 seed
  obtain ⟨fs,tr,_⟩ := pre.labels
  have eq : ErasedOmegaTraceRead.frames = fs := by
    simpa only [seed,refInit,List.append_nil,List.reverse_reverse] using
      congrArg List.reverse (FixedReference.past_of_trace tr)
  exact eq ▸ tr

/-- Identifying a pair by its actual producers transports its full table.
    Equality with the other trace's recorded decision follows from the
    source witness and each trace's independently justified commitment. -/
theorem transport_table {c d : Contact} (hc : c ∈ pairs) (hd : d ∈ ErasedOmegaTraceRead.pairs)
    (same : Same c.state c.positive c.negative d.state d.positive d.negative)
    (seen : TraceBindingTables.Identifies d source xs table) :
    c.answer = d.answer ∧ TraceBindingTables.Identifies c source xs table := by
  obtain ⟨_,newPath⟩ := TraceSourceJoin.reached (.nil (s := seed)) path c hc
  obtain ⟨_,oldPath⟩ := TraceSourceJoin.reached (.nil (s := seed)) first_path d hd
  obtain ⟨here,bit⟩ := TraceContactCommit.realized path c hc
  have there := (TraceContactCommit.realized first_path d hd).1
  have base := (RefState.initialNet_steps oldPath).trans (RefState.initialNet_steps newPath).symm
  obtain ⟨k,one,two⟩ := same
  obtain ⟨actual,moved⟩ := ProducerBindingTransport.transport closed newPath base there here ⟨k,two,one⟩ seen
  have eq := bit.symm.trans actual
  exact ⟨eq,by simpa only [← eq] using moved⟩

/-- The unique match and a single ordered four-cell table work for every
    legal source history beginning with a contraction inside the argument. -/
theorem binding_tables (c : Contact) (mem : c ∈ pairs) :
    ∃ d ∈ ErasedOmegaTraceRead.pairs,
      Same c.state c.positive c.negative d.state d.positive d.negative ∧
      ∃ table, ∀ xs u, FiniteSourceHistory.run (FiniteSourceHistory.initial source) ([.arg] :: xs) = some u →
        c.answer = d.answer ∧ TraceBindingTables.Identifies d source ([.arg] :: xs) table ∧
          TraceBindingTables.Identifies c source ([.arg] :: xs) table := by
  obtain ⟨d,hd,same,_⟩ := unique_original c mem
  obtain ⟨table,all,_⟩ := ErasedOmegaTraceRead.binding_tables d hd
  refine ⟨d,hd,same,table,fun xs u legal => ?_⟩
  have old := all xs u legal
  obtain ⟨bit,fresh⟩ := transport_table mem hd same old
  exact ⟨bit,old,fresh⟩

private def positions (cs : List Contact) := cs.map (fun c => (c.state.past.length,c.positive,c.negative))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allocation_and_order :
    positions pairs = [(3,16,11),(6,20,25),(7,21,24),(11,29,19),(15,33,40),(16,34,39)] ∧
    positions ErasedOmegaTraceRead.pairs =
      [(9,17,11),(10,28,21),(11,27,22),(18,29,26),(19,46,37),(20,45,38)] := by
  decide +kernel

end S8S10.PortOrigin.AlternateOmegaContacts
