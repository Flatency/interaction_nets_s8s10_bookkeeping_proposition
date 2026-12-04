import S8S10.ThreeCallSourceHistories

namespace S8S10.PortOrigin.CopyScopeReplay

open Source (Addr)
open SourcePrefixReplay (Lookup)
open FiniteSourceHistory (initial)
open SourceTableSemantics (Reader Justifies Fires)
open Schedule (Trace)
open CopyScopeHistory (inspect pins reader)

/-- An executable source witness for the unmodified cut. Other source
    histories are still accepted by the relational reader. -/
def answer (t : Term) : Lookup := fun r i j => do
  let k ← ProducerBindingTransport.key r i j
  let (_,w) ← RecursiveCopyScope.locate t r.initialNet k.1 k.2
  let check := inspect (pins w) (initial t) w.cut [] (fun m => m.origin.drop (w.cut.length+2))
    (fun x => x.origin.drop (w.object.length+1))
  guard check.isSome
  BindingChoice.select (pins w).cells

theorem justified (hit : answer t r p n = some d) : Justifies reader t r p n d := by
  obtain ⟨k,id_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨dep,w⟩,where_,hit⟩ := Option.bind_eq_some_iff.mp hit
  let check := inspect (pins w) (initial t) w.cut [] (fun m => m.origin.drop (w.cut.length+2))
    (fun x => x.origin.drop (w.object.length+1))
  change (guard check.isSome >>= fun _ => BindingChoice.select (pins w).cells) = some d at hit
  cases val : check with
  | none => rw [val] at hit; contradiction
  | some win =>
    exact ⟨_,_,⟨k,id_,dep,w,where_,CopyScopeHistory.of_window (pre := []) win rfl⟩,by simpa [val,guard] using hit⟩

/-- A finite witness search skips uncovered pairs. Stalling here means
    no witnessed move was found. It is never identified with native NF. -/
def proposal (q : Lookup) (r : RefState) (m : PortOrigin.Trace.Move) : Option (Frame × RefState) :=
  (if m.a = .dupPos ∧ m.b = .dupNeg then q r m.i m.j else some false).map fun bit =>
    let o : Oracle := fun _ _ _ => bit
    (frameOf o r m.i m.j m.a m.b,NativeCoverageTree.next o r m)

def run (q : Lookup) : Nat → RefState → List Frame × RefState
  | 0,r => ([],r)
  | n+1,r => match (First.moves r.net).findSome? (proposal q r) with
    | none => ([],r)
    | some (f,s) => let tail := run q n s; (f :: tail.1,tail.2)

theorem trace {R : Reader} (cert : ∀ {r i j d}, q r i j = some d → Justifies R t r i j d)
    (fuel : Nat) (r : RefState) : Trace (Fires R t) (run q fuel r).1 r (run q fuel r).2 := by
  induction fuel generalizing r with
  | zero => exact .nil
  | succ n ih =>
    rw [run]
    split
    · exact .nil
    next h =>
      obtain ⟨m,enabled,chosen⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨d,pick,eq⟩ := Option.map_eq_some_iff.mp chosen
      cases eq
      refine .cons (SourceTableSemantics.of_justified (NativeCoverageTree.next_fire enabled) ?_) (ih _)
      intro b bit
      by_cases fan : m.a = .dupPos ∧ m.b = .dupNeg
      · simp only [if_pos fan] at pick
        obtain rfl : d = b := by simpa [frameOf,actionOf,fan] using bit
        exact cert pick
      · simp [frameOf,actionOf,fan] at bit

def frames (t : Term) (A : Placement) (n : Nat) := (run (answer t) n (refInit A t)).1
def endpoint (t : Term) (A : Placement) (n : Nat) := (run (answer t) n (refInit A t)).2

theorem native (t : Term) (A : Placement) (n : Nat) :
    Trace (Fires reader t) (frames t A n) (refInit A t) (endpoint t A n) :=
  trace (fun hit => justified hit) n _

def siteDepth (t : Term) (c : SourceHistoryJoin.Contact) := do
  let k ← ProducerBindingTransport.key c.state c.positive c.negative
  RecursiveCopyScope.locate t c.state.initialNet k.1 k.2

def sites (t : Term) (A : Placement) (fuel : Nat) := TraceSourceJoin.contacts [] (frames t A fuel)

end S8S10.PortOrigin.CopyScopeReplay
