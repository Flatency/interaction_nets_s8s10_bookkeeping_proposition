import S8S10.InterleavedErasureCollision

namespace S8S10.PortOrigin.InterleavedEtaReadback

open GroupedStackOrder (Key)
open InterleavedErasureCollision (rowsColored columnsColored rowsNF columnsNF)

abbrev Label := Tag × Option Key

def project (g : Net GroupedRequestMachine.Node) : Net Label :=
  ⟨g.nodes.map (fun (i,n) => match n with
    | .core t record => (i,t,do
        let data ← record
        let request ← data.request
        return (request.owner,request.cut))
    | .manager _ impossible => nomatch impossible),g.wires⟩

def erase (g : Net Label) : Net Tag := g.mapLabels Prod.fst

private def sig : Signature Label := ⟨(·.1.principal),(·.1.aux)⟩

private def swapSlot : Nat → Nat | 0 => 2 | 2 => 0 | s => s

/-- APP and LAPP have the same three polarized ports when the function and
    result slots are exchanged. Only the selected cells change presentation. -/
private def reorient (g : Net Label) (selected : Nat → Bool) (tag : Tag) : Net Label :=
  let turn : Endpoint → Endpoint
    | .port i s => .port i (if selected i then swapSlot s else s)
    | .pin k => .pin k
  ⟨g.nodes.map (fun (i,t,k) => (i,if selected i then tag else t,k)),g.wires.map (fun (u,v) => (turn u,turn v))⟩

private def labelPatch (rhs : Net Tag) (pos neg : Option Key) : Net Label :=
  rhs.mapLabels fun t => (t,if t = .dupPos then pos else if t = .dupNeg then neg else none)

inductive Kind | spreadApp | annihilate | commute
  deriving Repr, DecidableEq

/-- The wire is supplied in the order object/fan. Slot 2 of APP is its
    result. Copy it, keeping function slot 0 and argument slot 1 distinct.
    When fan principals meet, compare keys read from these very two cells. -/
private def atWire (g : Net Label) : Endpoint → Endpoint → Option (Kind × Net Label)
  | .port i s, .port j 0 => do
    guard (i != j)
    let (object,pk) ← g.nodes.lookup i
    let (.dupNeg,some nk) ← g.nodes.lookup j | none
    match object,s with
    | .app,2 =>
      let turned := reorient g (· == i) .lapp
      let patch ← nativeRhs false .lapp .dupNeg
      let out := contract sig turned i j (.lapp,pk) (.dupNeg,some nk) (labelPatch patch none (some nk))
      return (.spreadApp,reorient out (fun n => n == g.nextId || n == g.nextId+1) .app)
    | .dupPos,0 =>
      let some key := pk | none
      let same := key == nk
      let patch ← nativeRhs same .dupPos .dupNeg
      return (if same then .annihilate else .commute,
        contract sig g i j (.dupPos,pk) (.dupNeg,some nk) (labelPatch patch pk (some nk)))
    | _,_ => none
  | _,_ => none

def step (g : Net Label) : Option (Kind × Net Label) :=
  g.wires.findSome? fun (u,v) => atWire g u v <|> atWire g v u

def clear (g : Net Label) : Bool := !g.nodes.any (fun n => n.2.1 == .dupPos)

/-- Stop when no positive fan remains. The ordinary root read is checked
    separately. Fuel bounds this optional pass on inputs outside the examples. -/
def unfoldGraph : Nat → Net Label → Option (List (Kind × Net Label))
  | 0,g => if clear g then some [] else none
  | k+1,g => if clear g then some [] else do
    let (event,next) ← step g
    return (event,next) :: (← unfoldGraph k next)

def output (start : Net Label) (steps : List (Kind × Net Label)) := steps.foldl (fun _ entry => entry.2) start

def Fires (g : Net Label) (event : Kind) (h : Net Label) := step g = some (event,h)

/-- Unfolds are actual, individually witnessed graph rewrites. -/
theorem trace (run : unfoldGraph fuel g = some steps) :
    Schedule.Trace Fires (steps.map Prod.fst) g (output g steps) ∧ clear (output g steps) = true := by
  induction fuel generalizing g steps with
  | zero =>
    by_cases empty : clear g = true
    · simp [unfoldGraph,empty] at run
      subst steps
      exact ⟨.nil,empty⟩
    · simp [unfoldGraph,empty] at run
  | succ k ih =>
    by_cases empty : clear g = true
    · simp [unfoldGraph,empty] at run
      subst steps
      exact ⟨.nil,empty⟩
    · cases pick : step g with
      | none => simp [unfoldGraph,empty,pick] at run
      | some pair =>
        obtain ⟨event,next⟩ := pair
        cases tail : unfoldGraph k next with
        | none => simp [unfoldGraph,empty,pick,tail] at run
        | some rest =>
          simp [unfoldGraph,empty,pick,tail] at run
          subst steps
          obtain ⟨t,cleared⟩ := ih tail
          exact ⟨.cons pick t,cleared⟩

structure Unfolding (g : Net Label) (events : List Kind) (value : Term) : Prop where
  checked : ∃ states, unfoldGraph events.length g = some states ∧ states.map Prod.fst = events ∧
    Schedule.Trace Fires events g (output g states) ∧
    (∀ event ∈ states, (erase event.2).WellFormed nativeSignature [.neg]) ∧
    clear (output g states) = true ∧ ReferenceCertificate.stopped (erase (output g states)) = true ∧
    ReadsRoot (erase (output g states)) value

/-- Extra fuel leaves the actual table of intermediate graphs unchanged. -/
theorem fuel_mono (run : unfoldGraph fuel g = some states) (enough : fuel ≤ larger) :
    unfoldGraph larger g = some states ∧ states.length ≤ fuel := by
  induction fuel generalizing g states larger with
  | zero =>
    by_cases stop : clear g = true
    · simp [unfoldGraph,stop] at run
      subst states
      cases larger <;> simp [unfoldGraph,stop]
    · simp [unfoldGraph,stop] at run
  | succ k ih =>
    cases larger with
    | zero => contradiction
    | succ n =>
      by_cases stop : clear g = true
      · simp [unfoldGraph,stop] at run
        subst states
        simp [unfoldGraph,stop]
      · cases how : step g with
        | none => simp [unfoldGraph,stop,how] at run
        | some pair =>
          obtain ⟨event,next⟩ := pair
          cases rest : unfoldGraph k next with
          | none => simp [unfoldGraph,stop,how,rest] at run
          | some xs =>
            obtain ⟨same,len⟩ := ih rest (Nat.le_of_succ_le_succ enough)
            simp [unfoldGraph,stop,how,rest] at run
            subst states
            simp [unfoldGraph,stop,how,same,len]

theorem same_states (left : unfoldGraph k g = some xs) (right : unfoldGraph n g = some ys) : xs = ys := by
  rcases Nat.le_total k n with h | h
  · exact Option.some.inj ((fuel_mono left h).1.symm.trans right)
  · exact Option.some.inj (left.symm.trans (fuel_mono right h).1)

/-- For the fixed wire selector every success has exactly this graph list,
    with the indicated fuel threshold and unique ordinary root readback. -/
theorem Unfolding.all_fuels (h : Unfolding g events value) :
    ∃ states, states.map Prod.fst = events ∧
      (∀ fuel, unfoldGraph fuel g = if events.length ≤ fuel then some states else none) ∧
      ∀ v, ReadsRoot (erase (output g states)) v ↔ v = value := by
  obtain ⟨states,run,actions,_,_,_,_,read⟩ := h.checked
  refine ⟨states,actions,?_,fun v => ⟨fun other => other.unique read,fun eq => eq ▸ read⟩⟩
  intro fuel
  by_cases enough : events.length ≤ fuel
  · simpa [enough] using (fuel_mono run enough).1
  · simp only [enough,if_false]
    cases actual : unfoldGraph fuel g with
    | none => rfl
    | some xs =>
      obtain rfl := same_states run actual
      have len : states.length ≤ fuel := (fuel_mono actual (Nat.le_refl _)).2
      rw [← actions,List.length_map] at enough
      exact False.elim (enough len)

private def audit (g : Net Label) (events : List Kind) (value : Term) : Bool :=
  (unfoldGraph events.length g).any fun states =>
    (states.map Prod.fst == events) && states.all (fun e => (erase e.2).wellFormedB nativeSignature [.neg]) &&
    ReferenceCertificate.stopped (erase (output g states)) &&
    (Readback.readAt (erase (output g states)) 20 [] (.pin 0) == some value)

private theorem audit_sound (ok : audit g events value = true) : Unfolding g events value := by
  unfold audit at ok
  cases run : unfoldGraph events.length g with
  | none => simp [run] at ok
  | some states =>
    simp only [run,Option.any_some,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
    obtain ⟨⟨⟨ks,well⟩,stopped⟩,read⟩ := ok
    obtain ⟨path,done⟩ := trace run
    exact ⟨states,run,ks,ks ▸ path,well,done,stopped,20,read⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The rows pass takes a COMM followed by two ANN steps, after
    propagating the two copies through four shared APP results. -/
theorem rows_read : Unfolding (project rowsColored)
    [.spreadApp,.spreadApp,.spreadApp,.spreadApp,.commute,.annihilate,.annihilate] rowsNF :=
  audit_sound (by decide +kernel)

/-- The same four APP expansions in the columns terminal expose a matching
    fan immediately. The ordinary, key-free syntax reader now suffices. -/
theorem columns_read : Unfolding (project columnsColored)
    [.spreadApp,.spreadApp,.spreadApp,.spreadApp,.annihilate] columnsNF :=
  audit_sound (by decide +kernel)

theorem inputs :
    erase (project rowsColored) = InterleavedErasureCollision.rowsEnd.net ∧
    erase (project columnsColored) = InterleavedErasureCollision.columnsEnd.net := by
  decide +kernel

end S8S10.PortOrigin.InterleavedEtaReadback
