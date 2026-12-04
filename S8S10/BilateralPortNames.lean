import S8S10.BilateralPortExample

namespace S8S10.PortOrigin.BilateralPortNames

open BilateralPortAncestry (Origin origin grid)
open SocketCausality (Tree extract)
open SourceForkRequests (Request lookup)
open ProducerBindingTransport (Same key key_iff)

/-- Recover both ancestries from the named producer alone. Only the leaves
    consult the compiled seed. No node number from the current net is used. -/
def read (seed : Net Tag) (base : Nat → Option Request) : Tree → Option Origin
  | .input name => (SocketCausality.resolve seed name).bind fun n => (base n.1).map Origin.fork
  | .output a slot pos neg =>
    match a.pairing with
    | some true => none
    | some false => do grid (← read seed base pos) (← read seed base neg) slot
    | none =>
      if a.positive = .dupPos then (read seed base pos).map (.spread a slot)
      else if a.negative = .dupNeg then (read seed base neg).map (.spread a slot)
      else none

theorem from_tree {id : Nat} (base : Nat → Option Request) (tree : extract g fs id tag = some name) :
    origin base fs id = read g base name := by
  induction fs generalizing id tag name with
  | nil =>
    obtain ⟨obj,rfl,_,resolved⟩ := SocketCausality.base_input tree
    simp [origin,read,resolved]
  | cons f fs ih =>
    by_cases older : id < f.before.nextId
    · obtain ⟨apart,h⟩ := SocketCausality.old_input older tree
      simpa only [origin,if_pos older,if_neg (not_or_intro apart.1 apart.2)] using ih h
    · obtain ⟨_,p,n,_,_,lp,ln,rfl⟩ := SocketCausality.born older tree
      cases choice : f.action.pairing with
      | none => simp only [origin,if_neg older,read,choice,ih lp,ih ln]
      | some b => cases b <;> simp only [origin,if_neg older,read,choice,ih lp,ih ln]

/-- On any two native prefixes from the same input, a named meeting fixes
    the full row/column ancestries of both principals. The previous oracle
    choices are arbitrary except for those included in the producer name. -/
theorem same {id n a b : Nat} (first : Schedule.Steps (RefStep o) k (refInit A t) r)
    (second : Schedule.Steps (RefStep other) l (refInit A t) u)
    (named : Same r id n u a b) :
    origin (lookup A t) r.past id = origin (lookup A t) u.past a ∧
    origin (lookup A t) r.past n = origin (lookup A t) u.past b := by
  obtain ⟨key,one,two⟩ := named
  obtain ⟨rp,rn⟩ := key_iff.mp one
  obtain ⟨up,un⟩ := key_iff.mp two
  have eq : r.initialNet = u.initialNet := (RefState.initialNet_of_steps first).trans (RefState.initialNet_of_steps second).symm
  exact ⟨(from_tree _ rp).trans (eq ▸ (from_tree _ up).symm),(from_tree _ rn).trans (eq ▸ (from_tree _ un).symm)⟩

/-- The agreements above are positive ancestry witnesses at a live meeting.
    Each leaf is an actual partition of uses of its particular source binder. -/
theorem meet {id n a b : Nat} (ct : t.Closed) (first : Schedule.Steps (RefStep o) k (refInit A t) r)
    (second : Schedule.Steps (RefStep other) l (refInit A t) u)
    (live : HistoryOracle.LiveFan r id n) (named : Same r id n u a b) :
    ∃ p m, origin (lookup A t) r.past id = some p ∧ origin (lookup A t) u.past a = some p ∧
      origin (lookup A t) r.past n = some m ∧ origin (lookup A t) u.past b = some m ∧
      ∀ q ∈ p.leaves ++ m.leaves, SourceForkRequests.Truth t q := by
  obtain ⟨rp,rn⟩ := same first second named
  obtain ⟨p,hp,_,vp⟩ := BilateralPortAncestry.live ct first live.2.1 (.inl rfl)
  obtain ⟨m,hm,_,vm⟩ := BilateralPortAncestry.live ct first live.2.2.1 (.inr rfl)
  exact ⟨p,m,hp,rp ▸ hp,hm,rn ▸ hm,fun q mem => (List.mem_append.mp mem).elim (fun h => (vp q h).2) (fun h => (vm q h).2)⟩

/-- Reidentify the two sibling rows of Ω by their producers on any
    exposing finite prefix. Length, previous schedule and node ids can all
    change. The bit follows separately from the ordinary lexical witness. -/
theorem omega {rp rn : Nat}
    (pre : Schedule.Steps (RefStep o) k (refInit allLAPP ReferenceExamples.omega) r)
    (named : Same BilateralPortExample.stop 26 23 r rp rn) :
    (∃ p n,
      origin (lookup allLAPP ReferenceExamples.omega) r.past rp =
        some (.spread (actionOf .lam .dupNeg false) 2 (.grid true false p n)) ∧
      origin (lookup allLAPP ReferenceExamples.omega) r.past rn = some (.grid true true p n)) ∧
    ∀ d, SourceTableSemantics.Justifies (SourceReportSchedules.reader GeneralPortReference.meaning)
      ReferenceExamples.omega r rp rn d ↔ d = false := by
  have prev := (OmegaPrefixReplay.conservative_trace 11).steps
  have ancestry := same prev pre named
  obtain ⟨p,n,pos,neg⟩ := BilateralPortExample.origins
  refine ⟨⟨p,n,ancestry.1 ▸ pos,ancestry.2 ▸ neg⟩,?_⟩
  obtain ⟨key,one,two⟩ := named
  have eq := Option.some.inj (one.symm.trans BilateralPortExample.named)
  cases eq
  intro d
  have picked := BilateralPortExample.decision.2 d
  rw [SharedInputGraphSpec.named _ BilateralPortExample.named,RefState.initialNet_of_steps prev] at picked
  simpa only [SharedInputGraphSpec.named _ two,RefState.initialNet_of_steps pre] using picked

end S8S10.PortOrigin.BilateralPortNames
