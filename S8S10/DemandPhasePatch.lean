import S8S10.Native

namespace S8S10.DemandPhase

/-- An NF demand separates a cold principal from a hot auxiliary. Ordinary
    cells carry the same phase at all of their ports. -/
def portPhase (tag : Tag) (birthPhase : Bool) (slot : Nat) : Bool :=
  match tag with
  | .nfrcPos | .nfrcNeg => slot != 0
  | _ => birthPhase

def Allowed (tag : Tag) (phase : Bool) : Prop := tag = .lapp → phase = false

def pinPhase (a b : Tag) (ca cb : Bool) (k : Nat) : Bool :=
  if k < a.aux.length then portPhase a ca (k+1)
  else portPhase b cb (k-a.aux.length+1)

structure PatchColor (a b : Tag) (ca cb : Bool) (rhs : Net Tag) where
  birth : Nat → Bool
  color : Endpoint → Bool
  pin : ∀ k, color (.pin k) = pinPhase a b ca cb k
  port : ∀ {i t}, (i,t) ∈ rhs.nodes → ∀ slot, color (.port i slot) = portPhase t (birth i) slot
  allowed : ∀ {i t}, (i,t) ∈ rhs.nodes → Allowed t (birth i)
  wire : ∀ {u v}, (u,v) ∈ rhs.wires → color u = color v

private def trial (a b : Tag) (ca cb : Bool) (rhs : Net Tag) (mask : Nat) : Endpoint → Bool
  | .pin k => pinPhase a b ca cb k
  | .port i s => portPhase ((rhs.nodes.lookup i).getD .lam) (mask.testBit i) s

/-- The largest native replacement has four nodes. Check one bit per node,
    including the actual tag lookup used by the endpoint coloring. -/
def valid (a b : Tag) (ca cb : Bool) (rhs : Net Tag) (mask : Nat) : Bool :=
  rhs.nodes.all (fun (i,t) => rhs.nodes.lookup i == some t && (t != .lapp || !mask.testBit i)) &&
    rhs.wires.all (fun (u,v) => trial a b ca cb rhs mask u == trial a b ca cb rhs mask v)

def colorOfValid (ok : valid a b ca cb rhs mask = true) : PatchColor a b ca cb rhs := by
  refine ⟨mask.testBit, trial a b ca cb rhs mask, fun _ => rfl, ?_, ?_, ?_⟩
  all_goals simp only [valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  · intro i t mem slot
    have found : rhs.nodes.lookup i = some t := (ok.1 (i,t) mem).1
    simp [trial,found]
  · intro i t mem h
    subst t
    simpa using (ok.1 (i,.lapp) mem).2
  · intro u v mem
    exact ok.2 (u,v) mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem table_valid : ∀ (bit : Bool) (a b : Tag) (ca cb : Bool),
    ((a != .lapp || !ca) && (b != .lapp || !cb) && (portPhase a ca 0 == portPhase b cb 0)) →
    (nativeRhs bit a b).all (fun rhs => (List.range 16).any (valid a b ca cb rhs)) := by
  intro bit a b
  cases a <;> cases b <;> cases bit <;> decide +kernel

/-- Every native replacement extends the phases of the two old auxiliary
    lists, for both fan choices. This argument uses only the concrete rule,
    with no hypothesis about the term, schedule or subsequent demands. -/
theorem patchColor (pa : Allowed a ca) (pb : Allowed b cb)
    (same : portPhase a ca 0 = portPhase b cb 0) (rule : nativeRhs bit a b = some rhs) :
    Nonempty (PatchColor a b ca cb rhs) := by
  have ok {t c} (h : Allowed t c) : (t != .lapp || !c) = true := by
    by_cases e : t = .lapp
    · simp [e,h e]
    · simp [e]
  have hs := table_valid bit a b ca cb (by simp [ok pa,ok pb,same])
  rw [rule] at hs
  obtain ⟨_,_,yes⟩ := List.any_eq_true.mp hs
  exact ⟨colorOfValid yes⟩

end S8S10.DemandPhase
