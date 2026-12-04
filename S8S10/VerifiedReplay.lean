import S8S10.HistoryOracleFirst

namespace S8S10.PortOrigin.HistoryOracle.VerifiedReplay

abbrev Address := Nat × Nat

inductive Failure where
  | inactive (address : Address)
  | unresolvedFan (address : Address)
  | missingRule (address : Address)
  deriving Repr, DecidableEq

/-- Records the exact address chosen by the scheduler as well as the checked frame. -/
def AtAddress (r : RefState) (address : Address) (u : RefState) : Prop :=
  ∃ f, VerifiedFire r f u ∧ (f.positiveId, f.negativeId) = address

private instance (g : Net Tag) (p n : Nat) (a b : Tag) :
    Decidable (ActiveAt nativeSignature g p n a b) := by
  unfold ActiveAt Net.HasWire
  infer_instance

private def patch (r : RefState) (p n : Nat) (a b : Tag)
    (live : ActiveAt nativeSignature r.net p n a b) (choice : Bool)
    (supported : a = .dupPos → b = .dupNeg → query r p n = some choice) :
    Except Failure {u // AtAddress r (p,n) u} :=
  match h : nativeRhs choice a b with
  | none => .error (.missingRule (p,n))
  | some _ =>
    let o : Oracle := fun _ _ _ => choice
    let verified : VerifiedFire _ _ _ := And.intro ⟨o, RefFire.fire live h⟩ (by
      intro c bit
      change (actionOf a b choice).pairing = some c at bit
      by_cases fan : a = .dupPos ∧ b = .dupNeg
      · obtain ⟨rfl,rfl⟩ := fan
        exact (supported rfl rfl).trans bit
      · simp [actionOf,fan] at bit)
    .ok ⟨_, _, verified, rfl⟩

/-- A fan/fan contraction cannot take place until the source query has
    produced its bit. Ordinary interactions have no pairing field. -/
def step (r : RefState) (address : Address) : Except Failure {u // AtAddress r address u} := do
  let (p,n) := address
  let some a := r.net.nodes.lookup p | .error (.inactive address)
  let some b := r.net.nodes.lookup n | .error (.inactive address)
  if live : ActiveAt nativeSignature r.net p n a b then
    if fan : a = .dupPos ∧ b = .dupNeg then
      match answer : query r p n with
      | none => .error (.unresolvedFan address)
      | some c => patch r p n a b live c (fun _ _ => answer)
    else patch r p n a b live false (fun hp hn => False.elim (fan ⟨hp,hn⟩))
  else .error (.inactive address)

theorem unresolved (hp : r.net.nodes.lookup p = some .dupPos)
    (hn : r.net.nodes.lookup n = some .dupNeg) (active : LiveFan r p n)
    (miss : query r p n = none) : step r (p,n) = .error (.unresolvedFan (p,n)) := by
  simp only [step, hp, hn, active, ↓reduceDIte, and_self]
  split
  · rfl
  · rename_i hit
    simp [miss] at hit

def walk : (r : RefState) → (script : List Address) →
    Except Failure {u // Schedule.Trace AtAddress script r u}
  | r, [] => .ok ⟨r,.nil⟩
  | r, address :: rest => do
    let ⟨u, h⟩ ← step r address
    let ⟨v, hs⟩ ← walk u rest
    return ⟨v,.cons h hs⟩

def run (r : RefState) (script : List Address) : Except Failure RefState :=
  (walk r script).map Subtype.val

theorem exact_trace (h : run r script = .ok u) : Schedule.Trace AtAddress script r u := by
  unfold run at h
  cases h' : walk r script with
  | error e => simp [h', Except.map] at h
  | ok x =>
    change (walk r script).map Subtype.val = _ at h
    rw [h'] at h
    cases h
    exact x.property

theorem trace_steps (path : Schedule.Trace AtAddress script r u) :
    Schedule.Steps VerifiedStep script.length r u := by
  induction path with
  | nil => exact .nil
  | cons h _ ih =>
    obtain ⟨f, verified, _⟩ := h
    exact .cons ⟨f, verified⟩ ih

theorem sound (h : run r script = .ok u) : Schedule.Steps VerifiedStep script.length r u :=
  trace_steps (exact_trace h)

end S8S10.PortOrigin.HistoryOracle.VerifiedReplay
