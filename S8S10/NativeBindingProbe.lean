import S8S10.FrozenHeadSubstitution

namespace S8S10.PortOrigin.NativeBindingProbe

open Lamping
open Source (Addr binderAt subtermAt)
open LineageRootObservation (Cursor read)
open LampingProjection (encode direction)

/-- Lexical addresses of the enclosing lambdas, innermost first. The path
    alone supplies the stack; a variable observation supplies its index. -/
private def binderStack : (path here : Addr) → List Addr → List Addr
  | [], _, env => env
  | .body :: p, here, env => binderStack p (here ++ [.body]) (here :: env)
  | .fn :: p, here, env => binderStack p (here ++ [.fn]) env
  | .arg :: p, here, env => binderStack p (here ++ [.arg]) env

private theorem binderAt_lookup (t : Term) (p : Addr) : binderAt t p =
    (subtermAt t p).bind (fun | .var k => (binderStack p [] [])[k]? | _ => none) := by
  unfold binderAt
  generalize ([] : Addr) = here
  generalize ([] : List Addr) = env
  induction p generalizing t here env with
  | nil => cases t <;> rfl
  | cons d p ih => cases t <;> cases d <;> first | exact ih .. | rfl

/-- Read one path in the actual net. Only a variable observation can return
    a binder. The stack records lexical addresses, not physical lambda ids. -/
def owner [DecidableEq K] (g : Net Tag) (keys : Nat → Option K) (fuel : Nat) (c : Cursor K)
    (v : Addr) : Option Addr := do
  let .var index ← KeyedRootPaths.probe g keys fuel c (v.map direction) | none
  (binderStack v [] [])[index]?

theorem owner_mono [DecidableEq K] {keys : Nat → Option K} (found : owner g keys k c v = some b)
    (more : k ≤ j) : owner g keys j c v = some b := by
  cases hit : KeyedRootPaths.probe g keys k c (v.map direction) with
  | none => simp [owner,hit] at found
  | some s =>
    rw [owner,KeyedRootPaths.probe_mono hit more]
    simpa only [owner,hit] using found

/-- One correct syntax probe suffices at the queried address, even when
    another branch prevents a whole-root read. -/
theorem owner_of_shape [DecidableEq K] {keys : Nat → Option K}
    (atPath : KeyedRootPaths.probe g keys k c (v.map direction) =
      (Lambda.subtermAt (encode t) (v.map direction)).map AG.syntaxShape) :
    owner g keys k c v = binderAt t v := by
  rw [owner,atPath,LampingProjection.lookup,binderAt_lookup]
  cases subtermAt t v with
  | none => rfl
  | some s => cases s <;> rfl

theorem owner_of_read [DecidableEq K] {keys : Nat → Option K}
    (seen : read g keys k c = some t) (v : Addr) :
    owner g keys k c v = binderAt t v :=
  owner_of_shape (KeyedRootPaths.probe_of_read seen _)

/-- All variables and all failed addresses use one common amount of fuel. -/
theorem on_covered [DecidableEq K] [Graph.FiniteNames B] {target : AG.ActualNet B} {keys : Nat → Option K}
    (matching : AG.Matches target.net root (encode t)) (cover : LampingTerminalPaths.Covers g keys c target root) :
    ∃ fuel, ∀ v b, owner g keys fuel c v = some b ↔ ∃ es, LampingBindingCursor.LexicalLoop target.net root v b es := by
  obtain ⟨fuel,seen⟩ := (LampingTerminalPaths.covers_iff_read matching).mp cover
  exact ⟨fuel,fun v b => (owner_of_read seen v) ▸ LampingBindingCursor.binding_iff matching⟩

/-- The demand is located from the external pin. Neither the queried graph's
    allocation history nor the source redex is an input to this observer. -/
def demandedOwner (g : Net Tag) (v : Addr) : Option Addr := do
  let some (.port d 1) := Readback.mate g (.pin 0) | none
  guard (Readback.label g d == some .nfrcNeg)
  owner g (fun _ => some ()) (Readback.fuelBound g) ⟨[],fun _ => [],.port d 0⟩ v

open FrozenHeadBeta

theorem of_input (noPositive : ∀ i, (i,.dupPos) ∉ g.nodes)
    (seen : Readback.graphInput? (graphOf g) = some t) : demandedOwner g = binderAt t := by
  change Readback.readInput g (Readback.fuelBound g) = some t at seen
  unfold Readback.readInput at seen
  cases loc : Readback.mate g (.pin 0) with
  | none => simp [loc] at seen
  | some e =>
    cases e with
    | pin => simp [loc] at seen
    | port n s =>
      cases s with
      | zero => simp [loc] at seen
      | succ s =>
        cases s with
        | succ => simp [loc] at seen
        | zero =>
          by_cases tag : Readback.label g n = some .nfrcNeg
          · simp [loc,tag] at seen
            let c : Cursor Unit := ⟨[],fun _ => [],.port n 0⟩
            have whole : read g (fun _ => some ()) (Readback.fuelBound g) c = some t := by
              rw [FanFreeReadback.finite_read _ noPositive (by simp)]
              exact seen
            funext v
            simpa [demandedOwner,loc,tag,c] using owner_of_read whole v
          · simp [loc,tag,guard] at seen
            cases seen

theorem compiled (A : Placement) (ct : t.Closed) :
    demandedOwner (compileRoot A t) = binderAt t :=
  of_input (GroupedInitialFanDomain.compile_no_dupPos A t) (Readback.graphInput_compile A ct)

theorem after_beta (ct : (source b x).Closed) :
    demandedOwner (afterBeta b x).net = binderAt (b.instantiate x) :=
  of_input (FrozenHeadBindings.residual ct).2.2 (FrozenHeadSubstitution.graph_input ct)

theorem after_prefix (ct : (source b x).Closed)
    (run : Schedule.Steps (Schedule.Unlabelled (LampingReadingSpec.PermittedFire (source b x))) 2 (initial b x) r) :
    demandedOwner r.net = binderAt (b.instantiate x) := by
  obtain ⟨one,two⟩ := FrozenHeadSchedule.permitted ct
  obtain rfl := (one.two_steps_iff two).mp run
  exact after_beta ct

end S8S10.PortOrigin.NativeBindingProbe
