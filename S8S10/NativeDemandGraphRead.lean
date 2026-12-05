import S8S10.NativeOrdinaryView

/-! Presentation invariance for the existing demand-transparent root reader. -/
namespace S8S10.DemandTransparentRead

private theorem transport_view {g h : Net Tag} {f : Nat → Nat}
    (wire : ∀ e, Readback.mate h (renameEndpoint f e) = (Readback.mate g e).map (renameEndpoint f))
    (tag : ∀ i, Readback.label h (f i) = Readback.label g i) (e : Endpoint) :
    view h (renameEndpoint f e) = (view g e).rename f := by
  rw [PortOrigin.NativeOrdinaryComponentRead.native_view, wire,
    PortOrigin.NativeOrdinaryComponentRead.native_view]
  cases Readback.mate g e with
  | none => rfl
  | some p =>
    cases p with
    | pin => rfl
    | port n s =>
      simp only [Option.map_some,renameEndpoint,tag]
      cases Readback.label g n <;> rcases s with _|_|_|s
      all_goals first | rfl | (rename_i t; cases t <;> rfl)

private theorem transport {g h : Net Tag} {f : Nat → Nat}
    (inj : ∀ {x y}, f x = f y → x = y)
    (wire : ∀ e, Readback.mate h (renameEndpoint f e) = (Readback.mate g e).map (renameEndpoint f))
    (tag : ∀ i, Readback.label h (f i) = Readback.label g i) (k : Nat) (env : List Nat) (e : Endpoint) :
    readAt h k (env.map f) (renameEndpoint f e) = readAt g k env e := by
  induction k generalizing env e with
  | zero => rfl
  | succ k ih =>
    simp only [readAt,transport_view wire tag]
    cases view g e with
    | stuck => rfl
    | binder n =>
      have eq := congrArg (Option.map Term.var) (Readback.idx_rename inj env n)
      simpa only [List.idxOf?_eq_map_finIdxOf?_val,Option.map_map,Function.comp_def] using eq
    | abstraction n => exact congrArg (Option.map Term.lam) (ih (n :: env) (.port n 2))
    | application a b => simp only [Readback.View.rename,ih]
    | follow a => exact ih env a

private theorem identity_transport {g h : Net Tag}
    (wire : ∀ e, Readback.mate h e = Readback.mate g e)
    (tag : ∀ i, Readback.label h i = Readback.label g i) (k : Nat) :
    readAt h k [] (.pin 0) = readAt g k [] (.pin 0) := by
  have identity : renameEndpoint id = id := by funext e; cases e <;> rfl
  apply transport (f := id) (fun h => h) (tag := tag) (env := []) (e := .pin 0)
  simpa only [identity,Option.map_id] using wire

theorem root_presentation {g h : Net Tag} (p : Presentation g h) (k : Nat) :
    readAt g k [] (.pin 0) = readAt h k [] (.pin 0) := by
  symm
  cases p with
  | rename f inv l _ =>
    have inj {x y} (e : f x = f y) : x = y := by simpa [l] using congrArg inv e
    exact transport inj (Readback.mate_rename g inj) (Readback.label_rename g inj) k [] (.pin 0)
  | order nodes wires =>
    exact identity_transport (fun _ => Readback.unique_perm (wires.symm.filterMap _))
      (fun _ => Readback.unique_perm (nodes.symm.filterMap _)) k
  | flip x y rest eq =>
    apply identity_transport (g := g) (h := ⟨g.nodes,(y,x)::rest⟩) _ (fun _ => rfl) k
    intro e
    by_cases hx : x = e <;> by_cases hy : y = e <;> simp_all [Readback.mate]

def graphAt (g : Graph Tag) (k : Nat) : Option Term :=
  Quot.lift (fun net => readAt net k [] (.pin 0)) (fun _ _ p => root_presentation p k) g

theorem root_graph (same : graphOf g = graphOf h) (k : Nat) :
    readAt g k [] (.pin 0) = readAt h k [] (.pin 0) :=
  congrArg (fun graph => graphAt graph k) same

end S8S10.DemandTransparentRead
