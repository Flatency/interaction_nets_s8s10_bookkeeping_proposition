import S8S10.NativeBalancedFanRead

namespace S8S10.PortOrigin.NativeBalancedFanRead

open RootComponentProjection
open NativeOrdinaryComponentRead (classify)

/-- Inspect the original wire and resident producer before assigning any
    root-component numbers. The keyed stack is independent of node names. -/
def rawMove [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (e : Endpoint) (st : FanContext.Context K) :=
  match Readback.mate g e with
  | some (.port n s) => action ((Readback.label g n).map fun t => (t,key n t)) n s st
  | _ => (.stuck,st)

abbrev rawRead [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) := decode (rawMove g key)

private def ChildVisible (g : Net Tag) : Readback.View → Prop
  | .abstraction n => Visible g (.port n 2)
  | .application f a => Visible g f ∧ Visible g a
  | .follow f => Visible g f
  | _ => True

private theorem action_rename [DecidableEq K] (entry : Option (Tag × K)) (seen : n ∈ names g)
    (small : s = 0 ∨ s = 1 ∨ s = 2) (st : FanContext.Context K) :
    action entry (index (names g) n) s st =
      ((action entry n s st).1.rename (index (names g)),(action entry n s st).2) ∧
    ChildVisible g (action entry n s st).1 := by
  cases entry with
  | none => rcases small with rfl | rfl | rfl <;> exact ⟨rfl,True.intro⟩
  | some entry =>
    obtain ⟨tag,key⟩ := entry
    cases tag <;> rcases small with rfl | rfl | rfl <;>
      first
      | exact ⟨rfl,by simp [action,classify,ChildVisible,Visible,seen]⟩
      | (cases stack : st key with
         | nil => simp [action,stack,Readback.View.rename,ChildVisible]
         | cons b tail => cases b <;> simp [action,stack,Readback.View.rename,renameEndpoint,ChildVisible,Visible,seen])

private theorem raw_layer [DecidableEq K] (wf : g.WellFormed nativeSignature [pol])
    (key : Nat → Tag → K) (vis : Visible g e) (st : FanContext.Context K) :
    move (part g key) (renameEndpoint (index (names g)) e) st =
      ((rawMove g key e st).1.rename (index (names g)),(rawMove g key e st).2) ∧
    ChildVisible g (rawMove g key e st).1 := by
  simp only [move,rawMove,neighbor wf key vis]
  cases mate : Readback.mate g e with
  | none => exact ⟨rfl,True.intro⟩
  | some other => cases other with
    | pin => exact ⟨rfl,True.intro⟩
    | port n s =>
      obtain ⟨seen,le⟩ := target_visible wf vis mate
      simp only [Option.map_some,renameEndpoint,row_at key seen,Option.bind_some,row,label_mark]
      exact action_rename _ seen (by omega) st

private theorem positions_rename {name : Nat → Nat} (inj : Function.Injective name) (env : List Nat) (n : Nat) :
    positions (env.map name) (name n) = positions env n := by
  simp only [positions,List.zipIdx_map,List.filterMap_map]
  apply congrArg (fun f => env.zipIdx.filterMap f)
  funext ⟨x,i⟩
  change (if name x = name n then some i else none) = (if x = n then some i else none)
  simp only [inj.eq_iff]

/-- Transport every finite raw computation, including its failures, through
    the actual canonical projection. No intermediate wire or key is inferred. -/
theorem raw_eq [DecidableEq K] (wf : g.WellFormed nativeSignature [pol]) (key : Nat → Tag → K)
    (fuel : Nat) (env : List Nat) (st : FanContext.Context K) (visible : Visible g e) :
    readAt (part g key) fuel (env.map (index (names g))) st (renameEndpoint (index (names g)) e) =
      rawRead g key fuel env st e := by
  induction fuel generalizing env st e with
  | zero => rfl
  | succ k ih =>
    obtain ⟨same,children⟩ := raw_layer wf key visible st
    simp only [readAt,rawRead,decode,same]
    cases layer : rawMove g key e st with
    | mk v next =>
      rw [layer] at children
      cases v with
      | stuck => rfl
      | binder n =>
        simp only [Readback.View.rename,positions_rename (index_injective (names g))]
      | abstraction n =>
        exact congrArg (Option.map Term.lam) (ih (e := .port n 2) (n :: env) next children)
      | application f a =>
        simp only [Readback.View.rename,ih env next children.1,ih env next children.2]
      | follow f => exact ih env next children

/-- On every finite prefix of an arbitrary closed source, the literal net
    and its producer ancestry suffice for the public reading. -/
theorem raw_reachable (closed : t.Closed) (pre : Schedule.Steps (RefStep o) count (refInit A t) r)
    (seen : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] (fun _ => []) (.pin 0) = some v) :
    ScopedReferenceReading.reading.denotes (LampingPublicCriterion.retained r) v := by
  apply reachable closed pre
  exact (raw_eq (reference_compiled_wellFormed closed pre) _ fuel [] (fun _ => []) (e := .pin 0) rfl).trans seen

end S8S10.PortOrigin.NativeBalancedFanRead
