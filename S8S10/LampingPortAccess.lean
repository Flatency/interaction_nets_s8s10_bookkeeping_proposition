import S8S10.LampingProjection
import S8S10.CompiledInput

namespace S8S10.PortOrigin.LampingProjection

open Lamping
open Source (Addr binderAt subtermAt)
open Readback (readAt view fuelBound)

/-- Ask for a single variable by walking the physical graph. Follow sharing
    wires without consuming syntax directions. A lambda pushes its actual ID. -/
def variableAt (g : Net Tag) : Nat → List Nat → Endpoint → Addr → Option Nat
  | 0, _, _, _ => none
  | n+1, env, sink, p =>
    match view g sink, p with
    | .follow e, _ => variableAt g n env e p
    | .binder id, [] => (env.finIdxOf? id).map Fin.val
    | .abstraction id, .body :: q => variableAt g n (id :: env) (.port id 2) q
    | .application f _, .fn :: q => variableAt g n env f q
    | .application _ a, .arg :: q => variableAt g n env a q
    | _, _ => none

private def index? : Term → Option Nat
  | .var i => some i
  | _ => none

theorem variableAt_of_read (read : readAt g n env sink = some t) (p : Addr) :
    variableAt g n env sink p = (subtermAt t p).bind index? := by
  induction n generalizing env sink t p with
  | zero => contradiction
  | succ n ih =>
    cases access : view g sink <;> simp only [readAt,access] at read <;> simp only [variableAt,access]
    case stuck => contradiction
    case binder id =>
      obtain ⟨k,found,rfl⟩ := Option.map_eq_some_iff.mp read
      cases p with
      | nil => simp [found,subtermAt,index?]
      | cons d p => cases d <;> rfl
    case follow e => exact ih read p
    case abstraction id =>
      obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp read
      cases p with
      | nil => rfl
      | cons d p => cases d <;> first | exact ih body p | rfl
    case application f a =>
      obtain ⟨ft,fn,rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨at_,arg,rfl⟩ := Option.map_eq_some_iff.mp rest
      cases p with
      | nil => rfl
      | cons d p => cases d <;> first | exact ih fn p | exact ih arg p | rfl

/-- The binder is named by its observable syntax address, independently of
    physical names. Both the index lookup and the path are checked. -/
def NativeBinds (g : Net Tag) (sink : Endpoint) (v b : Addr) : Prop :=
  ∃ q, v = b ++ .body :: q ∧ variableAt g (fuelBound g) [] sink v = some (q.count .body)

theorem nativeBinds_iff (read : readAt g n [] sink = some t) :
    NativeBinds g sink v b ↔ binderAt t v = some b := by
  unfold NativeBinds
  rw [variableAt_of_read (Readback.readAt_bound read)]
  constructor
  · rintro ⟨q,split,h⟩
    obtain ⟨node,atVar,index⟩ := Option.bind_eq_some_iff.mp h
    cases node with
    | lam | app => contradiction
    | var k =>
      cases index
      exact (variable_owner atVar).mpr ⟨q,split,rfl⟩
  · intro h
    obtain ⟨body,q,split,lam,leaf⟩ := LexicalSubterm.binder_iff.mp h
    refine ⟨q,split,?_⟩
    rw [split,descend lam]
    change (subtermAt body q).bind index? = _
    rw [leaf]
    rfl

/-- Concrete comparison of the two compilers. The S8S10 query starts at the
    root demand's source socket for *any* APP/LAPP placement. -/
theorem compiled_access (A : Placement) (closed : t.Closed) (v b : Addr) :
    NativeBinds (compileRoot A t) (.port 0 0) v b ↔
    AccessBinds (AG.encode 0 (encode t)).net (.inl ()) v b := by
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed A t closed)
  obtain ⟨_,read⟩ := (Compiler.compileRoot_syntax A t closed).read reg
  exact (nativeBinds_iff read).trans (accessBinds_iff _ _
    (AG.encode_closed_matches _ ((index_scoped t 0).mpr closed) 0)).symm

end S8S10.PortOrigin.LampingProjection
