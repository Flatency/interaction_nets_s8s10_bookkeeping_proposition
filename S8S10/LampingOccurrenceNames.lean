import S8S10.LampingResidualOrigins
import S8S10.LampingBindingCursor

namespace S8S10.PortOrigin.LampingOccurrenceNames

open Lamping Lambda.Labelled
open Source (Addr subtermAt binderAt)
open LampingProjection (encode)

/-- The first original edge of each child route on the way down.
    The root is the empty list. Neither branch tags nor physical names
    occur in the result. Names are relative to a fixed INIT and reduct. -/
abbrev Name := List Nat

def atPath (t : LTerm) : Addr → Option Name
  | [] => some []
  | d :: p => do
    let child ← match t,d with
      | .lam _ b,.body => some b
      | .app _ f _,.fn => some f
      | .app _ _ a,.arg => some a
      | _,_ => none
    return (← child.label.firstAtom) :: (← atPath child p)

/-- Decode with the actual child labels of the residual. -/
def locate (t : LTerm) : Name → Option Addr
  | [] => some []
  | i :: is =>
    match t with
    | .var .. => none
    | .lam _ b => if b.label.firstAtom = some i then (locate b is).map (.body :: ·) else none
    | .app _ f a =>
      if f.label.firstAtom = some i then (locate f is).map (.fn :: ·)
      else if a.label.firstAtom = some i then (locate a is).map (.arg :: ·) else none

private theorem head_atom (h : TermRoutes edges env ctx t) :
    ∃ i e, t.label.firstAtom = some i ∧ e ∈ edges ∧ e.atom = Label.atom i ∧ e.fromPort = ctx := by
  cases h with
  | var route | lam route _ | app route _ _ =>
    obtain ⟨i,e,id,mem,atom,from_⟩ := route.first_atom
    exact ⟨i,e,id,mem,atom,from_⟩

private theorem siblings (hi : INIT seed)
    (left : TermRoutes (sourceEdges [] .external seed) env (.appFn l) f)
    (right : TermRoutes (sourceEdges [] .external seed) env (.appArg l) a) :
    f.label.firstAtom ≠ a.label.firstAtom := by
  obtain ⟨i,e,hf,he,atom,from_⟩ := head_atom left
  obtain ⟨j,d,ha,hd,other,to_⟩ := head_atom right
  intro eq
  cases Option.some.inj (hf.symm.trans (eq.trans ha))
  cases sourceEdges_unique hi he hd (atom.trans other.symm)
  exact SourcePort.noConfusion (from_.symm.trans to_)

private theorem inverse (hi : INIT seed) (routes : TermRoutes (sourceEdges [] .external seed) env ctx t)
    (p : Addr) (w : Name) : atPath t p = some w ↔ locate t w = some p := by
  induction p generalizing t env ctx w with
  | nil =>
    cases w with
    | nil => simp [atPath,locate]
    | cons i is =>
      cases routes <;> simp [atPath,locate] <;> split <;> simp <;> split <;> simp
  | cons d p ih =>
    cases w with
    | nil =>
      cases routes <;> cases d <;> simp [atPath,locate,Option.bind_eq_some_iff]
    | cons i is =>
      cases routes with
      | var route => cases d <;> simp [atPath,locate]
      | lam route body =>
        cases d <;> simp [atPath,locate,Option.bind_eq_some_iff,ih body is] <;> split <;> simp_all
      | app route fn arg =>
        have apart := siblings hi fn arg
        cases d <;> simp [atPath,locate,Option.bind_eq_some_iff] <;>
          split <;> simp_all [ih fn is,ih arg is] <;> first | grind | (split <;> simp_all [ih fn is,ih arg is])

private theorem exists_name (routes : TermRoutes edges env ctx t) (erased : t.erase = encode u)
    (hit : subtermAt u p = some v) : ∃ w, atPath t p = some w := by
  induction p generalizing t env ctx u with
  | nil => exact ⟨[],rfl⟩
  | cons d p ih =>
    cases routes with
    | var route => cases u <;> cases d <;> simp_all [LTerm.erase,encode,subtermAt]
    | lam route body =>
      cases u <;> cases d <;> simp_all only [LTerm.erase,encode,Lambda.Term.lam.injEq,subtermAt,reduceCtorEq] <;>
        obtain ⟨i,_,first,_⟩ := head_atom body <;> obtain ⟨w,read⟩ := ih body erased hit <;>
        exact ⟨i :: w,by simp [atPath,first,read]⟩
    | app route fn arg =>
      cases u <;> cases d <;> simp_all only [LTerm.erase,encode,Lambda.Term.app.injEq,subtermAt,reduceCtorEq]
      · obtain ⟨i,_,first,_⟩ := head_atom fn
        obtain ⟨w,read⟩ := ih fn erased.1 hit
        exact ⟨i :: w,by simp [atPath,first,read]⟩
      · obtain ⟨i,_,first,_⟩ := head_atom arg
        obtain ⟨w,read⟩ := ih arg erased.2 hit
        exact ⟨i :: w,by simp [atPath,first,read]⟩

theorem roundtrip (hist : History ps (initLabels (encode t)) lab) :
    atPath lab p = some w ↔ locate lab w = some p :=
  inverse (init_is_INIT _) (hist.generated_source_routes (init_is_INIT _)) _ _

theorem named (hist : History ps (initLabels (encode t)) lab) (endAt : lab.erase = encode u)
    (hit : subtermAt u p = some v) : ∃ w, atPath lab p = some w :=
  exists_name (hist.generated_source_routes (init_is_INIT _)) endAt hit

theorem distinguishes (hist : History ps (initLabels (encode t)) lab)
    (left : atPath lab p = some w) (right : atPath lab q = some w) : p = q :=
  Option.some.inj (((roundtrip hist).mp left).symm.trans ((roundtrip hist).mp right))

/-- Permutation-equivalent histories give the same names as partial
    functions, including failure on missing occurrences. -/
theorem permutation {a b : Lambda.ParallelHistory (encode t) dst} (eq : Lambda.PermEq a b)
    (left : History a.derivation.paths (initLabels (encode t)) l)
    (right : History b.derivation.paths (initLabels (encode t)) r) : atPath l = atPath r ∧ locate l = locate r := by
  cases PermEq.labelled_unique eq (erase_initLabels _) left right
  exact ⟨rfl,rfl⟩

end S8S10.PortOrigin.LampingOccurrenceNames
