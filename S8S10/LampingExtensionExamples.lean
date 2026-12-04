import S8S10.LampingSurvivingVariables
import S8S10.NonNormalizingSourceExamples

namespace S8S10.PortOrigin.LampingExtensionExamples

open Lamping
open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (initial step run redexAddresses)
open LampingProjection (direction address)
open LampingCommonExtension

namespace Erasure

private def identityTerm : Term := .lam (.var 0)
def source : Term := .app (.lam identityTerm) identityTerm
abbrev before := initial source
def after_ := (step before []).get (by decide)
private theorem fire : step before [] = some after_ := (Option.some_get _).symm
private theorem no_step (empty : redexAddresses s = []) (path : run s ps = some z) :
    ps = [] ∧ z = s := by
  cases ps with
  | nil => exact ⟨rfl,(Option.some.inj path).symm⟩
  | cons p rest =>
    obtain ⟨u,h,_⟩ := Option.bind_eq_some_iff.mp path
    exact False.elim (List.not_mem_nil (empty ▸ (FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,h⟩)))

private theorem possible (path : run before ps = some z) :
    ps = [] ∧ z = before ∨ ps = [[]] ∧ z = after_ := by
  cases ps with
  | nil => exact .inl ⟨rfl,(Option.some.inj path).symm⟩
  | cons p rest =>
    obtain ⟨u,h,tail⟩ := Option.bind_eq_some_iff.mp path
    have only : redexAddresses before = [[]] := by decide
    obtain rfl : p = [] := List.mem_singleton.mp (only ▸ FiniteSourceHistory.mem_redexAddresses.mpr ⟨u,h⟩)
    obtain rfl : u = after_ := Option.some.inj (h.symm.trans fire)
    obtain ⟨rfl,rfl⟩ := no_step (by decide) tail
    exact .inr ⟨rfl,rfl⟩

def useAt (argument : Bool) : Addr := if argument then [.arg,.body] else [.fn,.body,.body]
def owner (argument : Bool) : Addr := if argument then [.arg] else [.fn,.body]

theorem before_bindings (side : Bool) :
    Source.binderAt before.erase (useAt side) = some (owner side) := by cases side <;> decide

theorem common : ∃ target : Target source,
    Nonempty (Extension target [] before) ∧ Nonempty (Extension target [[]] after_) :=
  two_scripts (by simp [source,identityTerm,Term.Closed,Term.Scoped]) rfl (by simp [run,fire])

/-- Every common graph compares the original term to the root contractum.
    Both original lexical pairs exist. Only the function's body variable
    has a descendant, independently of the particular completion. -/
theorem surviving_side {target : Target source} (left : Extension target [] before)
    (right : Extension target [[]] after_) (side : Bool) :
    Survives left ((useAt side).map direction) ↔ side = false := by
  obtain ⟨z,path,term⟩ := right.replay
  obtain ⟨_,rfl⟩ := no_step (by decide) path
  obtain ⟨u,fromLeft,last⟩ := left.replay
  have tail : left.tail.derivation.paths.map address = [[]] := by
    rcases possible fromLeft with ⟨_,rfl⟩ | ⟨ps,_⟩
    · exact False.elim ((by decide : before.erase ≠ after_.erase) (last.trans term.symm))
    · exact ps
  rw [survives_iff,tail]
  cases side <;> decide

end Erasure

namespace Divergence

open NonNormalizingSourceExamples (program)
open SourceHistoryContext (wrap)
private abbrev headUse : Addr := [.body,.fn,.fn]
private def context (l r : Term) := Term.lam (.app (.app (.var 0) l) r)
private def frame (l r : Marked) := Marked.lam ⟨[],[]⟩
  (wrap ⟨[.body],[]⟩ ⟨[.body,.fn],[]⟩ ⟨headUse,[]⟩ 0 l r)

private theorem shape (path : run (initial (context a b)) ps = some z) :
    ∃ l r, z = frame l r := by
  have seed : ∃ l r, initial (context a b) = frame l r := ⟨_,_,rfl⟩
  obtain ⟨l,r,h⟩ := seed
  rw [h] at path
  obtain ⟨x,y,endAt,_,_⟩ := SourceHistoryContext.project_under_binder (FiniteSourceHistory.reach_of_run path)
  exact ⟨x,y,endAt⟩

private theorem survives_head {a b : Term} (path : run (initial (context a b)) ps = some z) :
    anyResidual (context a b) ps [(headUse,[])] = true := by
  obtain ⟨l,r,rfl⟩ := shape path
  have lookup : RepeatedSource.markAt (frame l r) headUse = some ⟨headUse,[]⟩ := rfl
  let test (v : Addr) := LampingResidualOrigins.originAt (frame l r) v == some headUse &&
    (Source.subtermAt (frame l r).erase v).any (fun x => x matches .var _)
  have present : headUse ∈ (FiniteSourceHistory.addresses (frame l r)).filter test :=
    List.mem_filter.mpr ⟨SourceMarkWords.address_mem lookup,rfl⟩
  have nonempty : ((FiniteSourceHistory.addresses (frame l r)).filter test).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (fun empty => by rw [empty] at present; cases present)
  simpa [anyResidual,residualVariables,path,test] using nonempty

private theorem loop (closed : t.Closed) {target : Target t} (e : Extension target xs s)
    (form : s.erase = context a b) : HasLoop e [(headUse,[])] := by
  obtain ⟨image,ran,_⟩ := LampingProjection.replay_history (s := initial s.erase) e.tail.derivation.valid
    (congrArg LampingProjection.encode (FiniteSourceHistory.initial_erase s.erase))
  apply (anyResidual_iff closed e ?_).mp
  · let moves := e.tail.derivation.paths.map address
    have retained (term : Term) (eq : term = context a b) (path : run (initial term) moves = some image) :
        anyResidual term moves [(headUse,[])] = true := by
      cases eq
      exact survives_head path
    exact retained s.erase form ran
  · intro v b mem
    obtain eq := List.mem_singleton.mp mem
    cases eq
    rw [form]
    rfl

/-- In the closed context λh. h component Ω, the head occurrence has a
    binding loop on one common graph for any two independently chosen
    finite scripts. Ω can reduce arbitrarily often in either script. -/
theorem two_prefixes (closed : (program component).Closed)
    (left : run (initial (program component)) xs = some s)
    (right : run (initial (program component)) ys = some u) :
    (∀ nf, ¬ (program component).NormalFormOf nf) ∧
    ∃ target : Target (program component), ∃ e : Extension target xs s, ∃ f : Extension target ys u,
      HasLoop e [(headUse,[])] ∧ HasLoop f [(headUse,[])] := by
  obtain ⟨target,⟨e⟩,⟨f⟩⟩ := two_scripts closed left right
  obtain ⟨a,b,eq⟩ := shape left
  obtain ⟨c,d,eq'⟩ := shape right
  exact ⟨NonNormalizingSourceExamples.no_nf component,target,e,f,loop closed e (eq ▸ rfl : s.erase = context a.erase b.erase),
    loop closed f (eq' ▸ rfl : u.erase = context c.erase d.erase)⟩

end Divergence

end S8S10.PortOrigin.LampingExtensionExamples
