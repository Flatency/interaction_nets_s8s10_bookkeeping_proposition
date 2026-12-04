import S8S10.RepeatedLocalHistory
import S8S10.PortOriginLineage

namespace S8S10.PortOrigin.FlatCopyHistoryAudit

open Source (Addr subtermAt)
open Development (Mark Marked)
open FiniteSourceHistory (initial step run)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)

/-- Each insertion records its substituted variable and its actual node separately. -/
inductive Tree where
  | original (origin : Addr)
  | insert (use actual : Tree)
  deriving DecidableEq, Repr

def Tree.flat : Tree → Mark
  | .original origin => ⟨origin,[]⟩
  | .insert use actual => Lineage.inserted use.flat actual.flat

/-- A partial audit of a node at the end of an actual marked source script.
    An insertion has two observed parents in the same pre-state. Its use must
    refer to the contracted binder at the correct de Bruijn depth. -/
inductive At (src : Term) : List Addr → Marked → Addr → Tree → Prop where
  | original (reached : run (initial src) script = some s)
      (read : markAt s p = some ⟨origin,[]⟩) : At src script s p (.original origin)
  | insert (redex : subtree s cut = some (.app m (.lam l body) arg))
      (owns : subtermAt body.erase use = some (.var (use.count .body)))
      (left : At src script s (cut ++ .fn :: .body :: use) useTree)
      (right : At src script s (cut ++ .arg :: inside) actualTree)
      (fired : step s cut = some u) :
      At src (script ++ [cut]) u (cut ++ (use ++ inside)) (.insert useTree actualTree)

private theorem mark_inside (s : Marked) (cut p : Addr) :
    markAt s (cut ++ p) = (subtree s cut).bind (fun t => markAt t p) := by
  induction cut generalizing s with
  | nil => simp [subtree]
  | cons d ds ih => cases s <;> cases d <;> first | rfl | exact ih _

theorem At.read (audit : At src script s p tree) : markAt s p = some tree.flat := by
  induction audit with
  | original _ read => exact read
  | @insert s cut m l body arg use script useTree inside actualTree u site owns _ _ fired lhs rhs =>
    rw [mark_inside, site] at lhs rhs
    have target := RepeatedLocalHistory.subtree_after_step fired
    rw [RepeatedLocalHistory.contractumAt, site] at target
    rw [mark_inside, target]
    change markAt (Development.inst body arg) (use ++ inside) = _
    have inserted := Development.mark_after_inst body arg use inside _ owns lhs
    rw [inserted]
    change markAt arg inside = _ at rhs
    rw [rhs]
    rfl

/-- (λx. (λy. y) x) I. The internal identity can fire before or after x is substituted. -/
def source : Term := .app (.lam (.app (.lam (.var 0)) (.var 0))) (.lam (.var 0))
def inner : Addr := [.fn,.body]
def x : Addr := inner ++ [.arg]
def y : Addr := inner ++ [.fn,.body]
def object : Addr := [.arg]
def leftTree : Tree := .insert (.insert (.original y) (.original x)) (.original object)
def rightTree : Tree := .insert (.original y) (.insert (.original x) (.original object))

private def afterInner := (step (initial source) inner).get (by decide)
private def afterOuter := (step (initial source) []).get (by decide)
def finalTerm : Marked := .lam ⟨object,[y,x]⟩ (.var ⟨object ++ [.body],[y,x]⟩ 0)

/-- Immediately before the final beta the inner-first use is the transported
    x. In the outer-first order the use is the original y, and its actual
    already carries x. -/
theorem last_parents :
    ((run (initial source) [inner]).bind (fun s => markAt s [.fn,.body])) = some ⟨x,[y]⟩ ∧
    ((run (initial source) [inner]).bind (fun s => markAt s [.arg])) = some ⟨object,[]⟩ ∧
    ((run (initial source) [[]]).bind (fun s => markAt s [.fn,.body])) = some ⟨y,[]⟩ ∧
    ((run (initial source) [[]]).bind (fun s => markAt s [.arg])) = some ⟨object,[x]⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem inner_first : At source [inner,[]] finalTerm [] leftTree := by
  apply At.insert (script := [inner]) (cut := []) (use := []) (inside := []) (s := afterInner)
    (redex := rfl) (owns := rfl) (fired := rfl)
  · exact At.insert (script := []) (cut := inner) (use := []) (inside := []) (s := initial source)
      rfl rfl (.original rfl rfl) (.original rfl rfl) rfl
  · exact .original rfl rfl

theorem outer_first : At source [[],[]] finalTerm [] rightTree := by
  apply At.insert (script := [[]]) (cut := []) (use := []) (inside := []) (s := afterOuter)
    (redex := rfl) (owns := rfl) (fired := rfl)
  · exact .original rfl rfl
  · exact At.insert (script := []) (cut := []) (use := [.arg]) (inside := []) (s := initial source)
      rfl rfl (.original rfl rfl) (.original rfl rfl) rfl

/-- Distinct parent groupings at the root of the *same* complete marked
    normal form, reached by two legal reductions of a closed source. -/
theorem two_orders :
    source.Closed ∧ finalTerm.erase.normal = true ∧
      run (initial source) [inner,[]] = some finalTerm ∧ run (initial source) [[],[]] = some finalTerm ∧
      leftTree ≠ rightTree ∧ leftTree.flat = rightTree.flat ∧ leftTree.flat = ⟨object,[y,x]⟩ := by
  refine ⟨by simp [source,Term.Closed,Term.Scoped],rfl,rfl,rfl,by decide,rfl,rfl⟩

/-- Even access to the entire final marked syntax tree cannot recover the
    grouping of the actual insertion events for both source schedules. -/
theorem no_endpoint_decoder :
    ¬ ∃ decode : Marked → Addr → Option Tree, ∀ {script s p tree},
      At source script s p tree → decode s p = some tree := by
  rintro ⟨decode,correct⟩
  have same := Option.some.inj ((correct inner_first).symm.trans (correct outer_first))
  exact (by decide : leftTree ≠ rightTree) same

end S8S10.PortOrigin.FlatCopyHistoryAudit
