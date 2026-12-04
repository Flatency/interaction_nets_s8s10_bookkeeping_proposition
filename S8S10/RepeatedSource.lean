import S8S10.PortOriginQualified

namespace S8S10.PortOrigin.RepeatedSource

open Source (Addr)
open Development (Mark Marked Row)

/-- One selected beta step at a *current* term address. Each successful result
carries the ordinary beta derivation for its erasure. Original marks survive
the descent and capture-avoiding substitution. -/
def stepAt (t : Marked) (p : Addr) : Option {u : Marked // Term.Beta t.erase u.erase} :=
  match t, p with
  | .app _ (.lam _ b) a, [] =>
      some ⟨Development.inst b a, by rw [Development.erase_inst]; exact .contract _ _⟩
  | .lam m b, .body :: rest => do
      let ⟨u, hu⟩ ← stepAt b rest
      return ⟨.lam m u, .body hu⟩
  | .app m f a, .fn :: rest => do
      let ⟨u, hu⟩ ← stepAt f rest
      return ⟨.app m u a, .fn hu⟩
  | .app m f a, .arg :: rest => do
      let ⟨u, hu⟩ ← stepAt a rest
      return ⟨.app m f u, .arg hu⟩
  | _, _ => none

abbrev idTerm := Source.idTerm
private def selfBody : Term := .app (.var 0) (.var 0)
def callee : Term := .lam (.app (.lam selfBody) idTerm)
private def callF : Term := .app (.var 1) idTerm
private def bodyF : Term := .lam (.app (.app (.var 0) callF) callF)
def source : Term := .app (.lam bodyF) callee

def outerCut : Addr := []
def sharedInnerCut : Addr := [.arg, .body]
def inputI : Addr := sharedInnerCut ++ [.arg]

/-- The calls occupy the first and second operands of h. Removing each call's
outer application leaves its callee body at exactly the same address. -/
def innerAfter : Bool → Addr
  | false => [.body, .fn, .arg]
  | true => [.body, .arg]

def siteF (i : Bool) : Addr := [.fn, .body] ++ innerAfter i ++ [.fn]
private def xArg (j : Bool) : Branch := if j then .arg else .fn
def siteX (j : Bool) : Addr := sharedInnerCut ++ [.fn, .body, xArg j]
def binderPath (i j : Bool) : Addr := innerAfter i ++ [xArg j]
def variablePath (i j : Bool) : Addr := binderPath i j ++ [.body]

theorem original_uses :
    Source.usesOf source [.fn] = [siteF false, siteF true] ∧
    Source.usesOf source (sharedInnerCut ++ [.fn]) = [siteX false, siteX true] := by decide

def initial := Development.run source []

private def selected (t : Marked) (p : Addr) (ok : (stepAt t p).isSome = true) : Marked :=
  ((stepAt t p).get ok).val

private theorem selected_beta (t : Marked) (p : Addr) (ok : (stepAt t p).isSome = true) :
    t.erase.Beta (selected t p ok).erase := ((stepAt t p).get ok).property

def afterOuter := selected initial outerCut (by decide)
def afterCall₀ := selected afterOuter (innerAfter false) (by decide)
def beforeInner := selected afterCall₀ (innerAfter true) (by decide)
def afterInner₀ := selected beforeInner (innerAfter false) (by decide)
def afterInner := selected afterInner₀ (innerAfter true) (by decide)

/-- Both applications of the copied callee precede the two separate inner beta
events. A proof of successful contraction was required to construct each state. -/
theorem two_dynamic_inner_steps :
    source.Beta afterOuter.erase ∧ afterOuter.erase.Beta afterCall₀.erase ∧
    afterCall₀.erase.Beta beforeInner.erase ∧ beforeInner.erase.Beta afterInner₀.erase ∧
    afterInner₀.erase.Beta afterInner.erase :=
  ⟨selected_beta initial outerCut _, selected_beta afterOuter (innerAfter false) _,
    selected_beta afterCall₀ (innerAfter true) _, selected_beta beforeInner (innerAfter false) _,
    selected_beta afterInner₀ (innerAfter true) _⟩

theorem repeated_development : source.Reduces afterInner.erase := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := two_dynamic_inner_steps
  exact .step h₁ (.step h₂ (.step h₃ (.step h₄ (.step h₅ (.refl _)))))

/-- Inspect the second redex at the instant it fires, after the first inner event. -/
def eventInput (i : Bool) := if i then afterInner₀ else beforeInner
def eventMark (i : Bool) := markAt (eventInput i) (innerAfter i)
def useMark (i j : Bool) := markAt (eventInput i) (innerAfter i ++ [.fn, .body, xArg j])

theorem dynamic_origins (i j : Bool) :
    eventMark i = some ⟨sharedInnerCut, [siteF i]⟩ ∧
    useMark i j = some ⟨siteX j, [siteF i]⟩ ∧
    markAt (eventInput i) (innerAfter i ++ [.arg]) = some ⟨inputI, [siteF i]⟩ := by
  cases i <;> cases j <;> decide

def realRows := Development.collect [] afterInner

/-- The repeated outer tag appears on both the substituted variable and its
actual. This is the list produced by the existing marked substitution. -/
theorem actual_rows (i j : Bool) :
    let trail := [siteF i, siteX j, siteF i]
    (⟨inputI, binderPath i j, trail⟩ : Row) ∈ realRows ∧
    (⟨inputI ++ [.body], variablePath i j, trail⟩ : Row) ∈ realRows := by
  cases i <;> cases j <;> decide

theorem lexical_iff (i j k l : Bool) :
    Source.binderAt afterInner.erase (variablePath i j) = some (binderPath k l) ↔ i = k ∧ j = l := by
  cases i <;> cases j <;> cases k <;> cases l <;> decide

def origin (side : LamSide) (j : Bool) : AuxOrigin := ⟨inputI, side, .useSite (siteX j)⟩
private def addr (p : Addr) : Address := ⟨none, p⟩

/-- The old port filter admits an address from each invocation through the
same input x-use, for both the binder side and the body side of the copied I. -/
theorem coarse_residuals (j : Bool) :
    residuals [none] realRows (origin .binder j) = [addr (binderPath false j), addr (binderPath true j)] ∧
    residuals [none] realRows (origin .body j) = [addr (variablePath false j), addr (variablePath true j)] := by
  cases j <;> decide

export Qualified (matchesUse matchesUse_iff qualifiedPaths)

def eventResiduals := qualifiedPaths realRows inputI

theorem qualified_residuals (i j : Bool) :
    (useMark i j).map (eventResiduals .binder) = some [binderPath i j] ∧
    (useMark i j).map (eventResiduals .body) = some [variablePath i j] := by
  cases i <;> cases j <;> decide

theorem qualified_mark (i j : Bool) :
    eventResiduals .binder ⟨siteX j, [siteF i]⟩ = [binderPath i j] ∧
    eventResiduals .body ⟨siteX j, [siteF i]⟩ = [variablePath i j] := by
  cases i <;> cases j <;> decide

def coarsePaths (side : LamSide) (request : Mark) :=
  (residuals [none] realRows ⟨inputI, side, .useSite request.origin⟩).map Address.path

/-- Compare a binder request from call i against a variable request from call k
by ordinary de Bruijn lookup on the final term. Both requests come from the
marked source immediately before their respective beta events. -/
def requestBinding (paths : LamSide → Mark → List Addr) (i j k l : Bool) : Option Bool := do
  let binder ← useMark i j
  let use ← useMark k l
  return (paths .body use).any fun occurrence =>
    (Source.binderAt afterInner.erase occurrence).any (paths .binder binder).contains

theorem coarse_binding (i j k l : Bool) :
    requestBinding coarsePaths i j k l = some (j == l) := by
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem qualified_binding (i j k l : Bool) :
    requestBinding eventResiduals i j k l = some ((i == k) && (j == l)) := by
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem cross_call_false_positive (j : Bool) :
    requestBinding coarsePaths false j true j = some true ∧
    requestBinding eventResiduals false j true j = some false ∧
    Source.binderAt afterInner.erase (variablePath true j) ≠ some (binderPath false j) := by
  cases j <;> decide

def rightCallFirst := selected afterOuter (innerAfter true) (by decide)
def bothCallsRightFirst := selected rightCallFirst (innerAfter false) (by decide)
def rightInnerFirst := selected bothCallsRightFirst (innerAfter true) (by decide)
def bothInnersRightFirst := selected rightInnerFirst (innerAfter false) (by decide)

/-- After the common outer step, reverse both the call order and the inner
redex order. Equality of the final marked trees includes every node's copy history. -/
theorem opposite_source_steps :
    afterOuter.erase.Beta rightCallFirst.erase ∧ rightCallFirst.erase.Beta bothCallsRightFirst.erase ∧
    bothCallsRightFirst.erase.Beta rightInnerFirst.erase ∧ rightInnerFirst.erase.Beta bothInnersRightFirst.erase ∧
    bothInnersRightFirst = afterInner :=
  ⟨selected_beta afterOuter (innerAfter true) _, selected_beta rightCallFirst (innerAfter false) _,
    selected_beta bothCallsRightFirst (innerAfter true) _, selected_beta rightInnerFirst (innerAfter false) _,
    rfl⟩

theorem opposite_request_marks (i j : Bool) :
    let input := if i then bothCallsRightFirst else rightInnerFirst
    markAt input (innerAfter i) = eventMark i ∧
    markAt input (innerAfter i ++ [.fn, .body, xArg j]) = useMark i j := by
  cases i <;> cases j <;> decide

end S8S10.PortOrigin.RepeatedSource
