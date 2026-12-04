import S8S10.Translation

namespace S8S10.PortOrigin.Source

abbrev Addr := List Branch

/-- Addresses point into ordinary source syntax, using the compiler's branch alphabet. -/
def subtermAt : Term → Addr → Option Term
  | t, [] => some t
  | .lam b, .body :: p => subtermAt b p
  | .app f _, .fn :: p => subtermAt f p
  | .app _ a, .arg :: p => subtermAt a p
  | _, _ => none

/-- Descend from the root, pushing the absolute address of each enclosing lambda.
At a variable leaf its de Bruijn index selects its lexical binder. -/
private def resolve : Term → Addr → Addr → List Addr → Option Addr
  | .var k, [], _, env => env[k]?
  | .lam b, .body :: p, here, env =>
      resolve b p (here ++ [.body]) (here :: env)
  | .app f _, .fn :: p, here, env => resolve f p (here ++ [.fn]) env
  | .app _ a, .arg :: p, here, env => resolve a p (here ++ [.arg]) env
  | _, _, _, _ => none

def binderAt (t : Term) (p : Addr) : Option Addr := resolve t p [] []

/-- Crossing a lambda increments both the number of inner binders on the
    path and the index at which an existing lexical binder is found. -/
private theorem resolve_index (p : Addr) (t : Term) (i : Nat)
    (leaf : subtermAt t p = some (.var (i + p.count .body))) (here : Addr) (env : List Addr) :
    resolve t p here env = env[i]? := by
  induction p generalizing t i here env with
  | nil =>
    have eq : t = .var i := by simpa [subtermAt] using leaf
    cases eq
    rfl
  | cons edge p ih =>
    cases t with
    | var => cases edge <;> cases leaf
    | lam b =>
      cases edge with
      | fn | arg => cases leaf
      | body =>
        exact ih b (i+1) (by simpa [subtermAt,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using leaf)
          (here ++ [.body]) (here :: env)
    | app f a =>
      cases edge with
      | body => cases leaf
      | fn => exact ih f i (by simpa [subtermAt] using leaf) (here ++ [.fn]) env
      | arg => exact ih a i (by simpa [subtermAt] using leaf) (here ++ [.arg]) env

private theorem resolve_at_lambda (owner : Addr) (t : Term)
    (atLam : subtermAt t owner = some (.lam b))
    (atVar : subtermAt b p = some (.var (p.count .body))) (here : Addr) (env : List Addr) :
    resolve t (owner ++ .body :: p) here env = some (here ++ owner) := by
  induction owner generalizing t here env with
  | nil =>
    obtain rfl : t = .lam b := by simpa [subtermAt] using atLam
    simpa only [List.append_nil] using resolve_index p b 0 (by simpa using atVar)
      (here ++ [.body]) (here :: env)
  | cons edge rest ih =>
    cases t with
    | var => cases edge <;> cases atLam
    | lam inner =>
      cases edge with
      | fn | arg => cases atLam
      | body =>
        exact (ih inner atLam (here ++ [.body]) (here :: env)).trans (congrArg some (List.append_assoc here [.body] rest))
    | app f a =>
      cases edge with
      | body => cases atLam
      | fn => exact (ih f atLam (here ++ [.fn]) env).trans (congrArg some (List.append_assoc here [.fn] rest))
      | arg => exact (ih a atLam (here ++ [.arg]) env).trans (congrArg some (List.append_assoc here [.arg] rest))

/-- An index equal to the number of lambda bodies traversed inside this
    body resolves to the designated enclosing lambda in the entire term. -/
theorem binderAt_of_body_index (atLam : subtermAt t owner = some (.lam b))
    (atVar : subtermAt b p = some (.var (p.count .body))) :
    binderAt t (owner ++ .body :: p) = some owner :=
  resolve_at_lambda owner t atLam atVar [] []

private def varPaths : Term → Addr → List Addr
  | .var _, p => [p]
  | .lam b, p => varPaths b (p ++ [.body])
  | .app f a, p => varPaths f (p ++ [.fn]) ++ varPaths a (p ++ [.arg])

/-- All uses of a particular binder in syntax traversal order. -/
def usesOf (t : Term) (binder : Addr) : List Addr :=
  (varPaths t []).filter fun p => binderAt t p == some binder

def idTerm : Term := .lam (.var 0)

/-- External output is a coordinate of the observation, separate from the path in I. -/
abbrev OutputAddr := Bool × Addr

def passiveForest (_output : Bool) : Term := idTerm
def passiveOccurrence (i : Bool) : OutputAddr := (i, [.body])
def passiveCopy (i : Bool) : OutputAddr := (i, [])

def passiveBinderAt (p : OutputAddr) : Option OutputAddr :=
  (binderAt (passiveForest p.1) p.2).map fun binder => (p.1, binder)

theorem passiveLexical (i : Bool) :
    passiveBinderAt (passiveOccurrence i) = some (passiveCopy i) := rfl

theorem passiveMatches (i k : Bool) :
    passiveBinderAt (passiveOccurrence i) = some (passiveCopy k) ↔ i = k := by
  cases i <;> cases k <;> decide

private def outerBody : Term :=
  .lam (.app (.app (.var 1) (.var 0)) (.var 1))
private def xBody : Term := .app (.var 0) (.var 0)
private def zTerm : Term := .lam (.var 1)
def wTerm : Term := .lam (.app (.lam xBody) zTerm)
def openSource : Term := .app (.lam outerBody) wTerm

def originalY : Addr := [.arg]
def innerRedex : Addr := originalY ++ [.body]
def originalZ : Addr := innerRedex ++ [.arg]
def openPlace : Placement := fun p => p == innerRedex
def originalU : Addr := [.fn]
def originalX : Addr := innerRedex ++ [.fn]

/-- The first u is the function of (u h); the second is the final argument. -/
private def uInBody : Bool → Addr
  | false => [.body, .fn, .fn]
  | true => [.body, .arg]

/-- The two x's are the function and the argument of (x x), respectively. -/
private def xInBody : Bool → Addr
  | false => [.fn]
  | true => [.arg]

def outerSite (i : Bool) : Addr := originalU ++ [.body] ++ uInBody i
def innerSite (j : Bool) : Addr := originalX ++ [.body] ++ xInBody j

theorem sourceUseOrder :
    usesOf openSource originalU = [outerSite false, outerSite true] ∧
    usesOf openSource originalX = [innerSite false, innerSite true] ∧
    usesOf openSource originalY = [originalZ ++ [.body]] := by decide

theorem sourceShells :
    subtermAt openSource originalY = some wTerm ∧
    subtermAt openSource originalZ = some zTerm ∧
    binderAt openSource (originalZ ++ [.body]) = some originalY := by decide

/-- Develop only the chosen redex in W and the outer substitution. The applications
that may become redexes when these copies meet their contexts stay in the result. -/
private def developedW : Term := .lam (xBody.instantiate zTerm)
def developed : Term := outerBody.instantiate developedW

theorem developInnerThenOuter : openSource.Reduces developed :=
  .step (.arg (.body (.contract xBody zTerm))) (.step (.contract _ _) (.refl _))

/-- The same source observation can be reached by first duplicating W and then
contracting its two distinct residual redexes underneath the copied y binders. -/
theorem developOuterThenInner : openSource.Reduces developed := by
  apply Term.Reduces.step (Term.Beta.contract outerBody wTerm)
  apply Term.Reduces.step (Term.Beta.body (Term.Beta.fn (Term.Beta.fn
    (Term.Beta.body (Term.Beta.contract xBody zTerm)))))
  exact .step (.body (.arg (.body (.contract xBody zTerm)))) (.refl _)

/-- Substitution places the argument's root at the replaced use in the contractum.
The relative body addresses below are the same ones used to locate the original
u and x uses above. -/
def copyY (i : Bool) : Addr := uInBody i
def copyZ (i j : Bool) : Addr := copyY i ++ [.body] ++ xInBody j
def openOccurrence (i j : Bool) : Addr := copyZ i j ++ [.body]

theorem residualShells (i j : Bool) :
    subtermAt developed (copyY i) = some developedW ∧
    subtermAt developed (copyZ i j) = some zTerm ∧
    subtermAt developed (openOccurrence i j) = some (.var 1) := by
  cases i <;> cases j <;> decide

/-- The lookup crosses z, then resolves index 1 at the particular outer copy y. -/
theorem openLexical (i j : Bool) :
    binderAt developed (openOccurrence i j) = some (copyY i) := by
  cases i <;> cases j <;> decide

theorem openMatches (i j k : Bool) :
    binderAt developed (openOccurrence i j) = some (copyY k) ↔ i = k := by
  cases i <;> cases j <;> cases k <;> decide

theorem developedUseOrder (i : Bool) :
    usesOf developed (copyY i) = [openOccurrence i false, openOccurrence i true] := by
  cases i <;> decide

end S8S10.PortOrigin.Source
