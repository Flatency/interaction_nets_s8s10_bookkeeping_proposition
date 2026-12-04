import S8S10.NativeFanWords
import S8S10.IdentityOperandReduction
import S8S10.IdentitySpineSeeds

namespace S8S10.IdentitySpineComposition

open Schedule (Trace)
open IdentitySpineDriver (spine)
open IdentityOperandTransport (FanFreeResult)
open OrdinaryPrefixFanWords (Edge Ordinary Admits Finishes FirstExposure)
open FixedReference (State)

def inner (A : Placement) : Placement := fun p => A (.arg :: p)

def operandPlacement : Nat → Placement → Placement
  | 0, A => A
  | k+1, A => operandPlacement k (inner A)

def headActions (A : Placement) : List Action :=
  if A [] then [actionOf .lam .app false] else [actionOf .lapp .nfrcNeg false,actionOf .lam .app false]

def actions : Nat → Placement → List Action
  | 0, _ => []
  | k+1, A => headActions A ++ actions k (inner A)

private theorem head_plain (A : Placement) : Ordinary (headActions A) := by
  cases bit : A [] <;> simp [Ordinary,headActions,bit,actionOf]

theorem ordinary (k : Nat) (A : Placement) : Ordinary (actions k A) := by
  induction k generalizing A with
  | zero => intro _ no; cases no
  | succ k ih => exact fun a mem => (List.mem_append.mp mem).elim (head_plain A a) (ih (inner A) a)

/-- Exactly one beta per wrapper, plus one demand rotation for each wrapper
    whose application was compiled frozen. Inner applications use their own
    placement rooted at the operand's address. -/
def rotations : Nat → Placement → Nat
  | 0, _ => 0
  | k+1, A => (if A [] then 0 else 1) + rotations k (inner A)

theorem length (k : Nat) (A : Placement) : (actions k A).length = k + rotations k A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    cases bit : A [] <;> simp [actions,rotations,headActions,bit,ih] <;> omega

theorem frozen (k : Nat) : operandPlacement k allLAPP = allLAPP ∧ (actions k allLAPP).length = 2*k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    refine ⟨ih.1,?_⟩
    rw [actions,List.length_append]
    change 2 + (actions k allLAPP).length = _
    rw [ih.2]; omega

def compiled (A : Placement) (t : Term) (ct : t.Closed) : State :=
  FixedReference.state (refInit A t) (compileRoot_wellFormed A t ct)

private theorem exposure (o : Oracle) (A : Placement) (ct : t.Closed) :
    ∃ fs u, Trace (RefFire o) fs (refInit A (IdentityBetaRead.source t)) u ∧
      fs.map Frame.action = headActions A ∧ graphOf u.net = graphOf (compileRoot (inner A) t) :=
  IdentityOperandReduction.expose o A ct

theorem peel (k : Nat) (A : Placement) (ct : t.Closed) :
    Trace Edge (actions k A) (compiled A (spine k t) (IdentitySpineDriver.closed ct k))
      (compiled (operandPlacement k A) t ct) := by
  induction k generalizing A with
  | zero => exact .nil
  | succ k ih =>
    let o := FixedReference.oracle false
    obtain ⟨fs,u,path,labels,graph⟩ := exposure o A (IdentitySpineDriver.closed ct k)
    have wf : FixedReference.WF (refInit A (IdentityBetaRead.source (spine k t))) :=
      compileRoot_wellFormed A _ (IdentityNormalDriver.source_closed (IdentitySpineDriver.closed ct k))
    have first := OrdinaryPrefixFanWords.project wf path
    have last : FixedReference.state u (FixedReference.wellFormed_trace wf path) =
        compiled (inner A) (spine k t) (IdentitySpineDriver.closed ct k) :=
      Subtype.ext graph
    rw [last,labels] at first
    exact first.append (ih (inner A))

/-- Exact equality of the sets of finite structural fan words, including
    when one or both inputs lack a source normal form. -/
theorem words (k : Nat) (A : Placement) (ct : t.Closed) :
    Admits (compiled A (spine k t) (IdentitySpineDriver.closed ct k)) bits ↔
      Admits (compiled (operandPlacement k A) t ct) bits :=
  OrdinaryPrefixFanWords.admits_iff (peel k A ct) (ordinary k A)

theorem first (k : Nat) (A : Placement) (ct : t.Closed) :
    FirstExposure (refInit A (spine k t)) ↔ FirstExposure (refInit (operandPlacement k A) t) :=
  (OrdinaryPrefixFanWords.first_iff (compileRoot_wellFormed A _ (IdentitySpineDriver.closed ct k)) true).trans
    ((words k A ct).trans (OrdinaryPrefixFanWords.first_iff (compileRoot_wellFormed _ t ct) true).symm)

theorem terminal (k : Nat) (A : Placement) (ct : t.Closed) :
    Finishes (compiled A (spine k t) (IdentitySpineDriver.closed ct k)) z n bits ↔
      ∃ m, n = k + rotations k A + m ∧ Finishes (compiled (operandPlacement k A) t ct) z m bits := by
  simpa only [length] using OrdinaryPrefixFanWords.finishes_iff (z := z) (n := n) (bits := bits) (peel k A ct) (ordinary k A)

/-- A fan-free terminating operand certificate lifts at exact cost. Its
    decoded term need not be syntactically normal as a premise of lifting. -/
theorem prepend (ct : t.Closed) (k : Nat) (A : Placement)
    (base : FanFreeResult (graphOf (compileRoot (operandPlacement k A) t)) v n) :
    FanFreeResult (graphOf (compileRoot A (spine k t))) v ((actions k A).length+n) := by
  induction k generalizing A with
  | zero => simpa [spine,actions] using base
  | succ k ih =>
    obtain ⟨fs,u,pre,labels,graph⟩ := exposure (FixedReference.oracle false) A (IdentitySpineDriver.closed ct k)
    have plain f (mem : f ∈ fs) : f.action.pairing = none :=
      head_plain A _ (labels ▸ List.mem_map_of_mem (f := Frame.action) mem)
    have result := (ih (inner A) base).prepend (compileRoot_wellFormed A _ (IdentitySpineDriver.closed ct (k+1))) pre plain graph
    have count : fs.length = (headActions A).length := by simpa using congrArg List.length labels
    simpa only [actions,List.length_append,count,Nat.add_assoc] using result

theorem reduces (k : Nat) (t : Term) : (spine k t).Reduces t := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact .step (.contract (.var 0) _) ih

theorem source_nf (k : Nat) : (spine k t).NormalFormOf v ↔ t.NormalFormOf v := by
  constructor
  · rintro ⟨path,norm⟩
    obtain ⟨z,fromT,fromV⟩ := (reduces k t).confluent path
    cases fromV with
    | refl => exact ⟨fromT,norm⟩
    | step e _ => exact ((Term.normal_iff_no_beta _).mp norm _ e).elim
  · rintro ⟨path,norm⟩
    exact ⟨(reduces k t).trans path,norm⟩

end S8S10.IdentitySpineComposition
