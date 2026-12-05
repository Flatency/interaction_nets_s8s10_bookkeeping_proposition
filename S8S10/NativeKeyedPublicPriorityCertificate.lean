import S8S10.NativeKeyedPublicOrdinaryBeta
import S8S10.NativeKeyedPublicNonfrontCopy

namespace S8S10.PortOrigin.NativeKeyedPublicPriorityCertificate

open Schedule (Trace)
open SourceTableSemantics (Reader Fires)
open NativeKeyedPublicExteriorEndpoint (Checks ReadyOrExterior)
open NativeKeyedPublicEndpoint (Ready)
open NativeRetainedFanNames (record)
open LampingReadbackConstruction (fork)

/-- An actual public prefix arising from the stated compilation, with
one checked old-observation proof at each edge of this chosen history. -/
def Cert (R : Reader) (A : Placement) (t : Term) (fs : List Frame) (r : RefState) : Prop :=
  ∃ run : Trace (Fires R t) fs (refInit A t) r, Checks run

theorem nil : Cert R A t [] (refInit A t) := ⟨.nil,.nil⟩

theorem read_sound (closed : t.Closed) (cert : Cert R A t fs r) (ord : ReadsRoot r.net v) :
    Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  obtain ⟨run,check⟩ := cert
  exact NativeKeyedPublicExteriorEndpoint.compiled_conversion closed run check ord

private theorem append_check
    {run : Trace (Fires R t) fs r s} {tail : Trace (Fires R t) gs s u}
    (check : Checks run) (more : Checks tail) : Checks (run.append tail) := by
  induction check with
  | nil => exact more
  | cons ready _ ih => exact .cons (edge := by assumption) ready (ih more)

theorem append (cert : Cert R A t fs r) (edge : Fires R t r f s) (known : ReadyOrExterior r f) :
    Cert R A t (fs ++ [f]) s := by
  obtain ⟨run,proof⟩ := cert
  exact ⟨run.append (.cons edge .nil),append_check proof (.cons (edge := edge) known .nil)⟩

private theorem known_action (edge : Fires R t r f s)
    (a : f.action.positive = p) (b : f.action.negative = n)
    (nonfan : ¬ (p = .dupPos ∧ n = .dupNeg)) :
    f.action = actionOf p n false := by
  obtain ⟨_,native⟩ := edge.1
  cases native with
  | @fire i j pp nn rhs h rule =>
    obtain rfl := a
    obtain rfl := b
    cases pp <;> cases nn <;> simp_all [frameOf,actionOf]

/-- Actual decoder evidence for the negative request, not a property of
an arbitrary folded key supplied by a caller. -/
def Nonfront (r : RefState) (n : Nat) : Prop :=
  ∃ p q, record r n .dupNeg = some p ∧ fork p = some (q,false)

theorem preserve_ordinary_beta (closed : t.Closed) (cert : Cert R A t fs r)
    (edge : Fires R t r f s)
    (pos : f.action.positive = .lam) (neg : f.action.negative = .app)
    (ordinary : ∃ fuel v, DemandTransparentRead.readAt r.net fuel [] (.pin 0) = some v) :
    Cert R A t (fs ++ [f]) s := by
  have act := known_action edge pos neg (by decide)
  obtain ⟨fuel,v,hit⟩ := ordinary
  obtain ⟨run,checks⟩ := cert
  exact append ⟨run,checks⟩ edge (.inl (NativeKeyedPublicOrdinaryBeta.ready closed run edge act hit))

theorem preserve_nonfront_copy (closed : t.Closed) (cert : Cert R A t fs r)
    (edge : Fires R t r f s)
    (pos : f.action.positive = .lam) (neg : f.action.negative = .dupNeg)
    (nonfront : Nonfront r f.negativeId) :
    Cert R A t (fs ++ [f]) s := by
  have act := known_action edge pos neg (by decide)
  obtain ⟨run,checks⟩ := cert
  exact append ⟨run,checks⟩ edge (.inl (NativeKeyedPublicNonfrontCopy.ready closed run edge act (.inl nonfront)))

theorem preserve_routine (cert : Cert R A t fs r) (edge : Fires R t r f s)
    (notBeta : ¬ (f.action.positive = .lam ∧ f.action.negative = .app))
    (notCopy : ¬ (f.action.positive = .lam ∧ f.action.negative = .dupNeg))
    (notFan : ¬ (f.action.positive = .dupPos ∧ f.action.negative = .dupNeg)) :
    Cert R A t (fs ++ [f]) s := by
  apply append cert edge
  left
  exact ⟨fun h => (notBeta ⟨congrArg Action.positive h,congrArg Action.negative h⟩).elim,
    fun h => (notCopy ⟨congrArg Action.positive h,congrArg Action.negative h⟩).elim,
    fun p n => (notFan ⟨p,n⟩).elim⟩

end S8S10.PortOrigin.NativeKeyedPublicPriorityCertificate
