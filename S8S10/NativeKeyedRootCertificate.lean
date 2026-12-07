import S8S10.NativeKeyedPublicPriorityCertificate

/-! A state certificate, rather than a requirement to have checked every
intermediate edge. Existing checked edges still extend it. A macro can
establish its final observation by a separate semantic argument. -/
namespace S8S10.PortOrigin.NativeKeyedRootCertificate

open Schedule (Trace Steps)
open SourceTableSemantics (Reader Fires)
open NativeCommReachableRoot (Reads)
open NativeKeyedPublicExteriorEndpoint (ReadyOrExterior)

abbrev emptyContext : FanContext.Context (Option LampingReadbackConstruction.ForkKey) :=
  fun _ => []

def Cert (t : Term) (r : RefState) : Prop :=
  ∃ count u, Steps Term.Beta count t u ∧ Reads r emptyContext u

theorem initial (A : Placement) (closed : t.Closed) : Cert t (refInit A t) :=
  ⟨0,t,.nil,NativeKeyedAdminEndpoint.initial A closed⟩

theorem read_sound (cert : Cert t r) (ordinary : ReadsRoot r.net v) :
    Quot.mk Term.Beta t = Quot.mk Term.Beta v := by
  obtain ⟨_,_,path,⟨_,read⟩⟩ := cert
  exact NativeKeyedAdminEndpoint.quotient (NativeKeyedAdminEndpoint.endpoint path read ordinary)

/-- Compose a finite source development with just its final keyed observation.
No claim is made about intermediate net states or intermediate read success. -/
theorem extend
    (cert : Cert t r)
    (finish : ∀ u, Reads r emptyContext u →
      ∃ count v, Steps Term.Beta count u v ∧ Reads s emptyContext v) : Cert t s := by
  obtain ⟨k,u,path,old⟩ := cert
  obtain ⟨n,v,tail,last⟩ := finish u old
  exact ⟨k+n,v,NativeKeyedBetaFrontier.steps_append path tail,last⟩

theorem of_checks (closed : t.Closed)
    (run : Trace (Fires R t) fs (refInit A t) s)
    (check : NativeKeyedPublicExteriorEndpoint.Checks run) : Cert t s :=
  extend (initial A closed) (fun _ old =>
    NativeKeyedPublicExteriorEndpoint.trace closed .nil run check old)

theorem step (closed : t.Closed)
    (pre : Trace (Fires R t) hs (refInit A t) r) (edge : Fires R t r f s)
    (ready : ReadyOrExterior r f) (cert : Cert t r) : Cert t s :=
  extend cert (fun _ old => NativeKeyedPublicExteriorEndpoint.step closed pre edge ready old)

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

theorem ordinary_beta (closed : t.Closed) (cert : Cert t r)
    (pre : Trace (Fires R t) hs (refInit A t) r) (edge : Fires R t r f s)
    (pos : f.action.positive = .lam) (neg : f.action.negative = .app)
    (ordinary : ∃ fuel u, DemandTransparentRead.readAt r.net fuel [] (.pin 0) = some u) :
    Cert t s := by
  have action := known_action edge pos neg (by decide)
  obtain ⟨fuel,u,hit⟩ := ordinary
  exact step closed pre edge (.inl (NativeKeyedPublicOrdinaryBeta.ready closed pre edge action hit)) cert

theorem nonfront_copy (closed : t.Closed) (cert : Cert t r)
    (pre : Trace (Fires R t) hs (refInit A t) r) (edge : Fires R t r f s)
    (pos : f.action.positive = .lam) (neg : f.action.negative = .dupNeg)
    (nonfront : NativeKeyedPublicPriorityCertificate.Nonfront r f.negativeId) :
    Cert t s := by
  have action := known_action edge pos neg (by decide)
  exact step closed pre edge
    (.inl (NativeKeyedPublicNonfrontCopy.ready closed pre edge action (.inl nonfront))) cert

theorem routine (closed : t.Closed) (cert : Cert t r)
    (pre : Trace (Fires R t) hs (refInit A t) r) (edge : Fires R t r f s)
    (notBeta : ¬ (f.action.positive = .lam ∧ f.action.negative = .app))
    (notCopy : ¬ (f.action.positive = .lam ∧ f.action.negative = .dupNeg))
    (notFan : ¬ (f.action.positive = .dupPos ∧ f.action.negative = .dupNeg)) : Cert t s := by
  apply step closed pre edge _ cert
  left
  exact ⟨fun h => (notBeta ⟨congrArg Action.positive h,congrArg Action.negative h⟩).elim,
    fun h => (notCopy ⟨congrArg Action.positive h,congrArg Action.negative h⟩).elim,
    fun p n => (notFan ⟨p,n⟩).elim⟩

end S8S10.PortOrigin.NativeKeyedRootCertificate
