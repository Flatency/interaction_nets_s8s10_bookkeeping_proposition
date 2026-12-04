import S8S10.SourceHistoryContext
import S8S10.LambdaConfluence

namespace S8S10.PortOrigin.SalikhmetovSource

open ReferenceExamples (dupTerm omega)

/-- The example in §4 of Salikhmetov's *Optimal Reduction without Oracle?*:
    D (λx. D (λy. y x)), where D = λx. x x. -/
def source : Term := .app dupTerm (.lam (.app dupTerm (.lam (.app (.var 0) (.var 1)))))

theorem closed : source.Closed := by simp [Term.Closed,source,dupTerm,Term.Scoped]

/-- Under the outer x binder, write B = λy. y x. The three contractions
    D B → B B → B x → x x turn the whole argument into D. -/
theorem reduces_to_omega : source.Reduces omega :=
  .step (.arg (.body (.contract _ _)))
    (.step (.arg (.body (.contract _ _)))
      (.step (.arg (.body (.contract _ _))) (.refl _)))

/-- Confluence forces any candidate normal form to join Ω. Every finite
    reduct of Ω is Ω again, while Ω still has its root redex. -/
theorem no_nf (v : Term) : ¬ source.NormalFormOf v := by
  rintro ⟨toV,normal⟩
  obtain ⟨w,fromV,fromOmega⟩ := toV.confluent reduces_to_omega
  obtain rfl := SourceHistoryContext.omega_reduces fromOmega
  cases fromV with
  | refl => contradiction
  | step edge _ => exact (Term.normal_iff_no_beta _).mp normal _ edge

end S8S10.PortOrigin.SalikhmetovSource
