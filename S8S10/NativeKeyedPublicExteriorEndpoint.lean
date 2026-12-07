import S8S10.NativePublicUninspectedRead
import S8S10.NativeKeyedPublicEndpoint

namespace S8S10.PortOrigin.NativeKeyedPublicExteriorEndpoint

open Schedule (Trace Steps)
open SourceTableSemantics (Fires)
open NativeCommReachableRoot (Reads)
open NativeKeyedPublicEndpoint (Ready)
open NativePublicUninspectedRead (UninspectedRoot)

/-- Either the original observed rule certificate applies, or the
successful old rooted observation never inspects a retired owner.
The latter branch does not require a Gate, even for ANN or COMM. -/
def ReadyOrExterior (r : RefState) (f : Frame) : Prop :=
  Ready r f ∨ ∀ t, Reads r (fun _ => []) t → UninspectedRoot r f (fun _ => []) t

inductive Checks : {fs : List Frame} → {r s : RefState} → Trace (Fires R source) fs r s → Prop where
  | nil : Checks (.nil (s := r))
  | cons {edge : Fires R source r f u} {tail : Trace (Fires R source) fs u s}
      (ready : ReadyOrExterior r f) (rest : Checks tail) : Checks (.cons edge tail)

theorem step (closed : source.Closed)
    (pre : Trace (Fires R source) prior (refInit A source) r) (edge : Fires R source r f s)
    (choice : ReadyOrExterior r f) (old : Reads r (fun _ => []) t) :
    ∃ count u, Steps Term.Beta count t u ∧ Reads s (fun _ => []) u := by
  rcases choice with ready | ignores
  · exact NativeKeyedPublicEndpoint.step closed pre edge ready old
  · exact ⟨0,t,.nil,NativePublicUninspectedRead.public_root closed pre edge (ignores _ old)⟩

theorem trace (closed : source.Closed)
    (pre : Trace (Fires R source) prior (refInit A source) r)
    (run : Trace (Fires R source) fs r s) (proof : Checks run) (old : Reads r (fun _ => []) t) :
    ∃ n u, Steps Term.Beta n t u ∧ Reads s (fun _ => []) u := by
  induction proof generalizing prior t with
  | nil => exact ⟨0,t,.nil,old⟩
  | cons ready _ ih =>
    obtain ⟨n,v,earlier,mid⟩ := step closed pre (by assumption) ready old
    obtain ⟨k,w,later,last⟩ := ih (pre.append (.cons (by assumption) .nil)) mid
    exact ⟨n+k,w,NativeKeyedBetaFrontier.steps_append earlier later,last⟩

/-- The original ordinary endpoint conclusion on the enlarged proved
class. The original public relation and endpoint observer are unchanged. -/
theorem compiled_conversion (closed : source.Closed)
    (run : Trace (Fires R source) fs (refInit A source) s)
    (proof : Checks run) (ordinary : ReadsRoot s.net v) :
    Quot.mk Term.Beta source = Quot.mk Term.Beta v := by
  obtain ⟨_,_,path,⟨_,read⟩⟩ := trace closed .nil run proof (NativeKeyedAdminEndpoint.initial A closed)
  exact NativeKeyedAdminEndpoint.quotient (NativeKeyedAdminEndpoint.endpoint path read ordinary)

end S8S10.PortOrigin.NativeKeyedPublicExteriorEndpoint
