# Obligation ②: reuse the given physical halt for local permissions

`OriginalD0HaltResidual.public_extension` uses the given original public
trace and its physical no-active endpoint to lift any finite extension under
the fixed original complete-key policy into the original `Fires` relation.
The extension must start from an actual public prefix. The intermediate
frames and final state are unchanged.

The new `NativeResidual` interface separates two obligations:

1. Exhibit a nonempty actual extension under the fixed reference policy.
2. Extend the semantic certificate once the same labelled extension is
   known to be public.

`residual_progress` supplies the public extension from the existing halt
witness. It does not choose ANN or COMM freely, assert report totality for
inputs without a physical halt, or establish semantic progress by itself.
`ordinary_sound` keeps the remaining semantic premise explicit and reuses
the original ordinary endpoint and β quotient.

Focused check: use `scripts/verify_d0.py --target S8S10.OriginalD0HaltResidual`
with pinned Lean 4.24.0 and the package library. The standalone profile does
not check the full legacy aggregate.
