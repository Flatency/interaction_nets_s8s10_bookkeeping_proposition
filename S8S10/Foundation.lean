import S8S10.Problem
import S8S10.PrefixCostCertificate
import S8S10.CommInstalledPorts
import S8S10.CommCopiedBinding

/-! # Scoped public foundations

A small public import for the native rule/compilation interfaces, conditional
prefix-cost certificate, and merged local COMM results. This module introduces
no declarations and does not discharge the assumptions of `ReferenceAdequate`,
`Refinement`, or `PrefixCost.Certificate`.

It intentionally does not import `S8S10.Checks`, the concrete first-meeting
certificates, or the broader history/Lamping research entry points. A successful
build validates this import closure only; it is not a full-library or complete
specification result. See `FOUNDATION.md` for scope, cold-build instructions,
limitations, and the unchanged default axiom-audit command.
-/
