# Concrete certificate for the checked public priority classes

`NativeKeyedPublicPriorityCertificate.Cert` carries one actual
public trace and its exterior-or-ready proof. The empty trace is
certified. A finite certified trace has the existing ordinary endpoint
conversion theorem, without assuming a particular scheduling policy.

Three checked append lemmas match the class-specific preservation
interface of `OriginalD0CheckedProgress.preserves_of_classes`:
ordinary-readable current β, actual producer decode for non-front
LAM-copy, and all routine cells outside β/LAM-copy/fan-pair.
They work for any original-style public reader, and consume its actual
`Fires` witness. No report permission is waived.

This is an adapter for the priority proof, not a claim that a
class is always available. In particular residual nonempty macro
progress remains open. The new Lean source was checked with 4.24.0
on a 285-source import closure, with six transitive axiom checks.
Legacy aggregate and full-library verification are not claimed.
