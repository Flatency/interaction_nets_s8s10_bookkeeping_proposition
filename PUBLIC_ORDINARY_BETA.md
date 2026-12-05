# Ordinary-readable public β prestates

`NativeKeyedPublicOrdinaryBeta.ready` derives the existing public
`Ready` at any actual compiled LAM × APP firing with a successful old
demand-transparent root read. The entire earlier public prefix is
arbitrary: it may contain λ copies, fan choices, erasure and states with
no ordinary read. Only the current prestate must read. The result needs
no source-read oracle, local operand obligation, or post-read premise.

`step` embeds the old ordinary result into the keyed reader and obtains
an actual new keyed result linked by counted source β steps. This does
not claim the new net is ordinarily readable, nor that all prestates
requiring β are ordinarily readable.

Pinned Lean 4.24.0: exact 272-source closure, seven fresh checks and two
focused transitive axioms; no projection or import remapping for this
target. The aggregate and full build are not claimed.
