# Public halt after a shared β under a retained binder

The fixture is the closed all-APP term
`λh.(λx.(h x) x)(λz.(λu.λw.u) z)`. Unlike substituting a
closed operand, contracting the inner redex requires substituting the
variable bound by `z` under the retained binder `w`. The graph first
contracts the outer β, copies `z`, and then contracts one shared inner
β. The ordinary result is `λh.h (λz.λw.z) (λz.λw.z)`.

`AffineScopePhysical` records the actual compiled route and its only
pairing: ANN at positive 14 / negative 19 after both lambda copies.
`AffineScopePublic.sparse_diagonal` constructs the four cells by
contracting the inner source redex **before** the outer source β. This
is a source script for the report, not a claim that the physical
sequence contracts those redexes in that order. Every local cut report on this contact gives an inconclusive table
(`AffineScopePublic.local_no_choice`).
`AffineScopePublic.no_raw_cross` excludes every occupied off-diagonal
cell from the full raw report union, including partial reports.
The ordinary endpoint theorem uses the unchanged public rules and
physical `NoActivePair`, not the constant oracle used to name frames.

`AffineScopePublic.ordinary_clause` proves the ordinary clause on this
one source and placement, with `covered = false`. `all_schedules`
gives exactly 18 steps and the same bare terminal graph for every
maximal public schedule. It does not identify retained histories or
prove the universal ordinary clause.

Run the original standalone D₀ profile with
`--target S8S10.AffineScopePublic`, pinned Lean 4.24.0 and pinned
Lamping. This is a standalone profile, not a full aggregate build.
