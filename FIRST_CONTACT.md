# First actual request contact in a LAM-copy path

This extends the `fa0e0e33` nested-frontier composition. It derives the old
prefix's inspected-wire support guard from an actual executable-reader path;
`Guarded` is no longer an input to first-request extraction.

`NativeEventsFirstContact.first_contact` factors a finite actual `Events`
path whose initial cursor is outside the pair and whose terminal point
contacts the pair. The prefix is `Guarded`; the suffix starts at the first
contact. Event words concatenate in traversal order, owner words in lexical
environment order. Each earlier inspected mate avoids both consumed owners.
The terminal point may itself be the first contact, with a reflexive suffix.
This is a first contact along the supplied path, not a global unique graph
entrance. Merely being source-reachable does not imply that a particular
successful read ever encounters the pair.

For a real well-formed LAM-copy, `NativeLamFirstContact.contact_cases` uses
unique mates and the old reader's actual slot rules to classify an exterior
non-stuck contact. It is either the old binder or a negative request
auxiliary. Principal entry is impossible because the two principals are
already each other's unique mate. `NativeLamRequestCut.first_request`
excludes the binder alternative using old reading success and an initial
environment that has not yet bound the copied lambda. Freshness at the cut
is derived from the guarded prefix, including abstractions reached through
transparent hops. `root_first_request` obtains initial exteriority and
freshness from a public pin and the empty lexical environment; source history
supplies well-formedness. Terminal contact remains an explicit old-graph fact.

The resulting `Cut` records the actual auxiliary branch, both word splits,
the old suffix, derived support guard and derived lexical freshness:

* `Cut.splice` constructs actual old and post-installer paths to the old body
  and the new negative body front. It requires no `Marked` premise. The old
  push/lambda block becomes a new lambda/push block on the actual retained
  request key, with equal complete contexts at the displayed body frontiers.
* `Cut.splice_marked` and `Cut.restored_head` additionally restore the request
  stack when the **cut prefix plus its request push** is `Marked`. They do
  not infer this condition from `Marked` on the original complete path.
* `Cut.enter_owner_positions` derives singleton index `[0]` for the newly
  entered old and allocated lambda owners. Initial environment residency is
  enough for allocated-owner freshness. These two singleton facts alone are
  not a general environment `Alignment`.
* `Cut.identity_read` reuses the existing complete identity-body alignment.
  With an actual body-to-own-binder wire and initial environment residency,
  the first request entry reads `lambda.0` in three old and four new layers.
  No index equality, target read, or freshness is assumed at that cut.

`NativeLamRequestCutWitness` instantiates extraction and the installer path
on the existing complex compiled example at LAM6 / request13. It also keeps
the previously proved complete-root transfer as a separate regression;
that complete-root theorem is not newly derived from the cut.

`NativeLamMarkedNotGuarded` uses the existing reachable delta-K example.
Its successful root-to-binder path enters owners `[6,9,6]` and has the actual
balanced word
`[idle,push false,idle,pop,idle,push true,idle,pop]`.
It is `Marked` for either selected bit, but is not `Guarded` against the
active LAM6 / request11 pair. Its first request prefix
`[idle,push false]` is not `Marked` for either bit. Thus source reachability,
success and whole-path balance cannot justify whole-path support avoidance
or prefix restoration. This is not a counterexample to copy semantics.

The remaining general obligation is transfer of the original post-contact
suffix with the correct dynamic lexical frames and request-stack effects.
This change proves neither unrestricted whole-root preservation nor that
all first-contact blocks restore their incoming stacks. No additional
public-report premise is introduced; real source histories and `RefFire`
retain their existing hypotheses. No heavy entry point, default audit,
previous source module or previous cache is changed.
