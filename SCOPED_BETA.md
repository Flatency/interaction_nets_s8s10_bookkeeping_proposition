# Shared beta with scoped operand witnesses

For each selected variable use in the old finite body, the semantic
certificate reads the old APP argument at the **actual arriving stack**
and in the lexical scope `locals ++ Γ`. It must yield the original
argument renamed by `locals.length`, and its physical itinerary must
avoid the retired pair. Each cut can use its own finite fuel. The
installation proof transports that old read along the real binder/argument
splice; it does not assume the successor graph reads.

The former exact-itinerary proof remains a sufficient provider.
A non-cut return through APP.result is ruled out by a separate size
test: all successful reads of the body at the reentry stack have size
strictly below the encountered subterm. An independent old body read
with size at least the original body is enough for a contradiction.
Both checks refer to old paths.

`NativeKeyedScopedBeta.root_develop` visits the selected **outermost**
APP occurrences of the actual finite old root read, then derives the
exact counted source development and the installed keyed read.
`NativeKeyedScopedPublicBeta.certificate` connects this result to an
original public firing and extends the semantic root certificate.

The compiled copied-operand regression uses direct old reads at all
four actual substitution sites, with no compatibility or successor-read
premise. It retains the two logical contractions of one physical beta.
A separate seven-node, well-formed local regression changes the fan
itinerary to a different retained identity copy and derives the beta
result even though the old compatibility test fails. That second
fixture uses a supplied key and stack, not compiled public provenance.
Neither regression proves that arbitrary mixed histories supply scoped
witnesses, or closes task ②.

Audit manifest: `profiles/scoped-beta.json`.
