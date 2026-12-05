# A protected input request may move

The earlier protected-frontier condition disallowed all firings touching
the chosen input key. The new proof also admits a firing that consumes
its unique negative request and births at most one negative node in the
actual patch. Any old matching negative would be the removed request.
Thus every new matching negative is a newborn, and there cannot be
two. This argument does not require the newborn to keep the key; the
eventual selected copy still requires an actual matching request.

The original lambda-copy and positive-demand crossing of a negative
request both satisfy the patch bound. Frozen application copying does
not: the two actual negative nodes both inherit the same decoded
request key. This invalidates global per-key negative uniqueness, not
the correctness of LAPP. The real frozen-copy regression combines that
failure with the independently derived unchanged keyed root read.

The same outermost lexical syntax provider can now be used after a
mixed actual prefix that transports the protected request by these
changes, in addition to arbitrary steps disjoint from it. A genuine
old regression uses a lambda-copy that consumes the protected request
and proves the installed negative front is the unique matching
negative request. Its strict no-touch precondition is false.

This does not derive the selected local syntax certificates for
arbitrary histories or close obligation ②. Lean 4.24.0, two new original
Lean modules and eleven focused transitive axiom checks.
