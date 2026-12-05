# Observer-local request supply

These modules count and trace only the fan events on one actual finite
recursive reader path. They neither pool the two APP children nor count all
rewrite-history events. Source-report permissions are a separate obligation.

`NativeLamRootSupply.pop_available_iff` gives the exact criterion at a real
positive principal: the next pop is nonstuck if and only if

```
number of prior pops < initial request-stack length + number of prior pushes
```

The invariant is derived from actual `Events.effect`. For an empty initial
request stack and exactly one prior pop, `second_pop_iff` reduces this to at
least two prior pushes. `no_second_pop` gives a reusable single-supply class:
if the actual prefix contains at most one push and one completed pop, the
next positive principal is stuck. Other keys remain arbitrary.

Empty input alone does not force a new push *between* the two pops: two pushes
could already have occurred before the first pop. For an intermediate cut
whose request stack has been proved empty, the same theorem applies afresh to
its actual suffix. Preloaded stacks retain their explicit length contribution.

`NativeLamRootPushOrigin.pop_has_origin` strengthens counting. Given an actual
path from empty input and a nonstuck next pop, it derives the available bit,
an earlier physical negative-fan auxiliary with that exact bit and key, and
the actual path split at that inspection. The suffix after that surviving
push is `Balanced` as a conclusion. It cannot consume the surviving bit and
is the identity on every older stack. There is no assumed final head, target
read, complete Tree/Check, or post-installation read in this interface.

This identifies the supplying physical front on the observed path. It does
not identify its producer-history event as a particular copied lexical
frame, distinguish a newly nested request from a return, or establish loan
LIFO. The existing `NativeAppLamAncestry` remains the stronger geometric
source for the specific APP-argument / ordinary-lambda spine class; its
function child, binder excursions and path after the terminal return are
outside that ancestry theorem's scope.

## Existing fixed overlap regression

`NativeLamOverlapObservers` uses the same closed compiled source and explicit
alternative COMM as the previous empty-root boundary. A complete outer branch
b is readable exactly when the original input request-stack head is b;
all older bits and other keys are arbitrary. The two actual root APP children
receive the same input context and require opposite heads. Therefore the
alternative post-COMM graph has no successful root read for any context or
fuel. Its old s5 graph still has the expected successful root for every context.

The matching-head branch is a genuine positive example, not a complete root
example. This does not establish that original public D0 permits that COMM;
it is not a public-rule or general LAM-copy counterexample.

## Check scope

Only four new modules and their independent consumer are checked under pinned
Lean 4.24.0 with warnings as errors. All 20 public theorems are audited for
existence and transitive axioms; the whitelist is `propext`, `Classical.choice`,
`Quot.sound`. The 232 existing dependencies are reused through read-only links
after exact source-blob/artifact-hash matching. No heavy entry, Lake target,
default audit or full library is rebuilt. No source terms are enumerated.
