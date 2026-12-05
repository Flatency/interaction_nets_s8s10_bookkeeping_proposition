# Public trace to ordinary endpoint

This integrates the relevant proof layers of #19 (ordinary endpoint and
actual beta/control/copy transport), #18 (actual public replay and fan
transport), and #23 (dynamic lambda-copy frames). Its statements consume
the original `SourceTableSemantics.Fires` directly. No user-facing
normalization, cost or completeness definition is changed.

For every closed source, placement and literal finite public trace,
`NativeKeyedPublicEndpoint.compiled_conversion` derives the original
ordinary endpoint equation

```lean
Quot.mk Term.Beta source = Quot.mk Term.Beta v
```

from three kinds of old-state readiness on that trace and the original
`ReadsRoot` endpoint. It does not need ordinary readability at any
intermediate point, a new endpoint construction, particular scheduling,
or a distinguished reader. It also does not require a halt, so it can
apply to a finite prefix whenever that prefix has an ordinary endpoint.

## Precisely what still needs proof

`Checks` tracks evidence on the **actual** public intermediate states,
not on another trace with matching frames. The dispatcher exhausts the
real positive/negative rule pairs; each whole-trace proof obligation is
now localized as follows:

| Case | Remaining input |
| --- | --- |
| non-direct λ×APP | a finite old keyed read of the same term with the existing residual-body certificate |
| λ×DUP− | a finite old keyed read of the same term with the dynamic lexical frame `Check` |
| DUP+×DUP− | the existing actual-key gate for the indicated publicly admitted ANN or COMM |
| all other physical rules | no semantic side condition |

These finite old certificates may use different fuel than a supplied
old read. No certificate assumes a new read or identifies the desired
source result with a target. Empty-stack and queried-owner theorems in
the beta layer give sufficient structural criteria for the first row.
Existing dynamic LAM results and report cases give concrete certificates
for the later rows. General derivation of all three from an arbitrary
public trace remains open. This is a sufficient reduction of obligation
②, not an equivalence or a proof of the universal obligation.

The regression gives both (1) an actual three-step trace for I I, with
unconditional readiness under every reader and the original ordinary
endpoint becoming visible after NFRC cancellation; and (2) the actual
front-copy example with repeated physical owners, unchanged through the
integrated public step for every reader. The latter is not asserted to be
a terminal or an ordinary endpoint observation.

## Verification

The two linked targets were verified with actual module imports and
unmodified Lean dependency source, using Lean 4.24.0. The integration
closure has 252 local modules, of which 50 focused modules were rebuilt
on source-matched dependency caches. No source slicing, import
remapping, default audit or whole-library build is claimed.

```sh
python3 scripts/verify.py modules S8S10.NativeKeyedPublicEndpoint S8S10.NativeKeyedPublicEndpointRegression --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
python3 scripts/verify.py audit --manifest scripts/axioms-keyed-public-endpoint.json --toolchain-bin /path/to/lean-4.24.0-linux/bin --timeout 120
```


## Public nonempty-operand diagnostic

`NativeKeyedPublicNonemptyOperand` connects an actual compiled
outer-beta / lambda-copy / non-direct-beta prefix to the original
public relation for every reader. No fan-pair report is consulted.
The exact operand is readable in both actual branch contexts, yet
fails from empty stacks at every fuel and environment. The integrated
public dispatcher still derives the post-read, and the instantiated
frontier theorem counts exactly two source contractions for that last
physical β. This delimits a sufficient proof strategy, not obligation
② itself. The client and six new scoped declaration checks passed.
