import S8S10.NativeCommSingleCopy
import S8S10.NativeCommCopiedRepeated

/-! Non-vacuity at the EXISTING ten-step compiled prefix. The explicit oracle
is exactly NativeCommCopiedRepeated.oracle, not a public pairing-policy proof.
No new run, lambda enumeration, or readback equality is postulated. -/
namespace S8S10.PortOrigin.NativeCommSingleCopyRepeated
open NativeRetainedFanNames (record labelKey)
open LampingReadbackConstruction (fork ForkKey)
open NativeCommCopiedRepeated (after p q)
open NativeCommSingleCopy (HasRow)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def name : CompiledSiteNames.Name := .site [.arg,.body,.fn] (.fork [])

/-- Both actual installed negative rows are non-front single-layer copies.
Reachability is the already verified ten-step `NativeCommCopiedRepeated.reachable`. -/
theorem recovered_rows (row : Bool) :
    (record after (38 + row.toNat) .dupNeg).bind fork = some (.copy p row (.input name),false) := by
  cases row <;> decide +kernel

/-- On that real compiled prefix, neither row's key, nor ANY key containing a
copy of its original source along that row, can annotate a positive consumer.
The proof uses provenance, rather than inspecting or enumerating positive ids. -/
theorem no_positive_consumers (row : Bool)
    (positive : labelKey after pos .dupPos = some key) : ¬ HasRow name row key := by
  obtain ⟨tree,hit,decoded⟩ := Option.bind_eq_some_iff.mp (recovered_rows row)
  exact NativeCommSingleCopy.no_positive_row hit decoded positive

end S8S10.PortOrigin.NativeCommSingleCopyRepeated
