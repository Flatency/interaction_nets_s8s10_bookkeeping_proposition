import S8S10.RepeatedLocalHistory

namespace S8S10.PortOrigin.DynamicBinderPorts

open Source (Addr)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)

theorem under (h : subtree s p = some b) (q : Addr) :
    markAt s (p ++ q) = markAt b q := by
  induction p generalizing s with
  | nil => obtain rfl : s = b := by simpa [subtree] using h
           rfl
  | cons dir p ih => cases s <;> cases dir <;> first | exact ih h | cases h

end S8S10.PortOrigin.DynamicBinderPorts
