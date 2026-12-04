import S8S10.PropagatedSocket

namespace S8S10.PortOrigin.LexicalWireMarks

open Source (Addr subtermAt binderAt)
open Development (Marked)
open RepeatedSource (markAt)

private theorem at_mark (s : Marked) (atPath : subtermAt s.erase path = some t) : (markAt s path).isSome = true := by
  induction path generalizing s with
  | nil => cases s <;> rfl
  | cons b p ih => cases s <;> cases b <;> first | exact ih _ atPath | cases atPath

private theorem descend (h : subtermAt src here = some t) (h' : subtermAt t [b] = some u) :
    subtermAt src (here ++ [b]) = some u := by
  induction here generalizing src with
  | nil => have eq : src = t := by simpa [subtermAt] using h
           exact eq ▸ h'
  | cons d p ih => cases src <;> cases d <;> first | exact ih h | cases h

/-- A successful de Bruijn lookup in a marked term indexes two real
    marked nodes. The invariant retains all binder addresses on the stack. -/
theorem total (top : Marked) (h : binderAt top.erase v = some l) :
    (markAt top v).isSome = true ∧ (markAt top l).isSome = true := by
  change (markAt top (([] : Addr) ++ v)).isSome = true ∧ _
  unfold binderAt at h
  generalize ea : top.erase = part at h
  have atHere : subtermAt top.erase ([] : Addr) = some part := by simp [subtermAt,ea]
  have envOk : ∀ a ∈ ([] : List Addr), (markAt top a).isSome = true := by simp
  generalize ep : ([] : Addr) = here at h atHere ⊢
  generalize ee : ([] : List Addr) = env at h envOk
  clear ea ep ee
  induction v generalizing part here env with
  | nil =>
    cases part with
    | var k =>
      change env[k]? = some l at h
      exact ⟨by simpa using at_mark top atHere,envOk _ (List.mem_of_getElem? h)⟩
    | lam | app => contradiction
  | cons b v ih =>
    cases part <;> cases b <;> try contradiction
    case lam.body body =>
      have valid (a : Addr) (mem : a ∈ here :: env) : (markAt top a).isSome = true := by
        rcases List.mem_cons.mp mem with rfl | old
        · exact at_mark top atHere
        · exact envOk a old
      simpa [List.append_assoc] using
        ih body (here ++ [Branch.body]) (descend (b := Branch.body) atHere (by simp [subtermAt])) (here :: env) h valid
    case app.fn f a =>
      simpa [List.append_assoc] using
        ih f (here ++ [Branch.fn]) (descend (b := Branch.fn) atHere (by simp [subtermAt])) env h envOk
    case app.arg f a =>
      simpa [List.append_assoc] using
        ih a (here ++ [Branch.arg]) (descend (b := Branch.arg) atHere (by simp [subtermAt])) env h envOk

end S8S10.PortOrigin.LexicalWireMarks
