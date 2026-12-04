import S8S10.NativeCommOrigin
import S8S10.CommInstalledPorts

namespace S8S10.PortOrigin.CommCopiedBinding

open Development (Mark Marked)
open Source (Addr binderAt)
open RepeatedSource (markAt)
open Lineage (Input Label Request history inserted)
open CommInstalledPorts (comm)

/-- The actual's marking operation used by marked substitution at a use.
    This is a local source copy, not a claim of compiled reachability. -/
def copy (use : Mark) (s : Marked) := s.push (use.copies ++ [use.origin])

/-- This copy operation is exactly what the existing source substitution
    installs at a variable whose image is the given actual. -/
theorem copy_subst (use : Mark) (s : Marked) (σ : Nat → Development.Image)
    (image : σ k = .actual s) : (.var use k : Marked).subst σ = copy use s := by
  simp [Marked.subst,image,copy]

private theorem erase_push (tags : List Addr) (s : Marked) : (s.push tags).erase = s.erase := by
  induction s <;> simp_all [Marked.push,Marked.erase]

theorem copy_erase (use : Mark) (s : Marked) : (copy use s).erase = s.erase := erase_push _ _

/-- The native inserted mark and the source substitution copy agree at
    every address, including missing addresses. -/
theorem copy_mark (use : Mark) (s : Marked) (p : Addr) :
    markAt (copy use s) p = (markAt s p).map (inserted use) := by
  induction s generalizing p with
  | var m index => cases p with
    | nil =>
      change some (⟨m.origin,(use.copies ++ [use.origin]) ++ m.copies⟩ : Mark) = some (inserted use m)
      simp [inserted,List.append_assoc]
    | cons d p => cases d <;> rfl
  | lam m b ih => cases p with
    | nil =>
      change some (⟨m.origin,(use.copies ++ [use.origin]) ++ m.copies⟩ : Mark) = some (inserted use m)
      simp [inserted,List.append_assoc]
    | cons d p => cases d <;> first | rfl | exact ih p
  | app m l r il ir => cases p with
    | nil =>
      change some (⟨m.origin,(use.copies ++ [use.origin]) ++ m.copies⟩ : Mark) = some (inserted use m)
      simp [inserted,List.append_assoc]
    | cons d p => cases d <;> first | rfl | exact il p | exact ir p

/-- Track one fixed lexical wire, with both endpoints given by their actual
    marked source addresses. The endpoints receive the same copy context. -/
theorem copy_binding (use : Mark) (vx : markAt s v = some x) (ab : markAt s a = some b)
    (bound : binderAt s.erase v = some a) :
    markAt (copy use s) v = some (inserted use x) ∧
    markAt (copy use s) a = some (inserted use b) ∧
    binderAt (copy use s).erase v = some a := by
  exact ⟨by rw [copy_mark,vx]; rfl,by rw [copy_mark,ab]; rfl,by rw [copy_erase]; exact bound⟩

/-- Copy the request's binder as the native negative row does. Ordered use
    addresses stay fixed, while their shared binder history is extended. -/
def requestCopy (use : Mark) (q : Request) : Request := {q with binder := inserted use q.binder}

theorem requestCopy_branch (use : Mark) (q : Request) (j : Bool) :
    (requestCopy use q).branch j = inserted use (q.branch j) := rfl

/-- Two real COMM steps consume first a named fork and then its allocated
    negative row. The second row label is derived from those steps; it is
    not a supplied final-label or semantic-preservation hypothesis. -/
theorem two_rows {I : Input} (first : RefFire o₁ r f m) (firstComm : f.action = comm)
    (second : RefFire o₂ m h u) (secondComm : h.action = comm)
    (feeds : h.negativeId = f.before.nextId + i.toNat)
    (left : ((history I r.past).lookup f.positiveId).bind Label.request = some q)
    (fork : (history I r.past).lookup f.negativeId = some (.fork orig))
    (next : ((history I m.past).lookup h.positiveId).bind Label.request = some other) (k : Bool) :
    (history I u.past).lookup (h.before.nextId + k.toNat) =
      some (.fork (requestCopy (other.branch k) (requestCopy (q.branch i) orig))) := by
  have row : (history I m.past).lookup h.negativeId = some (.fork (requestCopy (q.branch i) orig)) := by
    rw [feeds]
    exact (NativeCommOrigin.offspring first firstComm left fork i).1
  exact (NativeCommOrigin.offspring second secondComm next row k).1

/-- At the actual second row, the request's variable mark and binder mark
    are the marks of the same lexical wire after the two source copies.
    Input semantics is required only for the initial pair; the final pair,
    its native allocation, and the physical internal wire are conclusions.
    This local result does not assert that these source copies form a legal
    whole-term reduction or that PortHistoryMeaning decodes every contact. -/
theorem two_rows_binding {I : Input} (first : RefFire o₁ r f m) (firstComm : f.action = comm)
    (second : RefFire o₂ m h u) (secondComm : h.action = comm)
    (feeds : h.negativeId = f.before.nextId + i.toNat)
    (left : ((history I r.past).lookup f.positiveId).bind Label.request = some q)
    (fork : (history I r.past).lookup f.negativeId = some (.fork orig))
    (next : ((history I m.past).lookup h.positiveId).bind Label.request = some other)
    (vx : markAt s v = some (orig.branch j)) (ab : markAt s a = some orig.binder)
    (bound : binderAt s.erase v = some a) (k : Bool) :
    let final := requestCopy (other.branch k) (requestCopy (q.branch i) orig)
    let copied := copy (other.branch k) (copy (q.branch i) s)
    (history I u.past).lookup (h.before.nextId + k.toNat) = some (.fork final) ∧
    markAt copied v = some (final.branch j) ∧ markAt copied a = some final.binder ∧
    binderAt copied.erase v = some a ∧
    u.net.nodes.lookup (h.before.nextId + k.toNat) = some .dupNeg ∧
    u.net.HasWire (.port (h.before.nextId + k.toNat) (1 + j.toNat))
      (.port (h.before.nextId + (2 + j.toNat)) (1 + k.toNat)) := by
  dsimp only
  obtain ⟨vx₁,ab₁,bound₁⟩ := copy_binding (q.branch i) vx ab bound
  obtain ⟨vx₂,ab₂,bound₂⟩ := copy_binding (other.branch k) vx₁ ab₁ bound₁
  refine ⟨two_rows first firstComm second secondComm feeds left fork next k,?_,?_,bound₂,
    (CommInstalledPorts.installed_slots second secondComm k j).1,
    CommInstalledPorts.installed_wire second secondComm k j⟩
  · simpa only [requestCopy_branch] using vx₂
  · exact ab₂

end S8S10.PortOrigin.CommCopiedBinding
