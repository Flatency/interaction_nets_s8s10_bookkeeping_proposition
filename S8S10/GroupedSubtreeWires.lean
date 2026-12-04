import S8S10.CopiedSubtreeWires

namespace S8S10.PortOrigin.GroupedSubtreeWires

open Source (Addr)
open CopiedSubtreeWires (Copy)
open PropagatedSocket (Socket wires)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open FiniteSourceHistory (Reach initial step)

/-- A lexical edge read from a port has an actual use parent. The
    other uses in that port can be discarded for this particular edge. -/
theorem mem_split (focus uses : List Addr) (w : PropagatedSocket.Wire) :
    w ∈ wires before after_ ⟨focus,uses⟩ ↔
      ∃ u ∈ uses, w ∈ wires before after_ ⟨focus,[u]⟩ := by
  obtain ⟨v,l⟩ := w
  constructor
  · intro mem
    obtain ⟨lex,pos,root,hr,below,u,hu,obj,ho,parents⟩ := PropagatedSocket.mem_wires.mp mem
    exact ⟨u,hu,PropagatedSocket.mem_wires.mpr
      ⟨lex,pos,root,hr,below,u,List.mem_singleton_self _,obj,ho,parents⟩⟩
  · rintro ⟨u,hu,mem⟩
    obtain ⟨lex,pos,root,hr,below,u',hu',obj,ho,parents⟩ := PropagatedSocket.mem_wires.mp mem
    obtain rfl : u' = u := List.mem_singleton.mp hu'
    exact PropagatedSocket.mem_wires.mpr ⟨lex,pos,root,hr,below,_,hu,obj,ho,parents⟩

/-- A group uses relative parameter occurrences and an argument-relative
    focus, both in the term immediately before the selected beta. -/
def socket (cut object : Addr) (uses : List Addr) : Socket :=
  ⟨[cut ++ .arg :: object],uses.map (fun u => cut ++ .fn :: .body :: u)⟩

theorem mem_socket (w : PropagatedSocket.Wire) :
    w ∈ wires before after_ (socket cut object xs) ↔
      ∃ u ∈ xs, w ∈ wires before after_ (socket cut object [u]) := by
  rw [socket,mem_split]
  constructor
  · rintro ⟨_,mem,wire⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    exact ⟨u,hu,wire⟩
  · rintro ⟨u,hu,wire⟩
    exact ⟨_,List.mem_map_of_mem hu,wire⟩

/-- The two ports may list different sets of uses and designate different
    subtrees. If each focus contains the same internal lexical edge, a wire
    common to the two ports exists exactly when their use sets overlap. -/
theorem occupied_iff (reachable : Reach (initial t) before) (fire : step before cut = some after_)
    (redex : subtree before cut = some (.app am (.lam lm body) arg))
    (xs ys : List Addr)
    (left : ∀ u ∈ xs, ∃ c : Copy body arg, c.use = u ∧ c.object = objL)
    (right : ∀ u ∈ ys, ∃ c : Copy body arg, c.use = u ∧ c.object = objR)
    (owned : CopiedSourceBinder.Owns arg.erase owner inside)
    (marked : markAt arg (owner ++ .body :: inside) = some mark)
    (belowL : objL <+: owner ++ .body :: inside) (belowR : objR <+: owner ++ .body :: inside) :
    (∃ w, w ∈ (wires before after_ (socket cut objL xs)).filter
      (wires before after_ (socket cut objR ys)).contains) ↔ ∃ u ∈ xs, u ∈ ys := by
  have single {u v} (hu : u ∈ xs) (hv : v ∈ ys) :
      (∃ w, w ∈ wires before after_ (socket cut objL [u]) ∧ w ∈ wires before after_ (socket cut objR [v])) ↔ u = v := by
    obtain ⟨a,au,ao⟩ := left u hu
    obtain ⟨b,bv,bo⟩ := right v hv
    have h := CopiedSubtreeWires.occupied_iff reachable fire redex a b owned marked
      (ao ▸ belowL) (bo ▸ belowR)
    simpa only [List.mem_filter,List.contains_iff_mem,Copy.socket,au,bv,ao,bo,socket,List.map_cons,List.map_nil] using h
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨wx,wy⟩ := List.mem_filter.mp hw
    obtain ⟨u,hu,wu⟩ := (mem_socket w).mp wx
    obtain ⟨v,hv,wv⟩ := (mem_socket w).mp (List.contains_iff_mem.mp wy)
    obtain rfl := (single hu hv).mp ⟨w,wu,wv⟩
    exact ⟨_,hu,hv⟩
  · rintro ⟨u,hu,hv⟩
    obtain ⟨w,wu,wv⟩ := (single hu hv).mpr rfl
    exact ⟨w,List.mem_filter.mpr ⟨(mem_socket w).mpr ⟨u,hu,wu⟩,
      List.contains_iff_mem.mpr ((mem_socket w).mpr ⟨u,hv,wv⟩)⟩⟩

end S8S10.PortOrigin.GroupedSubtreeWires
