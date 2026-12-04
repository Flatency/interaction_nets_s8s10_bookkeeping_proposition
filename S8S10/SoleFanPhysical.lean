import S8S10.SoleFanAncestry
import S8S10.SourceForkRequests
import S8S10.GroupedReferenceProjection

namespace S8S10.PortOrigin.SoleFanPhysical

open GroupedRequestMachine (Node Record erase decorate init seed)
open GroupedRequestOrigins (Label Request Route route spread localNewborn)
open GroupedReferenceProjection (Framed)
open SoleFanAncestry (ancestor Fan separate)

def recordKey (p : Record) : Option GroupedStackOrder.Key :=
  (p.bind Label.request).map (fun q => (q.owner,q.cut))

private def front : Route → Bool
  | .front _ _ => true
  | .copy _ => false

private def fanBirth (a b : Tag) (rhs : Net Tag) (s : Nat) : Bool :=
  let left := a == .dupPos
  a != .eraPos && b != .eraNeg && (left || b == .dupNeg) &&
    (route rhs left (if left then b else a) s).any front

set_option maxRecDepth 8192 in
private theorem table (a b : Tag) (bit : Bool) :
    (nativeRhs bit a b).all fun rhs => rhs.nodes.all fun (slot,t) =>
      a == .dupPos && b == .dupNeg || !(t == .dupPos || t == .dupNeg) || fanBirth a b rhs slot := by
  cases a <;> cases b <;> cases bit <;> decide +kernel

private theorem spread_key (ok : (route rhs left obj slot).any front)
    (r data : Record) :
    recordKey ((r.bind Label.request).bind (fun q => spread rhs left obj q data slot)) = recordKey r := by
  obtain ⟨rte,hit,yes⟩ := (Option.any_eq_true _ _).mp ok
  cases rte with
  | copy => contradiction
  | front aux bs =>
    cases req : r.bind Label.request <;> simp [recordKey,spread,hit,req,Label.request]

/-- For a sole participating fan, every output fan is a front carrying
    the parent's key. The order of its two use lists can change. -/
theorem newborn_key (rule : nativeRhs bit a b = some rhs) (live : (slot,t) ∈ rhs.nodes)
    (fan : Fan t) (apart : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    (a = .dupPos ∨ b = .dupNeg) ∧
    recordKey (localNewborn a b p n rhs slot) = (if a = .dupPos then recordKey p else recordKey n) := by
  have ok := table a b bit
  rw [rule] at ok
  have h := List.all_eq_true.mp ok (slot,t) live
  have notBoth : (a == .dupPos && b == .dupNeg) = false := by
    cases ha : (a == .dupPos) <;> cases hb : (b == .dupNeg) <;> simp_all
  have isFan : (t == .dupPos || t == .dupNeg) = true := by simpa [Fan] using fan
  simp only [notBoth,isFan,Bool.not_true,Bool.false_or,fanBirth,Bool.and_eq_true,bne_iff_ne,
    Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨pa,nb⟩,either⟩,routed⟩ := h
  refine ⟨either,?_⟩
  by_cases pos : a = .dupPos
  · subst a
    simpa [localNewborn,nb] using (spread_key (by simpa using routed) p n (left := true) (obj := b))
  · obtain rfl := either.resolve_left pos
    have no := beq_eq_false_iff_ne.mpr pos
    simpa [localNewborn,pa,no,pos] using (spread_key (by simpa [no,pos] using routed) n p (left := false) (obj := a))

def Tracks (A : Placement) (t : Term) (past : List Frame) (g : Net Node) : Prop :=
  ∀ n tag r, (n,.core tag r) ∈ g.nodes → Fan tag →
    ∃ i q, ancestor past n = some i ∧ SourceForkRequests.lookup A t i = some q ∧
      recordKey r = some (.source q.owner,q.cut)

theorem initial (A : Placement) (t : Term) : Tracks A t [] (init A t) := by
  intro n tag r mem fan
  obtain ⟨⟨n',a⟩,live,eq⟩ := List.mem_map.mp mem
  cases eq
  rcases fan with rfl | rfl
  · exact False.elim (GroupedInitialFanDomain.compile_no_dupPos A t n live)
  · obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp ((SourceForkRequests.domain A t n).mpr live)
    exact ⟨n,q,rfl,found,by simp [recordKey,seed,SourceForkRequests.physical_request,found,
      Label.request,SourceForkRequests.toPhysical]⟩

private theorem transfer_patch (active : ActiveAt (cellSignature Record Empty) g i j (.core a p) (.core b n))
    (patch : nativeRhs bit a b = some rhs) (covered : Tracks A t past g)
    (apart : ¬ (a = .dupPos ∧ b = .dupNeg)) :
    Tracks A t (⟨erase g,i,j,actionOf a b bit⟩ :: past)
      (contract (cellSignature Record Empty) g i j (.core a p) (.core b n)
        (decorate rhs (fun slot _ => localNewborn a b p n rhs slot))) := by
  intro out tag r live fan
  change (out,.core tag r) ∈ g.nodes.filter _ ++ (rhs.nodes.map _).map _ at live
  rcases List.mem_append.mp live with kept | born
  · obtain ⟨mem,yes⟩ := List.mem_filter.mp kept
    change (out != i && out != j) = true at yes
    obtain ⟨ni,nj⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨orig,q,prior,hit,key⟩ := covered out tag r mem fan
    exact ⟨orig,q,by simpa [ancestor,GroupedReferenceProjection.erase_next,
      Net.lt_nextId_of_mem mem,bne_iff_ne.mp ni,bne_iff_ne.mp nj] using prior,hit,key⟩
  · rw [List.map_map] at born
    obtain ⟨⟨slot,tag'⟩,mem,eq⟩ := List.mem_map.mp born
    cases eq
    have fresh : ¬ g.nextId + slot < g.nextId := by omega
    obtain ⟨which,newKey⟩ := newborn_key (p := p) (n := n) patch mem fan apart
    by_cases pa : a = .dupPos
    · have nb : b ≠ .dupNeg := fun eq => apart ⟨pa,eq⟩
      obtain ⟨orig,q,prior,hit,key⟩ := covered i a p active.2.1 (.inl pa)
      exact ⟨orig,q,by simpa [ancestor,GroupedReferenceProjection.erase_next,fresh,actionOf,pa,nb] using prior,
        hit,by simpa [pa] using newKey.trans (by simpa [pa] using key)⟩
    · have nb := which.resolve_left pa
      obtain ⟨orig,q,prior,hit,key⟩ := covered j b n active.2.2.1 (.inr nb)
      exact ⟨orig,q,by simpa [ancestor,GroupedReferenceProjection.erase_next,fresh,actionOf,pa,nb] using prior,
        hit,by simpa [pa] using newKey.trans (by simpa [pa] using key)⟩

theorem transfer (edge : Framed g f h) (sep : f.action.pairing.isNone = true)
    (covered : Tracks A t past g) : Tracks A t (f::past) h := by
  cases edge with
  | @fire charge u action site live hit commit =>
    obtain ⟨i,j,pa,nb⟩ := site
    cases pa with
    | manager _ m => exact nomatch m
    | core a p =>
      cases nb with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨k,rule,eq⟩ := Option.bind_eq_some_iff.mp hit
        cases eq
        obtain ⟨bit,_,rest⟩ := Option.bind_eq_some_iff.mp rule
        obtain ⟨rhs,patch,eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        cases Option.some.inj commit
        apply transfer_patch live patch covered
        rintro ⟨rfl,rfl⟩
        contradiction

private theorem along (run : Schedule.Trace Framed fs g h)
    (single : separate fs = true) (covered : Tracks A t past g) : Tracks A t (fs.reverse ++ past) h := by
  induction run generalizing past with
  | nil => exact covered
  | cons step _ ih =>
    obtain ⟨now,rest⟩ := Bool.and_eq_true_iff.mp single
    simpa using ih rest (transfer step now covered)

theorem record_of_trace (run : Schedule.Trace Framed fs (init A t) g)
    (sep : separate fs.reverse = true) :
    Tracks A t fs.reverse g := by
  have single : separate fs = true := by simpa [separate] using sep
  simpa using along run single (initial A t)

private theorem lookup_mem {nodes : List (Nat × Node)} (ids : (nodes.map Prod.fst).Nodup)
    (live : (i,a) ∈ nodes) : nodes.lookup i = some a := by
  induction nodes with
  | nil => cases live
  | cons row ns ih =>
    obtain ⟨j,b⟩ := row
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ids
    rcases List.mem_cons.mp live with eq | mem
    · cases eq; simp
    · have inside : i ∈ ns.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) mem
      have ne : i ≠ j := fun eq => fresh (eq ▸ inside)
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih tail mem

theorem key_eq_record {r : Record} (ids : (g.nodes.map Prod.fst).Nodup)
    (live : (n,.core tag r) ∈ g.nodes) : GroupedStackOrder.keyAt g n = recordKey r := by
  have hit := lookup_mem ids live
  cases r with
  | none => simp [GroupedStackOrder.keyAt,recordKey,hit]
  | some l => cases l <;> simp [GroupedStackOrder.keyAt,recordKey,hit,Label.request]

/-- On a reached erased fan occurrence the root observer's actual physical
    lookup is precisely the key reconstructed from the initial fork. -/
theorem key_of_trace (closed : t.Closed) (run : Schedule.Trace Framed fs (init A t) g)
    (sep : separate fs.reverse = true) (mem : (n,tag) ∈ (erase g).nodes) (fan : Fan tag) :
    ∃ i q, ancestor fs.reverse n = some i ∧ SourceForkRequests.lookup A t i = some q ∧
      GroupedStackOrder.keyAt g n = some (.source q.owner,q.cut) := by
  have path := (GroupedReferenceProjection.trace_physical (GroupedReferenceProjection.frames_raw run)).steps
  let s : Live GroupedRequestMachine.implementation := ⟨graphOf g,A,t,_,closed,path⟩
  have ids := ReachableNodeIds.live_representative s (h := g) rfl
  obtain ⟨⟨j,cell⟩,live,eq⟩ := List.mem_map.mp mem
  cases cell with
  | manager _ m => exact nomatch m
  | core a r =>
    cases eq
    obtain ⟨i,q,origin,found,key⟩ := record_of_trace run sep _ _ r live fan
    exact ⟨i,q,origin,found,(key_eq_record ids live).trans key⟩

end S8S10.PortOrigin.SoleFanPhysical
