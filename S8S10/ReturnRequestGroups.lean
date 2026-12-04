import S8S10.AffineReturnPorts

namespace S8S10.PortOrigin.ReturnRequestGroups

open FrozenSocketOrigins (Origin ordered locate)
open GroupedRequestOrigins (Request)
open SocketCausality (Tree groups)

/-- On a front slot the two decoders traverse the same native route.
    It determines the parent request and the order of its two arms. -/
private theorem front_request
    (layout : PropagatedSocket.frontLayout a slot = some (left,aux,bs))
    (born : FrozenSocketOrigins.birth a slot pos neg = some orig)
    (req : orig.request = some q) :
    ∃ old, (if left then pos else neg).request = some old ∧ q = ordered old bs := by
  unfold PropagatedSocket.frontLayout at layout
  dsimp only at layout
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp layout
  obtain ⟨rhs,patch,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨route,routed,h⟩ := Option.bind_eq_some_iff.mp h
  cases route with
  | copy => contradiction
  | front k order =>
    cases h
    unfold FrozenSocketOrigins.birth at born
    dsimp only at born
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp born
    obtain ⟨old,read,h⟩ := Option.bind_eq_some_iff.mp h
    refine ⟨old,read,?_⟩
    split at h <;> try contradiction
    obtain ⟨rhs',patch',h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj (patch.symm.trans patch')
    obtain ⟨route',routed',h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj (routed.symm.trans routed')
    cases h
    exact (Option.some.inj req).symm

/-- A request returned by the frozen producer has exactly the original
    addresses reported on this arm by the independent causal traversal. -/
theorem request_groups_source (found : locate g tree = some orig)
    (req : orig.request = some q) (read : groups g tree b = some uses) :
    q.uses.get b = uses ∧ ∃ p, q.owner = .source p := by
  induction tree generalizing orig q b with
  | input obj =>
    obtain ⟨⟨id,tag⟩,_,h⟩ := Option.bind_eq_some_iff.mp found
    cases obj with
    | application | lambda =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      contradiction
    | fork owner cut =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨fork,original,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨xs,hx,h'⟩ := Option.bind_eq_some_iff.mp original
      obtain ⟨ys,hy,h'⟩ := Option.bind_eq_some_iff.mp h'
      cases h'
      cases h
      cases req
      refine ⟨?_,_,rfl⟩
      cases b
      · exact Option.some.inj (hx.symm.trans read)
      · exact Option.some.inj (hy.symm.trans read)
  | output a slot pos neg ih ij =>
    obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨r,hr,born⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨left,aux,bs⟩,layout,earlier⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨old,reqOld,rfl⟩ := front_request layout born req
    have inherit : (ordered old bs).uses.get b = old.uses.get (bs.get b) := by cases b <;> rfl
    rw [inherit]
    cases left
    · exact ij hr reqOld earlier
    · exact ih hl reqOld earlier

theorem request_groups (found : locate g tree = some orig)
    (req : orig.request = some q) (read : groups g tree b = some uses) :
    q.uses.get b = uses :=
  (request_groups_source found req read).1

/-- Adding the owner's copy history to each use preserves the ordered
    list of source addresses, including multiplicity. -/
theorem reqMarks_sites (read : FrozenSocketOrigins.reqMarks q = some r) (b : Bool) :
    AffineReturnPorts.sites r b = q.uses.get b := by
  unfold FrozenSocketOrigins.reqMarks at read
  split at read <;> try contradiction
  cases read
  cases b <;> simp [AffineReturnPorts.sites,Branches.get,List.map_map,Function.comp_def]

/-- A successful causal group starts at an input fork. The marked
    request therefore has the original caller and no caller copy steps. -/
theorem caller_copies (found : locate g tree = some orig) (req : orig.request = some q)
    (grouped : groups g tree b = some uses) (marked : FrozenSocketOrigins.reqMarks q = some r) :
    r.caller.copies = [] := by
  obtain ⟨p,owner⟩ := (request_groups_source found req grouped).2
  simp [FrozenSocketOrigins.reqMarks,owner,GroupedRequestOrigins.History.marks] at marked
  cases marked
  rfl

/-- A successful tree socket exposes the selected causal group verbatim. -/
theorem socket_groups (read : SocketCausality.socket g tree b = some pin) :
    groups g tree b = some pin.uses := by
  cases tree with
  | input => contradiction
  | output a slot pos neg =>
    obtain ⟨⟨left,aux,bs⟩,_,h⟩ := Option.bind_eq_some_iff.mp read
    dsimp only at h
    split at h <;> try contradiction
    obtain ⟨focus,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨uses,grouped,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact grouped

theorem socket_uses (found : locate g tree = some orig) (req : orig.request = some q)
    (read : SocketCausality.socket g tree b = some pin) : pin.uses = q.uses.get b :=
  (request_groups found req (socket_groups read)).symm

end S8S10.PortOrigin.ReturnRequestGroups
