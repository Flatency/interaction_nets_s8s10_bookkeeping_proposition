import S8S10.PropagatedSocket

namespace S8S10.PortOrigin.OperandFocus

open Source (Addr)
open PropagatedSocket (Socket Birth birth copies history socket)

/-- The choice of arm affects only the branch carried by a front. Both
    branches have the same moving and object principals and object socket. -/
private theorem birth_branch {id : Nat} (hit : birth f id tag b = some h) (other : Bool) :
    ∃ k, birth f id tag other = some {h with branch := k} := by
  unfold birth at hit ⊢
  obtain ⟨rhs,rule,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨left,aux,bs⟩,layout,eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  exact ⟨bs.get other,by simp only [rule,Option.bind_eq_bind,Option.bind_some,ok,layout]; rfl⟩

private theorem other_copies {id : Nat} (hit : copies forks fs id tag b = some uses) (other : Bool) :
    ∃ zs, copies forks fs id tag other = some zs := by
  induction fs generalizing id tag b uses other with
  | nil =>
    simp only [copies] at hit ⊢
    obtain ⟨_,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨d,fork,_⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨GroupedRequestMachine.absoluteUses d other,by rw [ok]; simp [fork]⟩
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · simp only [copies,if_pos old] at hit ⊢
      obtain ⟨_,ok,tail⟩ := Option.bind_eq_some_iff.mp hit
      simpa only [ok,Option.bind_eq_bind,Option.bind_some] using ih tail other
    · simp only [copies,if_neg old] at hit ⊢
      obtain ⟨h,born,tail⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨k,opposite⟩ := birth_branch born other
      simpa only [opposite,Option.bind_eq_bind,Option.bind_some] using ih tail k

private theorem other_history {id : Nat} (hit : history loc forks fs id tag b = some s) (other : Bool) :
    ∃ uses, history loc forks fs id tag other = some ⟨s.focus,uses⟩ := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · simp only [history,if_pos old] at hit ⊢
      obtain ⟨_,ok,tail⟩ := Option.bind_eq_some_iff.mp hit
      simpa only [ok,Option.bind_eq_bind,Option.bind_some] using ih tail
    · simp only [history,if_neg old] at hit ⊢
      obtain ⟨h,born,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨focus,atFocus,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨xs,copied,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨k,opposite⟩ := birth_branch born other
      obtain ⟨ys,found⟩ := other_copies copied k
      exact ⟨ys,by simp only [opposite,Option.bind_eq_bind,Option.bind_some,atFocus,found]; rfl⟩

/-- On a given principal, resolving one arm suffices to resolve the other
    arm's focus. Its use list is reconstructed independently. -/
theorem socket_focus {id : Nat} (hit : (socket r id tag b).map Socket.focus = some objects) (other : Bool) :
    (socket r id tag other).map Socket.focus = some objects := by
  obtain ⟨s,read,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨t,input,hit⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨uses,found⟩ := other_history hit other
  simp only [socket,input,Option.bind_eq_bind,Option.bind_some,found,Option.map_some]

theorem focus_eq (r : RefState) (id : Nat) (tag : Tag) (b other : Bool) :
    (socket r id tag b).map Socket.focus = (socket r id tag other).map Socket.focus := by
  cases first : (socket r id tag b).map Socket.focus with
  | some objects => exact (socket_focus first other).symm
  | none =>
    cases second : (socket r id tag other).map Socket.focus with
    | none => rfl
    | some objects => exact (Option.noConfusion (first.symm.trans (socket_focus second b)))

end S8S10.PortOrigin.OperandFocus
