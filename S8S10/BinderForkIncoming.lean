import S8S10.BinderUsePartition

namespace S8S10.Compiler.BinderForkIncoming

open BinderUsePartition (Tree)
variable {id : Nat}

inductive Below : Tree α → Tree α → Prop where
  | here : Below t t
  | left : Below u l → Below u (.fork n l r)
  | right : Below u r → Below u (.fork n l r)

def branch (l r : Tree α) (side : Bool) := if side then r else l

theorem found (hit : Tree.find id t = some (a,b)) : Below (.fork id a b) t := by
  induction t with
  | erase | leaf => cases hit
  | fork n l r hl hr =>
    by_cases eq : n = id
    · subst n; simp [Tree.find] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact .here
    · simp only [Tree.find,if_neg eq] at hit
      cases h : l.find id with
      | none => exact .right (hr (by simpa [h] using hit))
      | some p =>
        obtain rfl : p = (a,b) := by simpa [h] using hit
        exact .left (hl h)

theorem nodes (sub : Below a t) (h : k ∈ a.nodes) : k ∈ t.nodes := by
  induction sub with
  | here => exact h
  | left _ ih | right _ ih => simp [Tree.nodes,ih]

theorem node (sub : Below (.fork id a b) t) : (id,Tag.dupNeg) ∈ t.nodes :=
  nodes sub (by simp [Tree.nodes])

private theorem fresh {t : Tree α} (h : (id,Tag.dupNeg) ∉ t.nodes) : t.find id = none := by
  cases e : t.find id with
  | none => rfl
  | some p => exact False.elim (h (node (found (show t.find id = some (p.1,p.2) from e))))

theorem lookup (nd : t.nodes.Nodup) (sub : Below (.fork id a b) t) : t.find id = some (a,b) := by
  generalize eq : Tree.fork id a b = u at sub
  induction sub with
  | here => subst_vars; simp [Tree.find]
  | @left l n r h ih =>
    subst_vars
    obtain ⟨old,_,last⟩ := List.nodup_append.mp nd
    obtain ⟨_,left_,_⟩ := List.nodup_append.mp old
    have different : n ≠ id := fun same => last _ (List.mem_append_right _ (node h)) _ (List.mem_singleton_self _) (by rw [same])
    simp [Tree.find,different,ih left_]
  | @right r n l h ih =>
    subst_vars
    obtain ⟨old,_,last⟩ := List.nodup_append.mp nd
    obtain ⟨right_,_,apart⟩ := List.nodup_append.mp old
    have different : n ≠ id := fun same => last _ (List.mem_append_left _ (node h)) _ (List.mem_singleton_self _) (by rw [same])
    have miss := fresh (t := l) (fun mem => apart _ (node h) _ mem rfl)
    simp [Tree.find,different,miss,ih right_]

/-- Every compiler fork receives its principal wire from the root socket
    or from the selected auxiliary of its actual enclosing fork. -/
theorem incoming {a b t : Tree α} (sub : Below (.fork id a b) t) (socket : α → Endpoint) (src : Endpoint) :
    (t = .fork id a b ∧ (src,.port id 0) ∈ t.wires socket src) ∨
    ∃ pid pl pr side, Below (.fork pid pl pr) t ∧ branch pl pr side = .fork id a b ∧
      (.port pid (if side then 2 else 1),.port id 0) ∈ t.wires socket src := by
  generalize eq : Tree.fork id a b = u at sub
  induction sub generalizing src with
  | here => subst_vars; exact .inl ⟨rfl,by simp [Tree.wires]⟩
  | @left l n r h ih =>
    subst_vars
    rcases ih (.port n 1) with ⟨left_,w⟩ | ⟨pid,pl,pr,j,p,arm,w⟩
    · exact .inr ⟨n,l,r,false,.here,left_,by simp [Tree.wires,w]⟩
    · exact .inr ⟨pid,pl,pr,j,.left p,arm,by simp [Tree.wires,w]⟩
  | @right r n l h ih =>
    subst_vars
    rcases ih (.port n 2) with ⟨right_,w⟩ | ⟨pid,pl,pr,j,p,arm,w⟩
    · exact .inr ⟨n,l,r,true,.here,right_,by simp [Tree.wires,w]⟩
    · exact .inr ⟨pid,pl,pr,j,.right p,arm,by simp [Tree.wires,w]⟩

end S8S10.Compiler.BinderForkIncoming
