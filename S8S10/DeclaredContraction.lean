import S8S10.RepresentativeFire

namespace S8S10.RepresentativeFire

open ContractWire

private def OnLinks (P : Joint → Prop) (ws : List Link) :=
  ∀ w ∈ ws, P w.1 ∧ P w.2

private theorem remote_ok {P : Joint → Prop} (ok : OnLinks P ws)
    (hit : e ∈ ws.filterMap (remote v)) : P e := by
  obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_filterMap.mp hit
  obtain ⟨ha,hb⟩ := ok _ mem
  unfold remote at eq
  split at eq
  · cases eq; exact hb
  · split at eq
    · cases eq; exact ha
    · contradiction

private theorem suppress_ok (ok : OnLinks P ws) (k : Nat) : OnLinks P (suppress k ws) := by
  have keep : OnLinks P (ws.filter (misses (.socket k))) :=
    fun w mem => ok w (List.mem_filter.mp mem).1
  simp only [suppress]
  split
  next u v eq =>
    intro w mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨remote_ok (v := .socket k) ok (by rw [eq]; simp),
        remote_ok (v := .socket k) ok (by rw [eq]; simp)⟩
    · exact keep _ tail
  next => exact keep

private theorem fold_ok (ks : List Nat) (ok : OnLinks P ws) :
    OnLinks P (ks.foldl (fun es k => suppress k es) ws) := by
  induction ks generalizing ws with
  | nil => exact ok
  | cons k ks ih => exact ih (suppress_ok ok k)

/-- Transport any endpoint predicate through the executable splicing pass.
    Sockets may be discarded or joined. The supplied endpoint claims are
    needed only for surviving frame endpoints and actual patch endpoints. -/
theorem contract_endpoints (sig : Signature α) (g rhs : Net α) (i j : Nat) (a b : α)
    (P : Endpoint → Prop) (ok : Joint → Prop)
    (outer : ∀ e, ok (.outer e) → P e)
    (old : ∀ w ∈ g.wires, ∀ e ∈ [w.1,w.2], ∀ x,
      oldEnd i j (sig.aux a).length e = some x → ok x)
    (born : ∀ w ∈ rhs.wires, ∀ e ∈ [w.1,w.2], ok (newEnd g.nextId e)) :
    ∀ w ∈ (contract sig g i j a b rhs).wires, P w.1 ∧ P w.2 := by
  let width := (sig.aux a).length
  have before : OnLinks ok ((g.wires.filterMap (both (oldEnd i j width))) ++
      rhs.wires.map (fun w => (newEnd g.nextId w.1,newEnd g.nextId w.2))) := by
    intro w mem
    rcases List.mem_append.mp mem with frame | patch
    · obtain ⟨e,listed,eq⟩ := List.mem_filterMap.mp frame
      obtain ⟨x,hx,tail⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨y,hy,last⟩ := Option.bind_eq_some_iff.mp tail
      cases last
      exact ⟨old e listed _ (by simp) _ hx,old e listed _ (by simp) _ hy⟩
    · obtain ⟨e,listed,rfl⟩ := List.mem_map.mp patch
      exact ⟨born e listed _ (by simp),born e listed _ (by simp)⟩
  intro w mem
  obtain ⟨⟨x,y⟩,live,atWire⟩ := List.mem_filterMap.mp mem
  have ends := fold_ok (List.range (width + (sig.aux b).length)) before _ live
  cases x <;> cases y <;> cases atWire
  exact ⟨outer _ ends.1,outer _ ends.2⟩

/-- Every surviving wire endpoint still has a node declaration. This only
    needs endpoint support on the input and patch; it also covers a discarded
    component and a patch consisting solely of boundary wires. -/
theorem contract_declared (sig : Signature α) (g rhs : Net α) (i j : Nat) (a b : α)
    (input : PortsDeclared g) (output : PortsDeclared rhs) :
    PortsDeclared (contract sig g i j a b rhs) := by
  let target := contract sig g i j a b rhs
  let ok : Joint → Prop
    | .socket _ => True
    | .outer e => Declares target e
  let width := (sig.aux a).length
  have old (e : Endpoint) (decl : Declares g e) {x} (atOld : oldEnd i j width e = some x) : ok x := by
    cases e with
    | pin => cases atOld; trivial
    | port n slot =>
      obtain ⟨tag,mem⟩ := decl
      by_cases hi : n = i
      · subst n; cases slot <;> simp [oldEnd] at atOld <;> subst_vars; trivial
      · by_cases hj : n = j
        · subst n; cases slot <;> simp [oldEnd,hi] at atOld <;> subst_vars; trivial
        · simp [oldEnd,hi,hj] at atOld
          subst x
          exact ⟨tag,contract_retains_node mem hi hj⟩
  have born (e : Endpoint) (decl : Declares rhs e) : ok (newEnd g.nextId e) := by
    cases e with
    | pin => trivial
    | port n slot =>
      obtain ⟨tag,mem⟩ := decl
      exact ⟨tag,List.mem_append_right _ (List.mem_map.mpr ⟨(n,tag),mem,rfl⟩)⟩
  apply contract_endpoints sig g rhs i j a b (Declares target) ok (fun _ h => h)
  · intro w listed e item x eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at item
    rcases item with rfl | rfl
    · exact old _ (input _ listed).1 eq
    · exact old _ (input _ listed).2 eq
  · intro w listed e item
    simp only [List.mem_cons,List.not_mem_nil,or_false] at item
    rcases item with rfl | rfl
    · exact born _ (output _ listed).1
    · exact born _ (output _ listed).2

end S8S10.RepresentativeFire
