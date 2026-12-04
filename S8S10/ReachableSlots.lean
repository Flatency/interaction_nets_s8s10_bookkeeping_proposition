import S8S10.DeclaredContraction
import S8S10.FanNativeLayout

namespace S8S10.ReachableSlots

open ContractWire FanNativeWires

/-- Every incident node endpoint uses a slot in its resident tag. -/
def Declared (g : Net Tag) : Prop :=
  ∀ {i s}, Endpoint.port i s ∈ ends g.wires → ∃ t, (i,t) ∈ g.nodes ∧ s ≤ t.aux.length

theorem of_wf (wf : g.WellFormed nativeSignature boundary) : Declared g :=
  (Regular.of_wellFormed wf).declared

private def Slot (g : Net Tag) : Endpoint → Prop
  | .port i k => ∃ t, (i,t) ∈ g.nodes ∧ k ≤ t.aux.length
  | .pin _ => True

private theorem incident (h : Declared g) (w : Wire) (hw : w ∈ g.wires)
    (e : Endpoint) (he : e ∈ [w.1,w.2]) : Slot g e := by
  cases e with
  | pin => trivial
  | port => exact h (List.mem_flatMap.mpr ⟨w,hw,he⟩)

theorem contraction (input : Declared g) (patch : Declared rhs) :
    Declared (contract nativeSignature g i j a b rhs) := by
  let h := contract nativeSignature g i j a b rhs
  let ok : Joint → Prop
    | .outer e => Slot h e
    | .socket _ => True
  have old (e : Endpoint) (valid : Slot g e) {x} (eq : oldEnd i j a.aux.length e = some x) : ok x := by
    cases e with
    | pin => cases eq; trivial
    | port n k =>
      obtain ⟨t,node,bound⟩ := valid
      by_cases hi : n = i
      · subst n
        cases k <;> simp [oldEnd] at eq <;> subst_vars; trivial
      · by_cases hj : n = j
        · subst n
          cases k <;> simp [oldEnd,hi] at eq <;> subst_vars; trivial
        · simp [oldEnd,hi,hj] at eq
          subst x
          exact ⟨t,contract_retains_node node hi hj,bound⟩
  have born (e : Endpoint) (valid : Slot rhs e) : ok (newEnd g.nextId e) := by
    cases e with
    | pin => trivial
    | port n k =>
      obtain ⟨t,node,bound⟩ := valid
      exact ⟨t,List.mem_append_right _ (List.mem_map.mpr ⟨(n,t),node,rfl⟩),bound⟩
  have each := RepresentativeFire.contract_endpoints nativeSignature g rhs i j a b (Slot h) ok
    (fun _ v => v) (fun w hw e he _ eq => old e (incident input w hw e he) eq)
    (fun w hw e he => born e (incident patch w hw e he))
  intro n k mem
  obtain ⟨w,hw,listed⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,q⟩ := each w hw
  change Slot h (.port n k)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with he | he
  · simpa only [he] using p
  · simpa only [he] using q

theorem fire (step : RefFire o r f u) (input : Declared r.net) : Declared u.net := by
  cases step with
  | fire _ patch => exact contraction input (of_wf (nativeRhs_valid _ _ _ _ patch))

theorem prefixRun (run : Schedule.Steps (RefStep o) k s t) (input : Declared s.net) : Declared t.net := by
  induction run with
  | nil => exact input
  | cons edge _ ih =>
    obtain ⟨_,step⟩ := edge
    exact ih (fire step input)

end S8S10.ReachableSlots
