import S8S10.PortOriginLineage

namespace S8S10.PortOrigin.Lineage.Square

private theorem lookup_present (nodes : List (Nat × Tag)) (base : Nat)
    (value : Nat → Option Label) (member : (k,t) ∈ nodes) (born : value k = some label) :
    (nodes.filterMap (fun (n,_) => (value n).map (fun l => (base+n,l)))).lookup (base+k) =
      some label := by
  induction nodes with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨j,tag⟩ := head
    by_cases eq : j = k
    · subst j
      simp [born]
    · have rest := (List.mem_cons.mp member).resolve_left (by simp [Ne.symm eq])
      have skip : (base+k == base+j) = false := by simp [Ne.symm eq]
      cases h : value j <;> simp [h, List.lookup_cons, skip, ih rest]

/-- The selected patch contributes a present label before any surviving entry
    is considered. This lookup requires only the actual fire and its local birth. -/
theorem birth_lookup_some (step : RefFire o r f u)
    (selected : nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative = some rhs)
    (member : (k,t) ∈ rhs.nodes) (born : newborn (history I r.past) f rhs k = some label) :
    (history I u.past).lookup (f.before.nextId+k) = some label := by
  have first := lookup_present rhs.nodes f.before.nextId (newborn (history I r.past) f rhs) member born
  cases step
  simp only [history, transport, selected, List.lookup_append, bornLabels, first, Option.some_or]

end S8S10.PortOrigin.Lineage.Square
