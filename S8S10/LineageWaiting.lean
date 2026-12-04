import S8S10.PortOriginLineage
import S8S10.Persistence

namespace S8S10.PortOrigin.Lineage

/-- No auxiliary history annotation names a cell absent from the physical net. -/
def Supported (I : Input) (r : RefState) : Prop :=
  ∀ k label, (k,label) ∈ history I r.past → ∃ tag, (k,tag) ∈ r.net.nodes

theorem actual_patch (a b : Tag) (d : Bool) :
    nativeRhs ((actionOf a b d).pairing.getD false) a b = nativeRhs d a b := by
  by_cases fan : a = .dupPos ∧ b = .dupNeg
  · obtain ⟨rfl,rfl⟩ := fan
    rfl
  · cases d <;> simp [actionOf, fan, oracle_irrelevant_off_fans a b fan]

theorem supported_initial (I : Input) : Supported I ⟨I.net, []⟩ := by
  intro k lab h
  obtain ⟨⟨_,tag⟩, mem, hit⟩ := List.mem_filterMap.mp h
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  exact ⟨tag,mem⟩

theorem supported_step (s : Supported I r) (step : RefFire o r f u) : Supported I u := by
  cases step with
  | @fire i j a b rhs active patch =>
    intro k lab h
    let f := frameOf o r i j a b
    have rule : nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative =
        some rhs := (actual_patch a b _).trans patch
    change (k,lab) ∈ transport (history I r.past) f at h
    rw [transport, rule, List.mem_append] at h
    rcases h with born | older
    · obtain ⟨⟨z,tag⟩, mem, hit⟩ := List.mem_filterMap.mp born
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      exact ⟨tag, List.mem_append_right _ (List.mem_map.mpr ⟨(z,tag),mem,rfl⟩)⟩
    · obtain ⟨mem,keep⟩ := List.mem_filter.mp older
      obtain ⟨tag,old⟩ := s k lab mem
      change (k != i && k != j) = true at keep
      simp at keep
      exact ⟨tag, contract_retains_node old keep.1 keep.2⟩

private theorem supported_steps (pre : Schedule.Steps (RefStep o) k r u) :
    Supported I r → Supported I u := by
  induction pre with
  | nil => exact id
  | cons step _ ih => exact fun s => ih (supported_step s step.choose_spec)

theorem supported_reachable (pre : Schedule.Steps (RefStep o) k ⟨I.net, []⟩ r) :
    Supported I r := supported_steps pre (supported_initial I)

private theorem lookup_filter_key (xs : List (Nat × α)) (keep : Nat → Bool) (hk : keep k = true) :
    (xs.filter fun p => keep p.1).lookup k = xs.lookup k := by
  induction xs with
  | nil => rfl
  | cons h tail ih =>
    obtain ⟨n,v⟩ := h
    by_cases eq : k = n
    · subst n; simp [hk]
    · have cmp : (k == n) = false := beq_eq_false_iff_ne.mpr eq
      cases pred : keep n <;> simp [pred, List.lookup_cons, cmp, ih]

private theorem born_away (book : Labels) (f : Frame) (rhs : Net Tag)
    (h : (k,tag) ∈ f.before.nodes) : (bornLabels book f rhs).lookup k = none := by
  apply List.lookup_eq_none_iff.mpr
  intro _ mem
  obtain ⟨⟨z,_⟩, _, hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact bne_iff_ne.mpr (f.before.fresh_disjoint h z)

theorem history_after_other (step : RefFire o r f u) (mem : (k,tag) ∈ r.net.nodes)
    (hp : k ≠ f.positiveId) (hn : k ≠ f.negativeId) :
    (history I u.past).lookup k = (history I r.past).lookup k := by
  cases step with
  | @fire i j a b rhs _ patch =>
    let f := frameOf o r i j a b
    have away := born_away (history I r.past) f rhs mem
    change (transport (history I r.past) f).lookup k = _
    have eq : nativeRhs (f.action.pairing.getD false) f.action.positive f.action.negative =
        some rhs := (actual_patch a b _).trans patch
    rw [transport, eq, List.lookup_append, away]
    exact lookup_filter_key _ (fun n => n != i && n != j) (by simpa using And.intro hp hn)

private theorem tag_after_other (step : RefFire o r f u) (mem : (k,tag) ∈ r.net.nodes)
    (hp : k ≠ f.positiveId) (hn : k ≠ f.negativeId) :
    u.net.nodes.lookup k = r.net.nodes.lookup k := by
  cases step with
  | @fire i j a b rhs _ _ =>
    change ((r.net.nodes.filter (fun p => p.1 != i && p.1 != j)) ++
      (rhs.nodes.map (fun p => (r.net.nextId + p.1, p.2)))).lookup k = _
    have fresh : (rhs.nodes.map (fun p => (r.net.nextId + p.1, p.2))).lookup k = none := by
      apply List.lookup_eq_none_iff.mpr
      intro _ elt
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp elt
      exact bne_iff_ne.mpr (r.net.fresh_disjoint mem z.1)
    rw [List.lookup_append, fresh, lookup_filter_key _ (fun n => n != i && n != j)
      (by simpa using And.intro hp hn)]
    simp

theorem atPort_after_other (step : RefFire o r f u) (mem : (k,tag) ∈ r.net.nodes)
    (hp : k ≠ f.positiveId) (hn : k ≠ f.negativeId) (branch : Bool) :
    atPort I ⟨u⟩ k branch = atPort I ⟨r⟩ k branch := by
  simp only [atPort, history_after_other step mem hp hn, tag_after_other step mem hp hn]

theorem answer_after_other (step : RefFire o r f u) (p n : Nat)
    (hp : (p,.dupPos) ∈ r.net.nodes) (hn : (n,.dupNeg) ∈ r.net.nodes)
    (apart : DisjointPair f.positiveId f.negativeId p n) :
    answer I u p n = answer I r p n := by
  simp only [answer, requestsAt, history_after_other step hp apart.1 apart.2.1,
    history_after_other step hn apart.2.2.1 apart.2.2.2]

/-- A finite delay may contain arbitrary native rules, including other fan
    decisions. Only consuming one of the two nominated cells is excluded. -/
def OtherStep (o : Oracle) (p n : Nat) (r u : RefState) : Prop :=
  ∃ f, RefFire o r f u ∧ DisjointPair f.positiveId f.negativeId p n

theorem waiting (steps : Schedule.Steps (OtherStep o p n) k r u)
    (active : ActiveAt nativeSignature r.net p n .dupPos .dupNeg) :
    ActiveAt nativeSignature u.net p n .dupPos .dupNeg ∧ answer I u p n = answer I r p n ∧
    ∀ b, atPort I ⟨u⟩ p b = atPort I ⟨r⟩ p b ∧ atPort I ⟨u⟩ n b = atPort I ⟨r⟩ n b := by
  induction steps with
  | nil => exact ⟨active,rfl,fun _ => ⟨rfl,rfl⟩⟩
  | cons edge _ ih =>
    obtain ⟨f,fire,apart⟩ := edge
    obtain ⟨final, ans, ports⟩ := ih (by
      cases fire with
      | @fire i j a b rhs _ _ =>
        exact active.after_disjoint (a := a) (b := b) (rhs := rhs) (i := i) (j := j) apart)
    have hp := active.2.1
    have hn := active.2.2.1
    exact ⟨final, ans.trans (answer_after_other fire p n hp hn apart), fun b =>
      ⟨(ports b).1.trans (atPort_after_other fire hp apart.1 apart.2.1 b),
       (ports b).2.trans (atPort_after_other fire hn apart.2.2.1 apart.2.2.2 b)⟩⟩

end S8S10.PortOrigin.Lineage
