import S8S10.InputGraphMeetingSpec
import S8S10.FrozenRequestInhabited

namespace S8S10.PortOrigin.CopiedFanCoverage

open CommResidualPorts (entries cell candidates)
open BindingChoice (binding select)
open FrozenSocketOrigins (locate)
open GroupedRequestOrigins (Request)
open SourceReportSchedules (Selects)
open CopiedFanWindow (Window)
open CopiedFanReports (site)

private theorem factors (outer inner : Request) (i j : Bool) :
    binding (fun a b => some (cell outer inner a b)) i j ↔
      (outer.through i inner.owner).marks ≠ [] ∧ inner.uses.get j ≠ [] := by
  cases e : (outer.through i inner.owner).marks <;> cases d : inner.uses.get j <;>
    simp [binding,cell,entries,e,d]

/-- Before filtering by a source snapshot, a row contributes owner marks and a
    column contributes uses. Two occupied diagonal cells force the rectangle. -/
theorem rectangle (l : binding (candidates g p n) false false)
    (r : binding (candidates g p n) true true) : ∀ i j, binding (candidates g p n) i j := by
  cases ep : locate g p with
  | none => simp [binding,candidates,ep] at l
  | some o =>
    cases eq : o.request with
    | none => simp [binding,candidates,ep,eq] at l
    | some q =>
      cases en : locate g n with
      | none => simp [binding,candidates,ep,en] at l
      | some obj =>
        cases obj with
        | front _ _ _ => simp [binding,candidates,ep,en] at l
        | object val =>
          cases val with
          | node _ _ => simp [binding,candidates,ep,en] at l
          | splitter s =>
            have atCell : candidates g p n = fun a b => some (cell q s a b) := by
              funext a b; simp [candidates,ep,eq,en]
            rw [atCell] at l r ⊢
            have a := (factors ..).mp l
            have b := (factors ..).mp r
            intro i j
            apply (factors ..).mpr
            exact ⟨by cases i <;> first | exact a.1 | exact b.1,
              by cases j <;> first | exact a.2 | exact b.2⟩

/-- Checking both diagonal cells suffices for this candidate-table family.
    This does not authorize a patch without a source-history witness. -/
theorem candidate_iff : select (candidates g p n) = some d ↔
    d = false ∧ binding (candidates g p n) false false ∧ binding (candidates g p n) true true := by
  constructor
  · intro sel
    have law := (((BindingChoice.select_eq_some_iff ..).mp sel).2 d).mpr rfl
    have self (b : Bool) := (law b b).mp (by cases d <;> cases b <;> decide)
    have all := rectangle (self false) (self true)
    refine ⟨?_,self false,self true⟩
    cases d with
    | false => rfl
    | true => exact False.elim (by simpa [Patch.supports_ann] using (law false true).mpr (all false true))
  · rintro ⟨rfl,l,r⟩
    have all := rectangle l r
    apply BindingChoice.select_by_occupancy
    · intro i j
      cases e : candidates g p n i j with
      | none => have h := all i j; simp [binding,e] at h
      | some _ => rfl
    · exact fun i j => ⟨fun _ => Patch.supports_comm i j,fun _ => all i j⟩

/-- At a recognized native descendant the executable Lamping-input reader
    has exactly this coverage obligation. The same window must validate the
    parent column, including the off-diagonal bindings. -/
theorem selects_with_diagonal (A : Placement) (ct : t.Closed)
    (hit : site (compileRoot A t) k = some (par,side)) :
    let g := compileRoot A t
    Selects InputGraphMeetingSpec.computed t g k d ↔
      d = false ∧ (∃ xs s, Window t g par side xs s) ∧
        binding (candidates g k.1 k.2) false false ∧ binding (candidates g k.1 k.2) true true := by
  constructor
  · rintro ⟨xs,w,rd,sel⟩
    obtain ⟨⟨s,win⟩,rfl⟩ := (CopiedFanWindow.reports_iff A ct hit).mp ((InputGraphMeetingSpec.on_residual ct hit).mp rd)
    obtain ⟨bit,diag⟩ := candidate_iff.mp sel
    exact ⟨bit,⟨xs,s,win⟩,diag⟩
  · rintro ⟨rfl,⟨xs,s,win⟩,diag⟩
    exact ⟨xs,_,(InputGraphMeetingSpec.on_residual ct hit).mpr ((CopiedFanWindow.reports_iff A ct hit).mpr
      ⟨⟨s,win⟩,rfl⟩),candidate_iff.mpr ⟨rfl,diag⟩⟩

theorem populated (A : Placement) (ct : t.Closed)
    (hit : site (compileRoot A t) k = some (par,side)) (i j : Bool) :
    binding (candidates (compileRoot A t) k.1 k.2) i j := by
  obtain ⟨pos,⟨o,q,front,moving⟩,edge⟩ := CopiedFanReports.parsed hit
  obtain ⟨r,z,h⟩ := CopiedFanEdge.origin A ct edge
  have born := CommResidualPorts.positive front moving h.atParent side
  rw [← pos] at born
  have fact := FrozenRequestInhabited.branches (Readback.graphInput_compile A ct) born rfl h.atChild i j
  have shape : candidates (compileRoot A t) k.1 k.2 = fun a b => some (cell q z a b) := by
    funext a b; simp [candidates,born,h.atChild,FrozenSocketOrigins.Origin.request]
  rw [shape]
  exact (factors ..).mpr fact

/-- Exactly one source-side existence obligation remains for this class:
    a finite legal expansion witnessing the bindings of the parent column. -/
theorem selects_iff (A : Placement) (ct : t.Closed)
    (hit : site (compileRoot A t) k = some (par,side)) :
    Selects InputGraphMeetingSpec.computed t (compileRoot A t) k d ↔
      d = false ∧ ∃ xs s, Window t (compileRoot A t) par side xs s := by
  apply (selects_with_diagonal (d := d) A ct hit).trans
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,populated A ct hit _ _,populated A ct hit _ _⟩⟩

/-- The finite witness only needs to be found at the start of such a
    chain. Every recognized descendant admits COMM and excludes ANN. -/
theorem along (A : Placement) (ct : t.Closed)
    (chain : CopiedFanWindow.Chain (compileRoot A t) root side k)
    (win : Window t (compileRoot A t) root side xs s) :
    Selects InputGraphMeetingSpec.computed t (compileRoot A t) k d ↔ d = false := by
  cases chain with
  | first hit =>
    exact (selects_iff A ct hit).trans ⟨And.left,fun h => ⟨h,_,_,win⟩⟩
  | next earlier hit =>
    have parent := (CopiedFanWindow.chain_window A ct earlier win).2
    exact (selects_iff A ct hit).trans ⟨And.left,fun h => ⟨h,_,_,parent _⟩⟩

end S8S10.PortOrigin.CopiedFanCoverage
