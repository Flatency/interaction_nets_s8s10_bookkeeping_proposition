import S8S10.LampingBindingLoss
import S8S10.LampingNamedBindings

namespace S8S10.PortOrigin.LampingContactBindingLoss

open Lamping
open LampingBindingLoss
open LampingProjection (encode)
open LampingReferencePaths (SourceView)
open LampingContactReadings (Table)

/-- The physical observation keeps unresolved cells distinct from resolved empty
    cells. Selection still requires that the entire four-port table be resolved. -/
def Selects {B : Type} [Graph.FiniteNames B] (g : AG.ActualNet B) (root : B)
    (u : Term) (frames : List (LampingBindingLoss.Frame B)) (xs : Table) (d : Bool) : Prop :=
  (∀ i j, (xs i j).isSome = true) ∧ ∀ c, PreservesBinding
    (fun i j => ∃ ws, xs i j = some ws ∧ Recorded root ws g (checkpoint u) frames) c ↔ c = d

private theorem checkpoint_closed {t : Term} (ct : t.Closed)
    {g : AG.ActualNet (AG.Boundary (encode t))} (reach : AG.GraphReachable (AG.ActualNet.initial (encode t)) g)
    (matched : AG.Matches g.net (.inl ()) (encode u)) : u.Closed := by
  obtain ⟨_,tr⟩ := reach
  have ct' := (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨_,red,_,m⟩ := AG.initial_trace_soundness _ ct' _ _ tr
  exact (LampingProjection.index_scoped _ _).mp (m.unique matched ▸ red.scoped ct')

/-- Every compatible annotation of the very same physical continuation gives
    exactly the source choices. Row validity follows from either native port
    reconstruction. No wire is required to survive until the end. -/
theorem selects_iff {t : Term} (ct : t.Closed) (view : SourceView t r p n xs u)
    {g : AG.ActualNet (AG.Boundary (encode t))} (reach : AG.GraphReachable (AG.ActualNet.initial (encode t)) g)
    (matched : AG.Matches g.net (.inl ()) (encode u))
    {frames : List (LampingBindingLoss.Frame (AG.Boundary (encode t)))}
    (aligned : Aligned g (.inl ()) (checkpoint u) frames) (d : Bool) :
    Selects g (.inl ()) u frames xs d ↔ BindingChoice.select xs = some d := by
  have cu := checkpoint_closed ct reach matched
  have dom := reachable_domain ((LampingProjection.index_scoped _ _).mpr ct) reach
    (show AG.Matches g.net (.inl ()) (checkpoint u).erase by rwa [checkpoint_erase])
  have cell (i j : Bool) : (∃ ws, xs i j = some ws ∧ Recorded (.inl ()) ws g (checkpoint u) frames) ↔
      BindingChoice.binding xs i j := by
    cases h : xs i j with
    | none => simp [h,BindingChoice.binding]
    | some ws =>
      have read := recorded_iff aligned dom cu (fun _ _ mem => LampingNamedBindings.row_bound ct view h mem)
      simp [h,BindingChoice.binding,read]
  rw [BindingChoice.select_eq_some_iff]
  unfold Selects PreservesBinding
  simp only [cell]

/-- Once a native encounter supplies a source view, there exists a matching
    reachable Lamping graph from which *every* finite physical continuation
    yields a common observation for the four ports and both patches. -/
theorem from_view {t : Term} (ct : t.Closed) (view : SourceView t r p n xs u) :
    ∃ g : AG.ActualNet (AG.Boundary (encode t)),
      AG.GraphReachable (AG.ActualNet.initial (encode t)) g ∧ AG.Matches g.net (.inl ()) (encode u) ∧
      ∀ path, Legal g path → ∃ frames, moves frames = path ∧ Aligned g (.inl ()) (checkpoint u) frames ∧
        ∀ d, Selects g (.inl ()) u frames xs d ↔ BindingChoice.select xs = some d := by
  obtain ⟨g,reach,matched⟩ := LampingReferencePaths.reachable ct view
  refine ⟨g,reach,matched,fun path legal => ?_⟩
  have cu := checkpoint_closed ct reach matched
  have dom := reachable_domain ((LampingProjection.index_scoped _ _).mpr ct) reach
    (show AG.Matches g.net (.inl ()) (checkpoint u).erase by rwa [checkpoint_erase])
  obtain ⟨frames,same,aligned⟩ := annotate legal dom
    (show Lambda.Closed (checkpoint u).erase by rw [checkpoint_erase]; exact (LampingProjection.index_scoped _ _).mpr cu)
  exact ⟨frames,same,aligned,selects_iff ct view reach matched aligned⟩

end S8S10.PortOrigin.LampingContactBindingLoss
