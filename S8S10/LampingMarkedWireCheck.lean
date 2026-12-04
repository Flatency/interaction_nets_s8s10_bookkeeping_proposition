import S8S10.LampingBindingProbe
import S8S10.LampingResidualCutReader

namespace S8S10.PortOrigin.LampingMarkedWireCheck

open Lamping Graph AG
open Source (Addr)
open Development (Marked Mark)
open FiniteSourceHistory (initial run)
open LampingProjection (encode)
open LampingBindingLoss (Recorded Aligned checkpoint Legal Move)
open LampingSourceTableReader (markedPair markings)
open SourceMarkWords (address? code)
open LampingContactReadings (Table)
open LampingResidualCutReader (combined)

abbrev Entry (xs : Bool → Bool → Option (List α)) (i j : Bool) (w : α) :=
  ∃ ws, xs i j = some ws ∧ w ∈ ws

/-- Recover the domain for checking continuations from the upstream finite
    replay itself. No normalizability or terminality hypothesis is needed. -/
theorem replay_domain {src dst : Lambda.Term} {past : Lambda.ParallelHistory src dst} (ct : Lambda.Closed src)
    {g : ActualNet (Boundary src)} (h : LampingProducerPorts.Replay past g) :
    GraphReachable (ActualNet.initial src) g ∧ Matches g.net (.inl ()) dst := by
  cases h with
  | @projected original _ _ _ _ _ _ tr _ =>
    obtain ⟨flow⟩ := encode_flowBalance original.erase 0
    obtain ⟨balance⟩ := encode_indexed_balance original.erase 0
    exact ⟨⟨_,tr.graph_trace⟩,(tr.target_matches flow rfl balance rfl
      (encode_closed_independence original.erase ct 0).rootInputs
      (encode_closed_transparency original.erase ct 0) (encode_closed_matches original.erase ct 0) ct).2⟩

theorem replay_queries {t u : Term} (ct : t.Closed) {g : ActualNet (Boundary (encode t))}
    {past : Lambda.ParallelHistory (encode t) (encode u)} (h : LampingProducerPorts.Replay past g)
    {path : List (Move (Boundary (encode t)))} (leg : Legal g path) :
    ∃ frames : List (LampingBindingLoss.Frame (Boundary (encode t))), LampingBindingLoss.moves frames = path ∧
      Aligned g (.inl ()) (checkpoint u) frames ∧ ∀ v b, Recorded (.inl ()) [(v,b)] g (checkpoint u) frames ↔
        LampingProjection.AccessBinds g.net (.inl ()) v b := by
  obtain ⟨reach,matchTerm⟩ := replay_domain ((LampingProjection.index_scoped t 0).mpr ct) h
  obtain ⟨fs,moves,aligned,all⟩ := LampingBindingProbe.continuation ct reach matchTerm leg
  exact ⟨fs,moves,aligned,fun v b => (all v b).trans (LampingProjection.accessBinds_iff _ _ matchTerm).symm⟩

/-- Replay the supplied script and locate each of its reported marks separately.
    One reachable graph must witness the listed bindings in all four cells. Its
    full term may differ from the single source contraction away from the ports. -/
def Checked (t : Term) (ps : List Addr) (rows : FanJointWitness.Cells) : Prop :=
  ∃ (s : Marked) (g : ActualNet (Boundary (encode t))) (u : Term),
    run (initial t) ps = some s ∧ GraphReachable (ActualNet.initial (encode t)) g ∧
    Matches g.net (.inl ()) (encode u) ∧
    ∀ {i j mv mb}, Entry rows i j (mv,mb) → ∃ v b,
      address? s (code mv) = some v ∧ address? s (code mb) = some b ∧
      Source.binderAt s.erase v = some b ∧ Source.binderAt u v = some b

theorem mem_map {f : α → Option β} {l : List α}
    (hit : l.mapM f = some ms) (inside : m ∈ ms) : ∃ a ∈ l, f a = some m := by
  induction l generalizing ms with
  | nil => simp_all
  | cons a l ih =>
    rw [List.mapM_cons] at hit
    obtain ⟨head,one,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tail,two,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rcases List.mem_cons.mp inside with eq | mem
    · exact ⟨a,.head _,eq ▸ one⟩
    · obtain ⟨b,mem',look⟩ := ih two mem
      exact ⟨b,.tail _ mem',look⟩

theorem of_rows {t : Term} (ran : run (initial t) ps = some s)
    (xs : Table) {g : ActualNet (Boundary (encode t))}
    (reach : GraphReachable (ActualNet.initial (encode t)) g) (matchTerm : Matches g.net (.inl ()) (encode u))
    (valid : ∀ {i j v b}, Entry xs i j (v,b) → Source.binderAt s.erase v = some b ∧ Source.binderAt u v = some b) :
    Checked t ps (markings s xs) := by
  refine ⟨s,g,u,ran,reach,matchTerm,?_⟩
  intro i j mv mb h
  obtain ⟨ms,cell,inside⟩ := h
  obtain ⟨ws,atCell,hit⟩ := Option.bind_eq_some_iff.mp cell
  obtain ⟨⟨v,b⟩,mem,pair⟩ := mem_map hit inside
  obtain ⟨a,hv,rest⟩ := Option.bind_eq_some_iff.mp pair
  obtain ⟨c,hb,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free t)
  exact ⟨v,b,SourceMarkWords.address_of_read free hv,SourceMarkWords.address_of_read free hb,
    valid ⟨ws,atCell,mem⟩⟩

private theorem encoded_target (s : Lambda.Term) : ∃ u : Term, LampingProjection.encode u = s := by
  induction s with
  | var k => exact ⟨.var k,rfl⟩
  | lam _ ih => obtain ⟨u,rfl⟩ := ih; exact ⟨.lam u,rfl⟩
  | app _ _ ihf iha => obtain ⟨f,rfl⟩ := ihf; obtain ⟨a,rfl⟩ := iha; exact ⟨.app f a,rfl⟩

/-- Even for the cut found only after earlier substitutions, a complete-family
    replay has the required wires. Other members need not leave the entire term unchanged. -/
private theorem residual {t : Term} (ct : t.Closed) (read : LampingResidualCutReader.reader t r p n ps rows) :
    Checked t ps rows := by
  obtain ⟨pair,pins,moves,s,w,z,named,located,legal,ran,win,seen,rfl,fire,rfl⟩ := read
  have full : run (initial t) (moves.map LampingProjection.address ++ [w.cut]) = some z := by
    simp [FiniteSourceHistory.run_append,ran,run,fire]
  have erased : z.erase = w.next.erase := by
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp win
    obtain ⟨cut,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨next,localStep,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have localRun : run (initial s.erase) [cut] = some next := by simp [run,localStep]
    have undo := SourceHistoryContext.replay_same_addresses (FiniteSourceHistory.initial_erase s.erase)
      localRun
    obtain ⟨z',h,e⟩ := undo
    change FiniteSourceHistory.step s cut = some z at fire
    have same : z = z' := by simpa [run,fire] using h
    exact same ▸ e.symm
  obtain ⟨_,_,_,g,_,_,_,_,_,reach,wires⟩ := LampingResidualSocketMeaning.graph ct named ⟨pins,located,moves,legal,seen⟩
  obtain ⟨_,tr⟩ := reach
  obtain ⟨dst,_,_,m⟩ := AG.initial_trace_soundness _ ((LampingProjection.index_scoped _ _).mpr ct) _ _ tr
  obtain ⟨u,rfl⟩ := encoded_target dst
  apply of_rows full _ ⟨_,tr⟩ m
  intro i j v b entry
  obtain ⟨ws,cell,mem⟩ := entry
  have phys := ((wires i j v b).mp ⟨_,cell,mem⟩).2.2.2
  have source : Source.binderAt w.next.erase v = some b := by
    cases cell
    exact (PropagatedSocket.mem_wires.mp (List.mem_filter.mp (List.mem_filter.mp mem).1).1).1
  exact ⟨erased ▸ source,(LampingBindingCursor.binding_iff m).mpr phys⟩

/-- No assumption about selection, existence of a source normal form, or
    a local implementation. The theorem applies to every marked report. -/
theorem checked {t : Term} (ct : t.Closed) (read : combined t r p n ps rows) : Checked t ps rows := by
  rcases read with (view | cut) | later
  · obtain ⟨key,l,h,st,a,b,xs,u,side,z,name,legal,w,endpoint,_,ran,erased,rfl⟩ := view
    have v := LampingSourceTableReader.window_iff.mpr ⟨_,_,_,_,_,_,name,legal,w,endpoint⟩
    obtain ⟨g,reach,matchTerm⟩ := LampingReferencePaths.reachable ct v
    apply of_rows ran _ reach matchTerm
    rintro i j x y ⟨ws,hit,mem⟩
    have owner := LampingNamedBindings.row_bound ct v hit mem
    exact ⟨erased ▸ owner, owner⟩
  · obtain ⟨_,pins,c,z,_,_,_,step,rfl,rfl⟩ := cut
    obtain ⟨g,fs,_,tr,matching⟩ := LampingProjection.realize_first ct step
    apply of_rows (ps := [c]) (by simp [run,step]) _ ⟨fs,tr⟩ matching
    rintro i j x y ⟨_,eq,mem⟩
    cases eq
    have owner := (PropagatedSocket.mem_wires.mp (List.mem_filter.mp mem).1).1
    exact ⟨owner,owner⟩
  · exact residual ct later

/-- Requiring a physical binding witness in the reference semantics retains
    the exact script, marked table and all native frames on closed inputs. -/
def withCheck (R : SourceTableSemantics.Reader) : SourceTableSemantics.Reader :=
  fun t r p n ps rows => R t r p n ps rows ∧ Checked t ps rows

theorem withCheck_eq {t : Term} (ct : t.Closed) : withCheck combined t = combined t := by
  funext r p n ps rows
  exact propext ⟨And.left, fun read => ⟨read,checked ct read⟩⟩

theorem traces {t : Term} (ct : t.Closed) :
    Schedule.Trace (SourceTableSemantics.Fires (withCheck combined) t) fs r s ↔
    Schedule.Trace (SourceTableSemantics.Fires combined t) fs r s := by
  unfold SourceTableSemantics.Fires SourceTableSemantics.Justifies
  rw [withCheck_eq ct]

/-- Observe every candidate owner, including an incorrect dynamic copy of the
    binder, along the same finite continuation for all variables in the report. -/
theorem Checked.probe {t : Term} (ct : t.Closed) (report : Checked t ps rows) :
    ∃ (s : Marked) (g : ActualNet (Boundary (encode t))) (u : Term),
      run (initial t) ps = some s ∧ GraphReachable (ActualNet.initial (encode t)) g ∧ Matches g.net (.inl ()) (encode u) ∧
      ∀ path : List (Move (Boundary (encode t))), Legal g path →
        ∃ fs : List (LampingBindingLoss.Frame (Boundary (encode t))), LampingBindingLoss.moves fs = path ∧
          Aligned g (.inl ()) (checkpoint u) fs ∧
          ∀ {i j mv mb}, Entry rows i j (mv,mb) → ∃ v b, address? s (code mv) = some v ∧
            address? s (code mb) = some b ∧ ∀ candidate,
              Recorded (.inl ()) [(v,candidate)] g (checkpoint u) fs ↔ candidate = b := by
  obtain ⟨s,g,u,ran,reach,matching,atPorts⟩ := report
  refine ⟨s,g,u,ran,reach,matching,fun _ leg => ?_⟩
  obtain ⟨fs,moves,aligned,all⟩ := LampingBindingProbe.continuation ct reach matching leg
  refine ⟨fs,moves,aligned,?_⟩
  intro i j mv mb entry
  obtain ⟨v,b,x,y,_,bound⟩ := atPorts entry
  exact ⟨v,b,x,y,fun cand => (all v cand).trans (by simp [bound,eq_comm])⟩

end S8S10.PortOrigin.LampingMarkedWireCheck
