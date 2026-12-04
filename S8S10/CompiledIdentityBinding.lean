import S8S10.CompiledForkHistory
import S8S10.GroupedPhysicalObservation
import S8S10.CompiledIdentityWindows
import S8S10.IdentityNativeMeeting
import S8S10.IdentityGroupObservation

namespace S8S10.PortOrigin.CompiledIdentityBinding

open Source (Addr subtermAt)
open Compiler.CompiledForks (Origin rootLookup Valid)
open GroupedRequestMachine (absoluteUses rootRequest)
open GroupedRequestOrigins
open FiniteSourceHistory (initial run step)
open RepeatedLocalHistory (subtree)

private theorem valid_lookup {id : Nat} (fork : rootLookup A src id = some d) :
    let g := compileRoot A src
    Valid src ⟨g.nextId,g.nodes,g.wires⟩ id d := by
  have live := (Compiler.CompiledForks.rootLookup_domain ..).mp
    (Option.isSome_iff_exists.mpr ⟨d,fork⟩)
  obtain ⟨_,hit,ok⟩ := Compiler.CompiledForks.compileRoot_fork _ _ _ live
  cases Option.some.inj (hit.symm.trans fork)
  exact ok

private theorem inhabited_arm {id : Nat} (valid : Valid src out id d) (i : Bool) :
    absoluteUses d i ≠ [] := by
  intro empty
  have count := congrArg List.length empty
  cases i
  · simp [absoluteUses, Nat.ne_of_gt valid.split.nonemptyLeft] at count
  · simp [absoluteUses, Nat.ne_of_gt valid.split.nonemptyRight] at count

private theorem apart_arms {id : Nat} (valid : Valid src out id d) :
    ∀ u ∈ absoluteUses d false, u ∉ absoluteUses d true := by
  rintro u inside outside
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp inside
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp outside
  have same : w.1 = v.1 := by simpa using eq
  exact valid.separate v.1 (List.mem_map.mpr ⟨v,hv,rfl⟩) (List.mem_map.mpr ⟨w,hw,same⟩)

/-- All absolute use sites represented by a particular compiled fork. A
    fork nested inside the binder tree need only cover its own interval. -/
def sites (d : Origin) := absoluteUses d false ++ absoluteUses d true

private theorem common_use {id : Nat} (valid : Valid src out id d) (i j : Bool) :
    (∃ u ∈ sites d, u ∈ absoluteUses d i ∧ u ∈ absoluteUses d j) ↔ i = j := by
  constructor
  · rintro ⟨u,_,hi,hj⟩
    cases i <;> cases j
    · rfl
    · exact (apart_arms valid _ hi hj).elim
    · exact (apart_arms valid _ hj hi).elim
    · rfl
  · rintro rfl
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (inhabited_arm valid i)
    exact ⟨u,by cases i <;> simp_all [sites],hu,hu⟩

private theorem at_arg (src : Term) (cut : Addr)
    (h : subtermAt src cut = some (.app f x)) : subtermAt src (cut ++ [.arg]) = some x := by
  induction cut generalizing src with
  | nil => simp [subtermAt] at h; simp [h,subtermAt]
  | cons e p ih => cases src <;> cases e <;> first | contradiction | exact ih _ h

theorem after_script (prefixRun : run t moves = some v) :
    run t (moves ++ [cut]) = step v cut := by
  induction moves generalizing t with
  | nil => cases prefixRun; simp [run]
  | cons p ps ih =>
    obtain ⟨mid,fired,rest⟩ := Option.bind_eq_some_iff.mp prefixRun
    simpa [run,fired] using ih rest

/-- Each saved window is an actual subtree just after the selected source
    beta, including when independent contractions precede it. -/
theorem recorded {id : Nat} {cut : Addr}
    (fork : rootLookup A src id = some d) (owner : d.owner = cut ++ [.fn])
    (redex : subtermAt src cut = some (.app (.lam d.body) (.lam (.var 0))))
    (apart : ∀ p ∈ moves, SourceDisjointHistory.Apart p cut) (legal : run (initial src) moves = some late) :
    SourceWindowBinding.Recorded src (moves ++ [cut])
      ((sites d).map (CompiledIdentityWindows.identityCopy (cut ++ [.arg]))) := by
  obtain ⟨early,fire,windows⟩ := CompiledIdentityWindows.initial_fork_identity fork owner redex
  obtain ⟨joined,replay,fired⟩ := SourceDisjointHistory.run_exchange apart legal fire
  have fixed := SourceDisjointHistory.run_subtree apart replay
  refine ⟨⟨joined,(after_script legal).trans fired⟩,?_⟩
  rintro w mem
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,hi⟩ : ∃ i, u ∈ absoluteUses d i := by
    rcases List.mem_append.mp hu with l | r
    · exact ⟨false,l⟩
    · exact ⟨true,r⟩
  obtain ⟨site,member,rfl⟩ := List.mem_map.mp hi
  refine ⟨moves,cut,[],late,joined,cut ++ site.1,rfl,legal,fired,?_⟩
  rw [CompiledIdentityWindows.subtree_append,fixed,← CompiledIdentityWindows.subtree_append]
  exact windows i site member

private theorem front_ports {q : Request} {d : Origin} (owner : q.owner = .source d.owner)
    (groups : ∀ i, q.uses.get i = absoluteUses d i) (object : Addr) (i : Bool) (side : LamSide) :
    Label.ports (some (.front q (some (.source object,side)))) i =
      some ((absoluteUses d i).map (IdentityGroupObservation.port object side)) := by
  change some ((History.copy q.owner (q.uses.get i) (.source object)).appliedPorts side) = _
  rw [owner,groups]
  simp [History.appliedPorts,History.marks]
  induction absoluteUses d i with
  | nil => rfl
  | cons x xs ih => simp [ih,IdentityGroupObservation.port]

open IdentityGroupObservation (cell window)
open IdentityNativeMeeting (afterCopy Realized)
open GroupedRequestMachine (Node Record)

/-- The four cells of the source observer for this fork are all defined.
    Two of them share a lexical binding precisely on the same branch. -/
theorem source_cells {id : Nat} {cut : Addr} (fork : rootLookup A src id = some d)
    (redex : subtermAt src cut = some (.app (.lam d.body) (.lam (.var 0)))) (i j : Bool) :
    ∃ ws, cell src (cut ++ [.arg]) (sites d) (absoluteUses d i) (absoluteUses d j) = some ws ∧
      (ws ≠ [] ↔ i = j) := by
  have valid := valid_lookup fork
  obtain ⟨ws,seen,occupied⟩ := IdentityGroupObservation.cell_spec (saved := sites d)
    (at_arg src cut redex) (inhabited_arm valid i) (inhabited_arm valid j)
  exact ⟨ws,seen,occupied.trans (common_use valid i j)⟩

/-- At a native identity copy, compare the candidate and the lexical observer
    on the same two newborn nodes. The witnesses come from the actual source
    contraction. The two compiler branches may each contain many uses. -/
theorem physical_ann {id : Nat} {cut : Addr} (fork : rootLookup A src id = some d)
    (owner : d.owner = cut ++ [.fn])
    (redex : subtermAt src cut = some (.app (.lam d.body) (.lam (.var 0)))) :
    let object := cut ++ [.arg]
    let obj := some (Label.syntax (.source object))
    let saved := (sites d).map (window object)
    ∃ q, rootRequest A src id = some q ∧
      (∀ moves late, (∀ p ∈ moves, SourceDisjointHistory.Apart p cut) → run (initial src) moves = some late →
        SourceWindowBinding.Recorded src (moves ++ [cut]) saved) ∧
      ∀ (g : Net Node) p n (fan : Record), FanNativeWires.Regular (GroupedRequestMachine.erase g) →
        ActiveAt (cellSignature Record Empty) g p n (.core .lam obj) (.core .dupNeg fan) →
        g.HasWire (.port p 1) (.port p 2) → fan.bind Label.request = some q →
        let table := GroupedPhysicalObservation.table (afterCopy g p n obj fan) src saved (g.nextId+2) (g.nextId+3)
        Realized g p n obj fan q ∧
        (∀ i j, ∃ ws, table i j = some ws ∧ (ws ≠ [] ↔ i = j)) ∧
        BindingChoice.select table = some true ∧
        decision .dupPos .dupNeg (some (.front q (some (.source object,.binder))))
          (some (.front q (some (.source object,.body)))) = BindingChoice.select table := by
  dsimp only
  have live := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨d,fork⟩)
  obtain ⟨q,req⟩ := Option.isSome_iff_exists.mp ((GroupedRequestMachine.rootRequest_domain ..).mpr live)
  obtain ⟨d',hit,qOwner,_,qs⟩ := GroupedRequestMachine.rootRequest_lexical req
  cases Option.some.inj (hit.symm.trans fork)
  refine ⟨q,req,fun _ _ apart legal => recorded fork owner redex apart legal,?_⟩
  intro g p n fan reg pair self reads
  let object := cut ++ [.arg]
  let obj := some (Label.syntax (.source object))
  have birth := IdentityNativeMeeting.physical_step reg pair self reads
  let table := GroupedPhysicalObservation.table (afterCopy g p n obj fan) src ((sites d).map (window object))
    (g.nextId+2) (g.nextId+3)
  have cells (i j : Bool) : ∃ ws, table i j = some ws ∧ (ws ≠ [] ↔ i = j) := by
    obtain ⟨ws,h,occupied⟩ := source_cells fork redex i j
    refine ⟨ws,?_,occupied⟩
    change GroupedPhysicalObservation.table _ _ _ _ _ _ _ = some ws
    unfold GroupedPhysicalObservation.table
    rw [birth.positive,birth.negative]
    change (do
      let ps ← Label.ports (some (.front q (some (.source object,.binder)))) i
      let ns ← Label.ports (some (.front q (some (.source object,.body)))) j
      SourceWindowBinding.readGroups src ((sites d).map (window object)) ps ns) = some ws
    rw [front_ports qOwner (fun k => (qs k).1),front_ports qOwner (fun k => (qs k).1)]
    exact h
  have selected : BindingChoice.select table = some true := by
    apply BindingChoice.select_by_occupancy
    · intro i j
      obtain ⟨_,seen,_⟩ := cells i j
      simp [seen]
    · intro i j
      obtain ⟨ws,seen,occupied⟩ := cells i j
      simpa [BindingChoice.binding,seen,Patch.supports_ann] using occupied
  refine ⟨birth,cells,selected,?_⟩
  rw [selected]
  simp [decision,Label.request]

end S8S10.PortOrigin.CompiledIdentityBinding
