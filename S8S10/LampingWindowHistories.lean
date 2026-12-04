import S8S10.LampingSourceTableReader

namespace S8S10.PortOrigin.LampingWindowHistories

open Lamping Lambda.Labelled
open LampingSourceTableReader (Window script)
open LampingProjection (encode direction address familyAt)
open LampingPrefixObservation (Stage insideOut tail)
open FiniteSourceHistory (initial)
open LampingProducerPorts (Replay)

private theorem tails (win : Window t g key pre post st a b xs) :
    ∃ F G, familyAt (encode t) (pre ++ post) (a.map direction) = some F ∧
      familyAt (encode t) (pre ++ post) (b.map direction) = some G ∧
      st.leftTail = tail (encode st.before.erase) (a.map direction) (encode st.left.erase) F G ∧
      st.rightTail = tail (encode st.before.erase) (b.map direction) (encode st.right.erase) G F := by
  cases win with
  | producers built events =>
    obtain ⟨_,_,_,_,_,_,stage⟩ := LampingRebasedHistory.resume_spec built
    obtain ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,ev,rest⟩ := Option.bind_eq_some_iff.mp stage
    obtain ⟨_,f,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    cases Option.some.inj (ev.symm.trans events)
    exact ⟨_,_,f,h,rfl,rfl⟩
  | fork built left decoded right =>
    obtain ⟨_,_,_,_,_,found⟩ := built
    obtain ⟨_,_,_,_,_,_,_,l,d,r,f,h,rfl⟩ := LampingForkEndpoint.fork_inputs found
    cases Option.some.inj (d.symm.trans decoded)
    cases Option.some.inj (l.symm.trans left)
    cases Option.some.inj (r.symm.trans right)
    exact ⟨_,_,f,h,rfl,rfl⟩

private theorem replay_perm (replayed : Replay path graph) (order : Lambda.PermEq path path') :
    Replay path' graph := by
  cases replayed with
  | projected init tr perm => exact .projected init tr (perm.trans order)

private theorem back (p : Source.Addr) : address (p.map direction) = p := by
  induction p with
  | nil => rfl
  | cons d p ih => cases d <;> exact congrArg (_ :: ·) ih

/-- The two concrete source scripts used by the marked reader are related
    by Levy permutation. Both project from one reachable Lamping graph;
    equality of endpoint terms alone would not establish this. -/
theorem histories {t : Term} (ct : t.Closed) (legal : LampingContactAudit.Legal t (pre ++ post))
    (win : Window t g key pre post st a b xs) (endpoint : st.endpoint = some u) :
    ∃ (l r : Lambda.ParallelHistory (encode t) (encode u)) (graph : AG.ActualNet (AG.Boundary (encode t))),
      l.derivation.paths.map address = script pre post st a b false ∧
      r.derivation.paths.map address = script pre post st a b true ∧
      Lambda.PermEq l r ∧ Replay l graph ∧ Replay r graph ∧ AG.Matches graph.net (.inl ()) (encode u) := by
  obtain ⟨mid,past,whole,ps⟩ := legal
  obtain ⟨env,full,fireL,fireR⟩ := win.input
  obtain ⟨_,ran,atMid⟩ := LampingProjection.replay_history past.derivation.valid
    (congrArg encode (FiniteSourceHistory.initial_erase t))
  rw [ps] at ran
  cases Option.some.inj (full.symm.trans ran)
  rw [SourceMarkSubstitution.erase] at atMid
  subst mid
  have hp := LampingProjection.beta_at fireL
  have hq := LampingProjection.beta_at fireR
  obtain ⟨F,G,dst,cf,cg,w,replayed,square⟩ := LampingJoinedPorts.current_window
    ((LampingProjection.index_scoped t 0).mpr ct) whole hp hq
  obtain ⟨_,_,f,h,ltail,rtail⟩ := tails win
  rw [ps] at cf cg
  cases Option.some.inj (f.symm.trans cf)
  cases Option.some.inj (h.symm.trans cg)
  obtain ⟨v,found,atDst⟩ := LampingPrefixObservation.window_endpoint (s := st.before) w
  rw [← ltail,← rtail] at found
  change st.endpoint = some v at found
  cases Option.some.inj (found.symm.trans endpoint)
  subst dst
  let leftRest := (Lambda.ParallelHistory.single (insideOut w.leftRest)).append (.single (insideOut w.afterLeft))
  let rightRest := (Lambda.ParallelHistory.single (insideOut w.rightRest)).append (.single (insideOut w.afterRight))
  let l := past.append (.cons (Lambda.singleContraction hp) leftRest)
  let r := past.append (.cons (Lambda.singleContraction hq) rightRest)
  have lp : Lambda.PermEq w.left leftRest := .comp (.development ..) (.development ..)
  have rp : Lambda.PermEq w.right rightRest := .comp (.development ..) (.development ..)
  have left := Lambda.PermEq.prepend past (Lambda.PermEq.prepend (.single (Lambda.singleContraction hp)) lp)
  have right := Lambda.PermEq.prepend past (Lambda.PermEq.prepend (.single (Lambda.singleContraction hq)) rp)
  have perm : Lambda.PermEq l r := left.symm.trans ((Lambda.PermEq.prepend past square).trans right)
  have onLeft := replay_perm replayed left
  refine ⟨l,r,w.graph,?_,?_,perm,onLeft,replay_perm onLeft perm,w.matching⟩
  · simp only [l,Lambda.ParallelHistory.derivation_append,Lambda.Derivation.append]
    change (past.derivation.paths ++ (a.map direction) :: leftRest.derivation.paths).map address = _
    simp only [List.map_append,List.map_cons,back,ps,script,Bool.false_eq_true,if_false,ltail]
    simp only [leftRest,Lambda.ParallelHistory.derivation_append,Lambda.ParallelHistory.single_derivation,Lambda.Derivation.append]
    rfl
  · simp only [r,Lambda.ParallelHistory.derivation_append,Lambda.Derivation.append]
    change (past.derivation.paths ++ (b.map direction) :: rightRest.derivation.paths).map address = _
    simp only [List.map_append,List.map_cons,back,ps,script,if_true,rtail]
    simp only [rightRest,Lambda.ParallelHistory.derivation_append,Lambda.ParallelHistory.single_derivation,Lambda.Derivation.append]
    rfl

/-- Give both replays one initial labelling. The resulting labelled terms,
    hence all names of variables and binders, coincide on the entire square. -/
theorem common_labels {t : Term} (ct : t.Closed) (legal : LampingContactAudit.Legal t (pre ++ post))
    (win : Window t g key pre post st a b xs) (endpoint : st.endpoint = some u) :
    ∃ lab, lab.erase = encode u ∧ ∀ side,
      History ((script pre post st a b side).map (List.map direction)) (initLabels (encode t)) lab := by
  obtain ⟨l,r,_,lp,rp,perm,_,_,_⟩ := histories ct legal win endpoint
  obtain ⟨ll,hL,lt⟩ := lift_history l.derivation.valid _ (erase_initLabels _)
  obtain ⟨rr,hR,_⟩ := lift_history r.derivation.valid _ (erase_initLabels _)
  cases PermEq.labelled_unique perm (erase_initLabels _) hL hR
  refine ⟨ll,lt,?_⟩
  intro side
  cases side with
  | false => simpa [← lp,List.map_map,Function.comp_def,LampingPrefixSearch.roundtrip] using hL
  | true => simpa [← rp,List.map_map,Function.comp_def,LampingPrefixSearch.roundtrip] using hR

end S8S10.PortOrigin.LampingWindowHistories
