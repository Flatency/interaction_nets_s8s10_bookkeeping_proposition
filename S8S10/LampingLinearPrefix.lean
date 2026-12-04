import S8S10.LampingResidualSocketMeaning
import S8S10.SourceMarkSubstitution

namespace S8S10.PortOrigin.LampingLinearPrefix

open Lamping
open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (step run initial redexAddresses)
open LampingProjection (encode direction address)
open LampingPrefixObservation (stageAt Stage Cells)
open LampingPrefixMeaning (Fits)
open LampingResidualOrigins (wire parent)
open SourceMarkSubstitution (expand lift)
open ProducerBindingTransport (Key)

/-- The shortened word keeps the original syntax address, including for a
    binder that has changed position. The environment restores its full word. -/
def short (raw : Marked) := IdentityOperandMarks.mapMarks (fun m => ⟨m.origin,[]⟩) raw

def environment (raw : Marked) (old : Addr) : Mark :=
  ((LampingResidualSockets.locate raw old).bind (RepeatedSource.markAt raw)).getD ⟨old,[]⟩

def pivot (t : Term) (cut : Addr) : Option Marked := do
  let raw ← step (initial t) cut
  guard ((Source.usesOf t (cut ++ [.fn])).length = 1)
  guard (lift (environment raw) (short raw) = raw)
  return raw

theorem pivot_spec (ok : pivot t cut = some raw) :
    step (initial t) cut = some raw ∧ (Source.usesOf t (cut ++ [.fn])).length = 1 ∧
    lift (environment raw) (short raw) = raw := by
  obtain ⟨a,h,rest⟩ := Option.bind_eq_some_iff.mp ok
  by_cases one : (Source.usesOf t (cut ++ [.fn])).length = 1 <;>
    by_cases eq : lift (environment a) (short a) = a <;>
    simp_all [guard,bind,failure,pure]

/-- All subsequent beta steps may copy or erase. The relative history
    reconstructs the actual marks at every address of every finite prefix. -/
theorem original_run (ok : pivot t cut = some raw) (ran : run (short raw) ps = some s) :
    run (initial t) (cut :: ps) = some (lift (environment raw) s) := by
  obtain ⟨head,_,eq⟩ := pivot_spec ok
  rw [run,head,Option.bind_some]
  calc
    _ = run (lift (environment raw) (short raw)) ps := congrArg (run · ps) eq.symm
    _ = _ := by rw [SourceMarkSubstitution.run_eq,ran]; rfl

def fullParent (env : Addr → Mark) (p : Addr × Mark) := (p.1,expand env p.2)

private theorem parent_eq (env : Addr → Mark) (s image : Marked) (v : Addr) :
    parent (lift env s) image v = (parent s image v).map (fullParent env) := by
  unfold parent
  cases LampingResidualOrigins.originAt image v with
  | none => rfl
  | some q =>
    simp only [Option.bind_some,bind,SourceMarkSubstitution.lift,SourceMarkSubstitution.at_path]
    cases RepeatedSource.markAt s q <;> rfl

/-- Both endpoints of a returned binding recover their actual source marks.
    Failure and the lexical binder test are preserved as well. -/
theorem wire_eq (env : Addr → Mark) (s : Marked) (ps : List Addr) (v b : Addr) :
    wire (lift env s) ps v b = (wire s ps v b).map (fun (x,y) => (fullParent env x,fullParent env y)) := by
  simp only [wire,SourceMarkSubstitution.erase]
  cases run (initial s.erase) ps with
  | none => rfl
  | some image =>
    by_cases eq : Source.binderAt image.erase v = some b
    · simp only [eq,beq_self_eq_true,guard,ite_true,Option.bind_some,bind,parent_eq]
      cases parent s image v <;> cases parent s image b <;> rfl
    · simp [eq,guard,bind,failure]

/-- Recover all four endpoint histories on a binding that both native
    ports admit. Each post-beta state has its own two parent addresses. -/
theorem binding_parents (env : Addr → Mark)
    (h : LampingRootFanBindings.AdmittedByPorts g pair s u z xs ys i j v b) :
    ∃ l r, wire u xs v b = some l ∧ wire z ys v b = some r ∧
      wire (lift env u) xs v b = some (fullParent env l.1,fullParent env l.2) ∧
      wire (lift env z) ys v b = some (fullParent env r.1,fullParent env r.2) := by
  obtain ⟨_,_,l,r,_,_,left,right,_⟩ := h
  exact ⟨l,r,left,right,by rw [wire_eq,left]; rfl,by rw [wire_eq,right]; rfl⟩

def observe (t : Term) (g : Net Tag) (pair : Key) (cut : Lambda.Path) (moves : List Lambda.Path) := do
  let raw ← pivot t (address cut)
  let s ← run (short raw) (moves.map address)
  let st ← stageAt t g pair (cut :: moves) s
  return st.cells g pair

def Observed (t : Term) (g : Net Tag) (pair : Key) (cells : Cells (Addr × Addr)) : Prop :=
  ∃ cut moves, LampingContactAudit.Legal t (cut :: moves) ∧ observe t g pair cut moves = some cells

/-- Restore the full source words at a legal finite prefix and realize its
    two event families on a reachable Lamping graph. Any reversible change
    of marks qualifies, regardless of the number of preceding source steps. -/
theorem stage_graph_endpoint {t : Term} (ct : t.Closed) (legal : LampingContactAudit.Legal t moves)
    {env : Addr → Mark} (full : run (initial t) (moves.map address) = some (lift env s))
    (stage : stageAt t g pair moves s = some st) :
    ∃ p u q z xs ys, ∃ graph : AG.ActualNet (AG.Boundary (encode t)),
      LampingJoinedPorts.events g s pair = some ((p,u),(q,z)) ∧
      step (lift env s) p = some (lift env u) ∧ step (lift env s) q = some (lift env z) ∧
      AG.GraphReachable (AG.ActualNet.initial (encode t)) graph ∧
      (∃ v, st.endpoint = some v ∧ AG.Matches graph.net (.inl ()) (encode v)) ∧
      st.cells g pair = LampingJoinedPorts.table g s pair xs ys ∧
      ∀ i j v b, (∃ ws, st.cells g pair i j = some ws ∧ (v,b) ∈ ws) ↔
        (∃ edges, LampingBindingCursor.LexicalLoop graph.net (.inl ()) v b edges) ∧
        LampingRootFanBindings.AdmittedByPorts g pair s u z xs ys i j v b := by
  obtain ⟨mid,past,whole,paths⟩ := legal
  obtain ⟨_,replayed,endpoint⟩ := LampingProjection.replay_history past.derivation.valid
    (congrArg encode (FiniteSourceHistory.initial_erase t))
  rw [paths] at replayed
  cases Option.some.inj (full.symm.trans replayed)
  rw [SourceMarkSubstitution.erase] at endpoint
  subst mid
  obtain ⟨⟨⟨p,u⟩,⟨q,z⟩⟩,ev,h⟩ := Option.bind_eq_some_iff.mp stage
  obtain ⟨left,right⟩ := LampingJoinedPorts.events_legal ev
  obtain ⟨F,G,dst,cf,cg,w,_,_⟩ := LampingJoinedPorts.current_window ((LampingProjection.index_scoped t 0).mpr ct)
    whole (LampingProjection.beta_at left) (LampingProjection.beta_at right)
  rw [paths] at cf cg
  simp only [cf,cg,Option.bind_some,bind,pure,Option.some.injEq] at h
  subst st
  obtain ⟨term,_,last⟩ := LampingProjection.replay_history w.left.derivation.valid
    (congrArg encode (FiniteSourceHistory.initial_erase u.erase))
  have matched : AG.Matches w.graph.net (.inl ()) (encode term.erase) := last.symm ▸ w.matching
  obtain ⟨v,endpoint,enc⟩ := LampingPrefixObservation.window_endpoint (s := s) w
  refine ⟨p,u,q,z,w.left.derivation.paths.map address,w.right.derivation.paths.map address,
    w.graph,ev,by rw [SourceMarkSubstitution.step_eq,left]; rfl,
    by rw [SourceMarkSubstitution.step_eq,right]; rfl,w.reachable,⟨v,endpoint,enc.symm ▸ w.matching⟩,
    (LampingPrefixObservation.window_observations ev w).1.symm,?_⟩
  intro i j v b
  rw [← (LampingPrefixObservation.window_observations ev w).1]
  exact (LampingJoinedPorts.graph_cell ev w.left w.right w.matching).trans
    (and_congr ((LampingProjection.accessBinds_iff _ _ matched).trans
      (LampingBindingCursor.binding_iff matched)) Iff.rfl)

theorem stage_graph {t : Term} (ct : t.Closed) (legal : LampingContactAudit.Legal t moves)
    {env : Addr → Mark} (full : run (initial t) (moves.map address) = some (lift env s))
    (stage : stageAt t g pair moves s = some st) :
    ∃ p u q z xs ys, ∃ graph : AG.ActualNet (AG.Boundary (encode t)),
      LampingJoinedPorts.events g s pair = some ((p,u),(q,z)) ∧
      step (lift env s) p = some (lift env u) ∧ step (lift env s) q = some (lift env z) ∧
      AG.GraphReachable (AG.ActualNet.initial (encode t)) graph ∧
      st.cells g pair = LampingJoinedPorts.table g s pair xs ys ∧
      ∀ i j v b, (∃ ws, st.cells g pair i j = some ws ∧ (v,b) ∈ ws) ↔
        (∃ edges, LampingBindingCursor.LexicalLoop graph.net (.inl ()) v b edges) ∧
        LampingRootFanBindings.AdmittedByPorts g pair s u z xs ys i j v b := by
  obtain ⟨p,u,q,z,xs,ys,graph,ev,left,right,reach,_,tab,rows⟩ := stage_graph_endpoint ct legal full stage
  exact ⟨p,u,q,z,xs,ys,graph,ev,left,right,reach,tab,rows⟩

/-- A single reachable Lamping graph witnesses all four cells, including
    absences. It starts at the original translation, before the linear beta.
    The source run in the conclusion carries the original, unshortened words. -/
theorem graph_table (ct : t.Closed) (seen : Observed t g pair cells) :
    ∃ cut moves raw s p u q z xs ys, ∃ graph : AG.ActualNet (AG.Boundary (encode t)),
      pivot t (address cut) = some raw ∧
      run (short raw) (moves.map address) = some s ∧
      run (initial t) ((cut :: moves).map address) = some (lift (environment raw) s) ∧
      LampingJoinedPorts.events g s pair = some ((p,u),(q,z)) ∧
      step (lift (environment raw) s) p = some (lift (environment raw) u) ∧
      step (lift (environment raw) s) q = some (lift (environment raw) z) ∧
      AG.GraphReachable (AG.ActualNet.initial (encode t)) graph ∧
      cells = LampingJoinedPorts.table g s pair xs ys ∧
      ∀ i j v b, (∃ ws, cells i j = some ws ∧ (v,b) ∈ ws) ↔
        (∃ edges, LampingBindingCursor.LexicalLoop graph.net (.inl ()) v b edges) ∧
        LampingRootFanBindings.AdmittedByPorts g pair s u z xs ys i j v b := by
  obtain ⟨cut,moves,legal,h⟩ := seen
  obtain ⟨raw,atCut,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,ran,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,stage,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  have full := original_run atCut ran
  obtain ⟨p,u,q,z,xs,ys,graph,properties⟩ := stage_graph ct legal full stage
  exact ⟨cut,moves,raw,s,p,u,q,z,xs,ys,graph,atCut,ran,full,properties⟩

theorem graph (ct : t.Closed) (seen : Observed t g pair cells) :
    ∃ cut moves raw s p u q z xs ys, ∃ graph : AG.ActualNet (AG.Boundary (encode t)),
      pivot t (address cut) = some raw ∧
      run (short raw) (moves.map address) = some s ∧
      run (initial t) ((cut :: moves).map address) = some (lift (environment raw) s) ∧
      LampingJoinedPorts.events g s pair = some ((p,u),(q,z)) ∧
      step (lift (environment raw) s) p = some (lift (environment raw) u) ∧
      step (lift (environment raw) s) q = some (lift (environment raw) z) ∧
      AG.GraphReachable (AG.ActualNet.initial (encode t)) graph ∧
      ∀ i j v b, (∃ ws, cells i j = some ws ∧ (v,b) ∈ ws) ↔
        (∃ edges, LampingBindingCursor.LexicalLoop graph.net (.inl ()) v b edges) ∧
        LampingRootFanBindings.AdmittedByPorts g pair s u z xs ys i j v b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hc,hs,ho,ev,hl,hr,path,_,rows⟩ := graph_table ct seen
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,hc,hs,ho,ev,hl,hr,path,rows⟩

def Certified (t : Term) (g : Net Tag) (pair : Key) (d : Bool) : Prop :=
  (∃ xs, Observed t g pair xs ∧ BindingChoice.select xs = some d) ∧
  ∀ xs, Observed t g pair xs → Fits xs d

theorem Certified.unique (a : Certified t g pair d) (b : Certified t g pair e) : d = e := by
  obtain ⟨xs,seen,selected⟩ := b.1
  exact LampingPrefixMeaning.unique_of_select selected (a.2 xs seen)

private instance : DecidableRel SourceMarkWords.Independent :=
  fun x y => inferInstanceAs (Decidable (¬ x <+: y ∧ ¬ y <+: x))

private def accepts (t : Term) (g : Net Tag) (pair : Key) (cut : Addr) (d : Bool)
    (ps : List Lambda.Path) (s : Marked) :=
  (stageAt t g pair (cut.map direction :: ps) s).all fun st => decide (Fits (st.cells g pair) d)

def audit (t : Term) (g : Net Tag) (pair : Key) (d : Bool) (fuel : Nat) :=
  (LampingPrefixSearch.requests g pair).any fun needed => (redexAddresses (initial t)).all fun cut =>
    (pivot t cut).all fun raw =>
      decide ((SourceMarkWords.words (short raw)).Pairwise SourceMarkWords.Independent) &&
      LampingPrefixSearch.audit needed (accepts t g pair cut d) fuel [] (short raw)

theorem audit_sound (checked : audit t g pair d fuel = true) : ∀ xs, Observed t g pair xs → Fits xs d := by
  rintro _ ⟨cut,moves,_,found⟩
  obtain ⟨raw,atCut,h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨s,ran,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,stage,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  cases req : LampingPrefixSearch.requests g pair with
  | none => simp [audit,req] at checked
  | some needed =>
    have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,(pivot_spec atCut).1⟩
    have checks := List.all_eq_true.mp (by simpa [audit,req] using checked) (address cut) mem
    simp only [atCut,Option.all_some,Bool.and_eq_true,decide_eq_true_eq] at checks
    obtain ⟨pr,ev,_⟩ := Option.bind_eq_some_iff.mp stage
    have passed := LampingPrefixSearch.from_state req checks.1 checks.2 ran ev
    simpa only [accepts,LampingPrefixSearch.roundtrip,stage,Option.all_some,decide_eq_true_eq] using passed

theorem certify (seen : Observed t g pair xs) (selected : BindingChoice.select xs = some d)
    (checked : audit t g pair d fuel = true) : Certified t g pair d :=
  ⟨⟨xs,seen,selected⟩,audit_sound checked⟩

end S8S10.PortOrigin.LampingLinearPrefix
