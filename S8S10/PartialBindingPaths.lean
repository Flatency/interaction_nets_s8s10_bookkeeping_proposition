import S8S10.NativeContactReadings
import S8S10.ResidualRequestAlignment
import S8S10.LampingReferenceCorrect

namespace S8S10.PortOrigin.PartialBindingPaths

open Lamping
open LineageRootObservation (Cursor visit read)
open LampingProjection (encode direction)
open KeyedRootPaths (probe)

/-- A hole is a blocked visit on this net. Fuel exhaustion in `snapshot`
    returns `none` for the entire traversal instead of inserting a hole. -/
inductive Tree where
  | hole
  | var (index : Nat)
  | lam (body : Tree)
  | app (fn arg : Tree)
  deriving Repr, DecidableEq

def snapshot [DecidableEq K] (g : Net Tag) (keys : Nat → Option K) : Nat → Cursor K → Option Tree
  | 0, _ => none
  | k+1, c =>
    match visit g keys c with
    | none => some .hole
    | some (.var i) => some (.var i)
    | some (.hop u) => snapshot g keys k u
    | some (.lam b) => (snapshot g keys k b).map Tree.lam
    | some (.app f a) => (snapshot g keys k f).bind fun l => (snapshot g keys k a).map (Tree.app l)

def Tree.shape : Tree → Lambda.Path → Option AG.AccessShape
  | .var i, [] => some (.var i)
  | .lam _, [] => some .lam
  | .app .., [] => some .app
  | .lam b, .body :: p => b.shape p
  | .app f _, .fn :: p => f.shape p
  | .app _ a, .arg :: p => a.shape p
  | _, _ => none

def Tree.term? : Tree → Option Term
  | .hole => none
  | .var i => some (.var i)
  | .lam b => b.term?.map Term.lam
  | .app f a => f.term?.bind fun l => a.term?.map (Term.app l)

def Tree.fits : Tree → Term → Bool
  | .hole, _ => true
  | .var i, .var j => i == j
  | .lam b, .lam t => b.fits t
  | .app f a, .app l r => f.fits l && a.fits r
  | _, _ => false

theorem shape_of_fits {tree : Tree} (fits : tree.fits t = true) (seen : tree.shape p = some s) :
    (Lambda.subtermAt (encode t) p).map AG.syntaxShape = some s := by
  induction tree generalizing t p s with
  | hole => cases p <;> contradiction
  | var i =>
    cases t <;> try contradiction
    obtain rfl := beq_iff_eq.mp fits
    cases p <;> first | exact seen | contradiction
  | lam b ih =>
    cases t <;> try contradiction
    rename_i body
    cases p with
    | nil => exact seen
    | cons d p => cases d <;> first | exact ih (t := body) (p := p) fits seen | contradiction
  | app f a ihf iha =>
    cases t <;> try contradiction
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp fits
    cases p with
    | nil => exact seen
    | cons d p => cases d <;> first | exact ihf (p := p) l seen | exact iha (p := p) r seen | contradiction

variable {K : Type} [DecidableEq K] {keys : Nat → Option K} {c : Cursor K}

/-- Finishing this finite traversal decides every path at every larger fuel,
    even when the whole-root decoder is permanently stuck on this state. -/
theorem stable (done_ : snapshot g keys depth c = some tree) (more : depth ≤ k) :
    read g keys k c = tree.term? ∧ ∀ p, probe g keys k c p = tree.shape p := by
  induction depth generalizing k c tree with
  | zero => contradiction
  | succ depth ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have bound := Nat.le_of_succ_le_succ more
    cases step : visit g keys c with
    | none =>
      have eq : some Tree.hole = some tree := by simpa [snapshot,step] using done_
      cases eq
      refine ⟨by simp [LineageRootObservation.read,step,Tree.term?],fun p => ?_⟩
      cases p with
      | nil => simp [probe,step,Tree.shape]
      | cons d p => cases d <;> simp [probe,step,Tree.shape]
    | some v =>
      cases v with
      | var i =>
        have eq : some (Tree.var i) = some tree := by simpa [snapshot,step] using done_
        cases eq
        refine ⟨by simp [LineageRootObservation.read,step,Tree.term?],fun p => ?_⟩
        cases p with
        | nil => simp [probe,step,Tree.shape]
        | cons d p => cases d <;> simp [probe,step,Tree.shape]
      | hop u =>
        obtain ⟨res,paths⟩ := ih (by simpa [snapshot,step] using done_) bound
        exact ⟨by simpa [LineageRootObservation.read,step] using res,fun p => by simpa [probe,step] using paths p⟩
      | lam b =>
        obtain ⟨body,ok,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [snapshot,step] using done_)
        obtain ⟨res,paths⟩ := ih ok bound
        refine ⟨by simp [LineageRootObservation.read,step,Tree.term?,res],fun p => ?_⟩
        cases p with
        | nil => simp [probe,step,Tree.shape]
        | cons d p => cases d <;> simp [probe,step,Tree.shape,paths]
      | app f a =>
        have seq : (snapshot g keys depth f).bind (fun l => (snapshot g keys depth a).map (Tree.app l)) = some tree := by
          simpa [snapshot,step,Option.bind_map] using done_
        obtain ⟨l,okL,rest⟩ := Option.bind_eq_some_iff.mp seq
        obtain ⟨r,okR,rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨left,fn⟩ := ih okL bound
        obtain ⟨right,arg⟩ := ih okR bound
        refine ⟨by simp [LineageRootObservation.read,step,Tree.term?,left,right],fun p => ?_⟩
        cases p with
        | nil => simp [probe,step,Tree.shape]
        | cons d p => cases d <;> simp [probe,step,Tree.shape,fn,arg]

/-- Forgetting the blocked branches succeeds exactly when the original
    whole-root reader succeeds, at the same fuel and with the same term. -/
theorem decode_snapshot (k : Nat) (c : Cursor K) :
    (snapshot g keys k c).bind Tree.term? = read g keys k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    cases step : visit g keys c with
    | none => simp [snapshot,LineageRootObservation.read,step,Tree.term?]
    | some layer =>
      cases layer with
      | var i => simp [snapshot,LineageRootObservation.read,step,Tree.term?]
      | hop u => simpa only [snapshot,LineageRootObservation.read,step] using ih u
      | lam b =>
        simp only [snapshot,LineageRootObservation.read,step,← ih b]
        cases snapshot g keys k b <;> rfl
      | app f a =>
        simp only [snapshot,LineageRootObservation.read,step,← ih f,← ih a]
        cases snapshot g keys k f with
        | none => rfl
        | some l =>
          cases snapshot g keys k a with
          | some r => rfl
          | none => simp

theorem covers_iff [Graph.FiniteNames B] {target : AG.ActualNet B}
    (matching : AG.Matches target.net root (encode t)) :
    LampingTerminalPaths.Covers g keys c target root ↔
      ∃ k tree, snapshot g keys k c = some tree ∧ tree.term? = some t := by
  rw [LampingTerminalPaths.covers_iff_read matching]
  simp only [← decode_snapshot,Option.bind_eq_some_iff]

/-- For the reference observer that retains lineage keys, this is the
    original terminal observation at a reachable state, with the blocked
    branches represented explicitly. It also holds on nonterminal states. -/
theorem observes_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) n (refInit A t) r) :
    LineageRootObservation.observation.denotes r v ↔ ∃ k tree,
      snapshot r.net (LampingTerminalPaths.referenceKeys r) k (LampingTerminalPaths.rootCursor _) = some tree ∧
      tree.term? = some v := by
  have input := LineageRootObservation.input_of_steps ct pre
  simp only [← Option.bind_eq_some_iff,decode_snapshot]
  unfold LampingTerminalPaths.referenceKeys
  simp [LineageRootObservation.observation,LineageRootObservation.atFuel,LineageRootObservation.requests?,
    LampingTerminalPaths.rootCursor,input]

/-- An exact alternative statement of reference correctness for this reader.
    Partial observations suffice for a mid-run query; at a whole-net halt,
    the finite snapshot must have a complete term and a Lamping witness. -/
theorem reference_iff (o : Oracle) :
    LampingReadingSpec.ReferenceCorrect o LineageRootObservation.observation ↔
      LampingReadingSpec.Respects o ∧
      (∀ {A t n r}, t.Closed → Schedule.Steps (RefStep o) n (refInit A t) r → Schedule.Terminal (RefStep o) r →
        ∃ k tree v, snapshot r.net (LampingTerminalPaths.referenceKeys r) k (LampingTerminalPaths.rootCursor _) = some tree ∧
          tree.term? = some v ∧ LampingProjection.LampingResult t v) ∧
      LampingFrozenCompleteness.ExpansionClosed o := by
  rw [LampingReadingSpec.referenceCorrect_iff]
  constructor
  · rintro ⟨fans,terminal,expand⟩
    refine ⟨fans,fun ct pre stop => ?_,expand⟩
    obtain ⟨v,obs,res⟩ := terminal ct pre stop
    obtain ⟨k,tr,seen,full⟩ := (observes_iff ct pre).mp obs
    exact ⟨k,tr,v,seen,full,res⟩
  · rintro ⟨fans,terminal,expand⟩
    refine ⟨fans,fun ct pre stop => ?_,expand⟩
    obtain ⟨k,tr,v,seen,full,res⟩ := terminal ct pre stop
    exact ⟨v,(observes_iff ct pre).mpr ⟨k,tr,seen,full⟩,res⟩

theorem owner_at (done_ : snapshot g keys depth c = some tree) (fits : tree.fits t = true)
    (visible : tree.shape (v.map direction) = some s) (more : depth ≤ k) :
    NativeBindingProbe.owner g keys k c v = Source.binderAt t v :=
  NativeBindingProbe.owner_of_shape (((stable done_ more).2 _).trans (visible.trans (shape_of_fits fits visible).symm))

theorem owner_iff (done_ : snapshot g keys depth c = some tree) (fits : tree.fits t = true)
    (visible : tree.shape (v.map direction) = some s) :
    (∃ k, NativeBindingProbe.owner g keys k c v = some b) ↔ Source.binderAt t v = some b := by
  constructor
  · rintro ⟨k,hit⟩
    exact (owner_at done_ fits visible (Nat.le_max_left depth k)).symm.trans
      (NativeBindingProbe.owner_mono hit (Nat.le_max_right depth k))
  · intro bound
    exact ⟨depth,(owner_at done_ fits visible (Nat.le_refl _)).trans bound⟩

theorem never_reads (done_ : snapshot g keys depth c = some tree) (hole : tree.term? = none) (k : Nat) :
    read g keys k c = none := by
  cases eq : read g keys k c with
  | none => rfl
  | some t =>
    have hit := LineageRootObservation.read_mono eq (Nat.le_max_left k depth)
    rw [(stable done_ (Nat.le_max_right k depth)).1,hole] at hit
    contradiction

private theorem visit_congr {other : Nat → Option K}
    (agree : ∀ n, RootRequestAgreement.Queried g n → keys n = other n) (c : Cursor K) :
    visit g keys c = visit g other c := by
  cases step : Readback.view g c.sink <;> simp only [visit,step]
  case follow e =>
    cases e with
    | pin => rfl
    | port n j => cases j with
      | zero => simp only [agree n (.inl ⟨_,step⟩)]
      | succ => rfl
  case stuck =>
    cases wire : Readback.mate g c.sink with
    | none => rfl
    | some e => cases e with
      | pin => rfl
      | port n j => cases j with
        | succ => rfl
        | zero =>
          by_cases tag : Readback.label g n = some .dupPos
          · simp only [agree n (.inr tag)]
          · simp [tag,guard,failure]

/-- On every finite execution of the grouped machine the history-derived
    keys and the records on the actual fans expose exactly the same partial
    tree, for any cursor, including states with multiple COMM steps. -/
theorem physical_prefix (ct : t.Closed)
    (run : Schedule.Trace GroupedReferenceProjection.Framed fs (GroupedRequestMachine.init A t) raw)
    (fuel : Nat) (c : Cursor GroupedStackOrder.Key) :
    snapshot (GroupedRequestMachine.erase raw) (ResidualRequestAlignment.keyAt ⟨GroupedRequestMachine.erase raw,fs.reverse⟩) fuel c =
      snapshot (GroupedRequestMachine.erase raw) (GroupedStackOrder.keyAt raw) fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ k ih =>
    simp only [snapshot,visit_congr (fun n look => (ResidualRequestAlignment.queried ct run look).symm) c]
    cases visit (GroupedRequestMachine.erase raw) (GroupedStackOrder.keyAt raw) c with
    | none => rfl
    | some v => cases v <;> simp only [ih]

theorem physical_probe (ct : t.Closed)
    (run : Schedule.Trace GroupedReferenceProjection.Framed fs (GroupedRequestMachine.init A t) raw)
    (fuel : Nat) (c : Cursor GroupedStackOrder.Key) (p : Lambda.Path) :
    probe (GroupedRequestMachine.erase raw) (ResidualRequestAlignment.keyAt ⟨GroupedRequestMachine.erase raw,fs.reverse⟩) fuel c p =
      probe (GroupedRequestMachine.erase raw) (GroupedStackOrder.keyAt raw) fuel c p := by
  induction fuel generalizing c p with
  | zero => rfl
  | succ k ih =>
    simp only [probe,visit_congr (fun n look => (ResidualRequestAlignment.queried ct run look).symm) c]
    cases visit (GroupedRequestMachine.erase raw) (GroupedStackOrder.keyAt raw) c with
    | none => rfl
    | some v => cases v <;> cases p with
      | nil => simp only [ih]
      | cons d p => cases d <;> simp only [ih]

/-- Only the requested access needs to finish. An independently labelled
    Lamping path with the same syntax word and endpoint observation then
    determines the binder for this native query. -/
theorem owner_of_access [Graph.FiniteNames B] {target : AG.ActualNet B}
    (matching : AG.Matches target.net root (encode t)) (access : AG.RootAccess target.net root)
    (word : AG.accessWord target.net access.val = v.map direction) (observed : AG.Observes target.net access.val shape)
    (native : probe g keys k c (v.map direction) = some shape) :
    NativeBindingProbe.owner g keys k c v = some b ↔ ∃ es, LampingBindingCursor.LexicalLoop target.net root v b es := by
  rw [← LampingBindingCursor.binding_iff matching]
  obtain ⟨f,corr,_⟩ := matching
  obtain ⟨pos,node,atNode,seen⟩ := corr access
  have sub : Lambda.subtermAt (encode t) (v.map direction) = some node := (pos.symm.trans word) ▸ atNode
  have same := AG.Observes.unique target.net observed seen
  rw [NativeBindingProbe.owner_of_shape (t := t) (native.trans (by simp only [sub,Option.map_some,same]))]

/-- Every report supplies its own finite source replay and reachable Lamping
    graph. All visible addresses on a compatible partial native read can be
    used immediately, including tests for the wrong proposed binder. -/
theorem report (ct : t.Closed) (observed : LampingContactReadings.Observed t r pos neg cells) :
    ∃ name, ∃ ports : LampingContactReadings.Ports, ∃ ps u, ∃ target : AG.ActualNet (AG.Boundary (encode t)),
      ProducerBindingTransport.key r pos neg = some name ∧
      FiniteSourceHistory.run (FiniteSourceHistory.initial t) ps = some u ∧ t.Reduces u.erase ∧
      AG.GraphReachable (AG.ActualNet.initial (encode t)) target ∧
      AG.Matches target.net (.inl ()) (encode u.erase) ∧
      (∀ i j, (cells i j).isSome = ports.ready r.initialNet name i j) ∧
      (∀ i j v b, (∃ ws, cells i j = some ws ∧ (v,b) ∈ ws) ↔
        (∃ es, LampingBindingCursor.LexicalLoop target.net (.inl ()) v b es) ∧ ports.admits r.initialNet name i j v b) ∧
      ∀ {J : Type} [DecidableEq J] {keys : Nat → Option J} {c : Cursor J} {g depth tree},
        snapshot g keys depth c = some tree → tree.fits u.erase = true →
        ∀ {v shape}, tree.shape (v.map direction) = some shape → ∀ i j b k, depth ≤ k →
          ((∃ ws, cells i j = some ws ∧ (v,b) ∈ ws) ↔
            NativeBindingProbe.owner g keys k c v = some b ∧ ports.admits r.initialNet name i j v b) := by
  obtain ⟨name,ports,target,id,reached,mask,rows⟩ := LampingContactReadings.graph_ready ct observed
  obtain ⟨ps,u,source,red,matched⟩ := NativeContactReadings.project_from ct (Lambda.Labelled.erase_initLabels _) reached
  refine ⟨name,ports,ps,u,target,id,source,red,reached,matched,mask,rows,?_⟩
  intro J inst keys c g depth tree done_ fits v shape vis i j b k more
  rw [owner_at done_ fits vis more,rows,← LampingBindingCursor.binding_iff matched]

end S8S10.PortOrigin.PartialBindingPaths
