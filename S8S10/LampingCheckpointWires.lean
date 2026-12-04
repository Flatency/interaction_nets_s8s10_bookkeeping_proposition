import S8S10.HistoryWireReference

namespace S8S10.PortOrigin.LampingCheckpointWires

open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (initial run step)
open VariableCopyBirth (Var From)
open SourceCopyOwner (copiedOwner)
open VariablePortReference (owner Ports)
open LampingProjection (AccessBinds encode)

/-- Read a variable and its candidate binder at a graph checkpoint. The marks
    are located separately, before testing the graph access. -/
def seed (s : Marked) (access : Addr → Addr → Prop) (x b : Mark) : Prop :=
  ∃ v a, RepeatedSource.markAt s v = some x ∧ RepeatedSource.markAt s a = some b ∧ access v a

abbrev Wires := Mark → Mark → Prop

/-- Carry a wire past a source substitution. A surviving mark must still
    occur as a variable. A newly copied mark must come from an actual use
    of the redex binder and an actual variable in its argument. Neither
    case reads the binder of the resulting variable. -/
def carry (s : Marked) (cut : Addr) (u : Marked) (w : Wires) (x b : Mark) : Prop :=
  (Var u x ∧ w x b) ∨ ∃ m y a, From s cut m y ∧ w y a ∧
    x = Lineage.inserted m y ∧ b = copiedOwner m a

def after (w : Wires) (s : Marked) : List Addr → Wires
  | [] => w
  | c :: cs => fun x b => ∃ u, step s c = some u ∧ after (carry s c u w) u cs x b

private theorem exists_owner (ct : t.Closed) (ran : run (initial t) ps = some s)
    (has : Var s x) : ∃ b, owner s x = some b := by
  obtain ⟨h,real,rfl⟩ := SourceVariableHistory.complete ran has
  obtain ⟨b,_,edge⟩ := real.sound ct
  exact ⟨b,edge⟩

private theorem var_of_owner (ran : run (initial t) ps = some s) (edge : owner s x = some b) : Var s x := by
  obtain ⟨p,a,leaf,_,lex⟩ := (VariablePortReference.owner_iff ran).mp edge
  obtain ⟨_,rest,rfl,obj,var_⟩ := LexicalSubterm.binder_iff.mp lex
  exact VariableCopyBirth.var_iff.mpr ⟨_,_,leaf,(LampingProjection.descend obj (.body :: rest)).trans var_⟩

theorem carry_iff (ct : t.Closed) (ran : run (initial t) ps = some s) (fire : step s c = some u)
    (known : ∀ y a, w y a ↔ owner s y = some a) :
    carry s c u w x b ↔ owner u x = some b := by
  have end_ : run (initial t) (ps ++ [c]) = some u := by simp [FiniteSourceHistory.run_append,ran,run,fire]
  have kept {y a} (old : Var s y) (next : owner u y = some a) : owner s y = some a := by
    obtain ⟨v,_,atY,_⟩ := VariableCopyBirth.var_iff.mp old
    exact SurvivingMarkedWires.owner_back ran (.cons fire (.refl _))
      (SurvivingMarkedWires.safe_here (SourceMarkWords.preserves
        (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)) (SourceMarkWords.word_mem atY)) next
  have copied {m y a} (birth : From s c m y) (edge : owner s y = some a) :
      owner u (Lineage.inserted m y) = some (copiedOwner m a) := by
    obtain ⟨_,_,_,_,_,_,_,redex,use,atM,atY,_⟩ := birth
    exact SourceCopyOwner.at_beta ran fire redex use atM atY edge
  constructor
  · rintro (⟨live,old⟩ | ⟨m,y,a,birth,old,rfl,rfl⟩)
    · obtain ⟨a,next⟩ := exists_owner ct end_ live
      have orig := (known _ _).mp old
      exact next.trans ((kept (var_of_owner ran orig) next).symm.trans orig)
    · exact copied birth ((known _ _).mp old)
  · intro edge
    have live := var_of_owner end_ edge
    rcases VariableCopyBirth.cases_step fire live with old | ⟨m,y,birth,rfl⟩
    · exact .inl ⟨live,(known _ _).mpr (kept old edge)⟩
    · obtain ⟨a,old⟩ := exists_owner ct ran (VariableCopyBirth.parent_var birth)
      exact .inr ⟨m,y,a,birth,(known _ _).mpr old,rfl,Option.some.inj (edge.symm.trans (copied birth old))⟩

theorem after_iff (ct : t.Closed) (ran : run (initial t) ps = some s) (suffix_ : run s qs = some u)
    (known : ∀ y a, w y a ↔ owner s y = some a) :
    after w s qs x b ↔ owner u x = some b := by
  induction qs generalizing ps s w with
  | nil => cases Option.some.inj suffix_; exact known _ _
  | cons c cs ih =>
    obtain ⟨v,fire,rest⟩ := Option.bind_eq_some_iff.mp suffix_
    have next : run (initial t) (ps ++ [c]) = some v := by simp [FiniteSourceHistory.run_append,ran,run,fire]
    simpa [after,fire] using ih next rest (fun _ _ => carry_iff ct ran fire known)

/-- Quantify the whole ordinary beta suffix *after* selecting a graph. In
    particular the suffix need not contract complete families. -/
theorem cell_iff (ct : t.Closed) (ran : run (initial t) ps = some s) (suffix_ : run s qs = some u)
    (match_ : ∀ v a, access v a ↔ Source.binderAt s.erase v = some a) (p : Ports) :
    (x,b) ∈ p.cell u i j ↔ p.contains i j x ∧ after (seed s access) s qs x b := by
  rw [VariablePortReference.mem_cell,after_iff ct ran suffix_]
  intro y a
  unfold seed
  simp only [match_,VariablePortReference.owner_iff ran]

def inputWire (t : Term) : Wires :=
  seed (initial t) (AccessBinds (Lamping.AG.ActualNet.initial (encode t)).net (.inl ()))

private theorem input_iff (ct : t.Closed) : inputWire t x b ↔ owner (initial t) x = some b := by
  have good := Lamping.AG.encode_closed_matches (encode t) ((LampingProjection.index_scoped t 0).mpr ct) 0
  have ran : run (initial t) [] = some (initial t) := rfl
  have edge (v a : Addr) : AccessBinds (Lamping.AG.ActualNet.initial (encode t)).net (.inl ()) v a ↔
      Source.binderAt t v = some a := LampingProjection.accessBinds_iff _ _ good
  simp only [inputWire,seed,edge,VariablePortReference.owner_iff ran,FiniteSourceHistory.initial_erase]

theorem input_cell (ct : t.Closed) (ran : run (initial t) qs = some u) (p : Ports) :
    (x,b) ∈ p.cell u i j ↔ p.contains i j x ∧ after (inputWire t) (initial t) qs x b := by
  rw [VariablePortReference.mem_cell,after_iff ct (ps := []) rfl ran (fun _ _ => input_iff ct)]

/-- Any actual upstream trace supplies the checkpoint. The projection
    is taken once, before quantifying ports, ordinary suffixes or wires. -/
theorem projected (ct : t.Closed)
    (g : Lamping.AG.ActualNet (Lamping.AG.Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase))
    (trace : Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial _) g steps) :
    ∃ ps s, run (initial t) ps = some s ∧
      ∀ qs u, run s qs = some u → ∀ (p : Ports) i j x b,
        ((x,b) ∈ p.cell u i j ↔ p.contains i j x ∧ after (seed s (AccessBinds g.net (.inl ()))) s qs x b) := by
  obtain ⟨_,_,s,_,_,ran,_,_,_,edges⟩ := LampingProjection.project ct g trace
  exact ⟨_,s,ran,fun _ _ hp p _ _ _ _ => cell_iff ct ran hp edges p⟩

/-- Start at an arbitrary replayable family prefix. One reachable graph
    supplies the original owners for all continuations and all ports,
    including ordinary reductions that stop between sibling copies. -/
theorem family_checkpoint (ct : t.Closed) (family : RepresentativePortReplay.FamilyScript t ps)
    (ran : run (initial t) ps = some s) :
    ∃ g : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode t)),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (encode t)) g ∧
      ∀ qs u, run s qs = some u → ∀ x b,
        (after (seed s (AccessBinds g.net (.inl ()))) s qs x b ↔ owner u x = some b) := by
  obtain ⟨v,h,complete,paths⟩ := family
  obtain ⟨z,replay_,end_⟩ := LampingProjection.replay_history h.derivation.valid
    (s := initial t) (by rw [FiniteSourceHistory.initial_erase])
  rw [paths,ran] at replay_
  cases Option.some.inj replay_
  have cl := (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨g,trace,_⟩ := LampingProducerPorts.replay cl complete
  obtain ⟨reach,matched⟩ := LampingMarkedWireCheck.replay_domain cl trace
  rw [← end_] at matched
  refine ⟨g,reach,fun _ _ suffix_ x b => after_iff ct ran suffix_ ?_⟩
  intro y a
  simp only [seed,LampingProjection.accessBinds_iff _ _ matched,VariablePortReference.owner_iff ran]

/-- On a decoded native site, every arm must be defined, including occurrences
    on an arm that has no intersection with the opposite side. The certificate
    below uses the original graph and the source suffix only. -/
def reports (D : VariablePortReference.Decoder) : SourceReportSchedules.Reports := fun t g k qs rows =>
  ∃ p u, D t g k = some p ∧ run (initial t) qs = some u ∧
    ∃ value, (∀ x ∈ p.all, ∃ b, after (inputWire t) (initial t) qs x b ∧ value x = some b) ∧
      HistoryWireReference.table p value = rows

theorem reports_iff (ct : t.Closed) :
    reports D t g k qs rows ↔ VariablePortReference.reports D t g k qs rows := by
  rw [← HistoryWireReference.reports_iff ct]
  apply exists_congr
  intro p
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  apply and_congr_right
  intro ran
  apply exists_congr
  intro value
  apply and_congr_left
  intro _
  have eq (x b) := (after_iff ct (ps := []) rfl ran (fun _ _ => input_iff ct) (x := x) (b := b)).trans
    (HistoryWireReference.edge_iff ct ran).symm
  constructor
  · intro ok x mem
    obtain ⟨b,edge,val⟩ := ok x mem
    obtain ⟨h,real,name,binding⟩ := (eq x b).mp edge
    exact ⟨h,b,real,name,binding,val⟩
  · intro ok x mem
    obtain ⟨h,b,real,name,binding,val⟩ := ok x mem
    exact ⟨b,(eq x b).mpr ⟨h,real,name,binding⟩,val⟩

open SourceTableSemantics (Reader Justifies Fires)
open SourceTableReference (paired)
open ReachableSourceReference (Represents closedInputs)
open SourceReportSchedules (reader)
open FirstPortReport (gated)

/-- Transport the *exact* schedule requirement together with the public
    BK predicate, for a fixed oracle, terminal observers and cost bound. -/
theorem transfer_justifies {R S : Reader} (same : ∀ {t : Term}, t.Closed → Justifies R t = Justifies S t)
    {o : Oracle} {B : Implementation L M} {I : Interpretation L M} {phys : Observer L M}
    {F : Cost.Bound} {obs : ReferenceObservation} :
    Represents R closedInputs o ∧ MeetsSpec (paired R) o B I phys F obs →
    Represents S closedInputs o ∧ MeetsSpec (paired S) o B I phys F obs := by
  rintro ⟨rep,adeq,rest⟩
  refine ⟨?_,⟨?_,adeq.initialWF,adeq.sound,adeq.frozenComplete⟩,rest⟩
  · intro A t ct fs r
    have eq : Fires R t = Fires S t := by unfold Fires; rw [same ct]
    rw [← eq]
    exact rep ct fs r
  · intro r p n A t k ct pre live
    have src := RefState.source_of_steps ct pre
    have eq : paired R r p n ↔ paired S r p n := by
      simp only [paired,src,Option.some.injEq,exists_eq_left',same ct]
    exact (adeq.answers ct pre live).trans eq

theorem transfer_closed {R S : Reader} (same : ∀ {t : Term}, t.Closed → R t = S t)
    {o : Oracle} {B : Implementation L M} {I : Interpretation L M} {phys : Observer L M}
    {F : Cost.Bound} {obs : ReferenceObservation} :
    Represents R closedInputs o ∧ MeetsSpec (paired R) o B I phys F obs →
    Represents S closedInputs o ∧ MeetsSpec (paired S) o B I phys F obs :=
  transfer_justifies (fun ct => by unfold Justifies; rw [same ct])

/-- Replacing the lexical lookup by an initial Lamping graph and ordinary
    source copies preserves both the obligations on the reference and the
    set of admissible local implementations. Keep the same native decoder
    and any independent evidence required to use it. -/
theorem specification_iff (D : VariablePortReference.Decoder) (eligible : Term → Net Tag → ProducerBindingTransport.Key → Prop)
    (o : Oracle) (B : Implementation L M) (I : Interpretation L M) (phys : Observer L M)
    (F : Cost.Bound) (obs : ReferenceObservation) :
    let G := reader (gated eligible (reports D))
    let S := reader (gated eligible (VariablePortReference.reports D))
    (Represents G closedInputs o ∧ MeetsSpec (paired G) o B I phys F obs) ↔
      (Represents S closedInputs o ∧ MeetsSpec (paired S) o B I phys F obs) := by
  have same {t : Term} (ct : t.Closed) :
      reader (gated eligible (reports D)) t = reader (gated eligible (VariablePortReference.reports D)) t := by
    funext r p n qs rows
    simp only [reader,gated,reports_iff ct]
  exact ⟨transfer_closed (fun ct => same ct),transfer_closed (fun ct => (same ct).symm)⟩

end S8S10.PortOrigin.LampingCheckpointWires
