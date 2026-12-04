import S8S10.BodyReturnDomain

namespace S8S10.PortOrigin.VariablePortReference

open Source (Addr binderAt)
open Development (Mark Marked)
open RepeatedSource (markAt)
open SourceMarkWords (address? code)
open FiniteSourceHistory (initial run)
open FanJointWitness (Cells)

/-- For a socket transporting a term, each arm identifies the variable
    occurrences it carries. Bindings are supplied by the source snapshot. -/
structure Ports where
  positive : Branches (List Mark)
  negative : Branches (List Mark)

def Ports.contains (p : Ports) (i j : Bool) (x : Mark) : Prop :=
  x ∈ p.positive.get i ∧ x ∈ p.negative.get j

def Ports.all (p : Ports) :=
  p.positive.first ++ p.positive.second ++ p.negative.first ++ p.negative.second

theorem Ports.mem_all_positive (p : Ports) (h : x ∈ p.positive.get i) : x ∈ p.all := by
  cases i <;> simp_all [Ports.all,Branches.get]

def owner (s : Marked) (x : Mark) : Option Mark := do
  let v ← address? s (code x)
  let b ← binderAt s.erase v
  markAt s b

def Covers (p : Ports) (s : Marked) := ∀ x ∈ p.all, (owner s x).isSome = true

def Ports.cell (p : Ports) (s : Marked) (i j : Bool) : List (Mark × Mark) :=
  (p.positive.get i).filterMap fun x =>
    if x ∈ p.negative.get j then (owner s x).map (x,·) else none

def observe (p : Ports) (s : Marked) : Cells := fun i j => some (p.cell s i j)

def observe? (p : Ports) (s : Marked) : Option Cells := do
  guard (p.all.all fun x => (owner s x).isSome)
  return observe p s

theorem observed (h : observe? p s = some rows) : Covers p s ∧ rows = observe p s := by
  unfold observe? at h
  cases ok : p.all.all (fun x => (owner s x).isSome) with
  | false => simp only [ok, Bool.false_eq_true, guard, ↓reduceIte] at h; contradiction
  | true => exact ⟨List.all_eq_true.mp ok,(by simpa [ok,guard] using h.symm)⟩

theorem mem_cell {p : Ports} : (x,b) ∈ p.cell s i j ↔ p.contains i j x ∧ owner s x = some b := by
  unfold Ports.cell Ports.contains
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨y,row,h⟩
    split at h <;> try contradiction
    rename_i col
    obtain ⟨a,bound,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact ⟨⟨row,col⟩,bound⟩
  · rintro ⟨⟨row,col⟩,bound⟩
    exact ⟨x,row,by simp [col,bound]⟩

theorem occupied (coverage : Covers p s) :
    BindingChoice.binding (observe p s) i j ↔ ∃ x, p.contains i j x := by
  change ((! (p.cell s i j).isEmpty) = true) ↔ _
  rw [Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨⟨x,b⟩,h⟩
    exact ⟨x,(mem_cell.mp h).1⟩
  · rintro ⟨x,h⟩
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (coverage _ (p.mem_all_positive h.1))
    exact ⟨(x,b),mem_cell.mpr ⟨h,hb⟩⟩

/-- For two complete observations of these arms, full wire agreement is
    equivalent to agreement on the lexical owner of each shared occurrence.
    The generic consistency theorem below only needs equality of support. -/
theorem wires_agree_iff {p : Ports} (cs : Covers p s) :
    (∀ i j x b, (x,b) ∈ p.cell s i j ↔ (x,b) ∈ p.cell z i j) ↔
      ∀ i j x, p.contains i j x → owner s x = owner z x := by
  constructor
  · intro h i j x common
    obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (cs x (p.mem_all_positive common.1))
    exact hit.trans ((mem_cell.mp ((h i j x b).mp (mem_cell.mpr ⟨common,hit⟩))).2.symm)
  · intro h i j x b
    rw [mem_cell,mem_cell]
    exact and_congr_right fun common => by rw [h i j x common]

abbrev Decoder := Term → Net Tag → ProducerBindingTransport.Key → Option Ports

def reports (ports : Decoder) : SourceReportSchedules.Reports := fun t g k xs out =>
  ∃ p s, ports t g k = some p ∧ run (initial t) xs = some s ∧ observe? p s = some out

theorem consistent (ports : Decoder) : SourceReportSchedules.Consistent (reports ports) := by
  rintro t g k a b ⟨_,l,⟨p,s,lp,_,lo⟩,ls⟩ ⟨_,r,⟨q,z,rp,_,ro⟩,rs⟩
  cases Option.some.inj (lp.symm.trans rp)
  obtain ⟨c,rfl⟩ := observed lo
  obtain ⟨d,rfl⟩ := observed ro
  have same : BindingChoice.binding (observe p s) = BindingChoice.binding (observe p z) :=
    funext fun i => funext fun j => propext ((occupied c).trans (occupied d).symm)
  exact ((BindingChoice.select_eq_some_iff ..).mp rs).2 a |>.mp (same ▸ (((BindingChoice.select_eq_some_iff ..).mp ls).2 a).mpr rfl)

open LampingProjection (AccessBinds encode)

private theorem lookup_sound (h : address? s (code x) = some v) : markAt s v = some x := by
  have ok := List.find?_some (p := fun p => (markAt s p).map code == some (code x)) h
  obtain ⟨y,atY,eq⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp ok)
  cases x with | mk origin copies =>
    cases y with | mk other past =>
      simp [code] at eq
      have split_ := congrArg List.reverse eq
      simp at split_
      obtain ⟨rfl,rfl⟩ := split_
      exact atY

theorem owner_iff (ran : run (initial t) xs = some s) :
    owner s x = some b ↔ ∃ v a, markAt s v = some x ∧ markAt s a = some b ∧ binderAt s.erase v = some a := by
  constructor
  · intro h
    obtain ⟨v,leaf,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,lex,bind⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨v,a,lookup_sound leaf,bind,lex⟩
  · rintro ⟨v,a,leaf,bind,lex⟩
    have free := SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run ran) (SourceMarkWords.initial_free _)
    simp [owner,SourceMarkWords.address_of_read free leaf,lex,bind]

/-- At a genuine source substitution an internal binder follows its copy;
    a captured variable still resolves to the enclosing binder.  Read the
    owner mark in the successor at that independently determined address. -/
theorem owner_after_copy (before : FiniteSourceHistory.Reach (initial t) s)
    (fire : FiniteSourceHistory.step s cut = some u)
    (redex : RepeatedLocalHistory.subtree s cut = some (.app app (.lam lam body) arg))
    (use : Source.subtermAt body.erase v = some (.var (v.count .body)))
    (useMark : markAt body v = some x) (leafMark : markAt arg q = some y)
    (old : binderAt s.erase (cut ++ .arg :: q) = some a) :
    owner u (Lineage.inserted x y) = markAt u
      (match binderAt arg.erase q with | some b => cut ++ (v ++ b) | none => a) := by
  have born := RepeatedLocalHistory.subtree_after_step fire
  simp only [RepeatedLocalHistory.contractumAt, redex] at born
  have leaf : markAt u (cut ++ (v ++ q)) = some (Lineage.inserted x y) := by
    rw [DynamicBinderPorts.under (b := Development.inst body arg) born,
      Development.mark_after_inst body arg v q x use useMark,leafMark]
    rfl
  obtain ⟨xs,ran⟩ := before.exists_run
  have after_ := FiniteSourceHistory.reach_of_run (s := initial t) (t := u) (ps := xs ++ [cut])
    (by simp [FiniteSourceHistory.run_append,ran,run,fire])
  have free := SourceMarkWords.preserves after_ (SourceMarkWords.initial_free _)
  cases e : binderAt arg.erase q <;>
    simp [owner,SourceMarkWords.address_of_read free leaf,LexicalSubterm.argument_owner_after fire redex use old,e]

/-- All wires, including negative membership, on every matching graph.
    Asking the graph which binder a source variable reaches is independent
    of reaching the same binder from another variable. -/
theorem graph_iff {p : Ports} {t : Term} (ran : run (initial t) xs = some s)
    {g : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode t))}
    (matched : Lamping.AG.Matches g.net (.inl ()) (encode s.erase)) :
    (x,b) ∈ p.cell s i j ↔ p.contains i j x ∧
      ∃ v a, markAt s v = some x ∧ markAt s a = some b ∧ AccessBinds g.net (.inl ()) v a := by
  rw [mem_cell,owner_iff ran]
  exact and_congr_right fun _ => exists_congr fun v => exists_congr fun a =>
    and_congr_right fun _ => and_congr_right fun _ => (LampingProjection.accessBinds_iff _ _ matched).symm

/-- For a finite complete-family script obtain the graph witness from the
    upstream replay theorem. There is no source normal-form assumption. -/
theorem graph_replay {t : Term} (ct : t.Closed) (family : RepresentativePortReplay.FamilyScript t xs)
    (ran : run (initial t) xs = some s) (p : Ports) :
    ∃ (g : Lamping.AG.ActualNet (Lamping.AG.Boundary (encode t))),
      Lamping.AG.GraphReachable (Lamping.AG.ActualNet.initial (encode t)) g ∧
      ∀ i j x b, (x,b) ∈ p.cell s i j ↔ p.contains i j x ∧
        ∃ v a, markAt s v = some x ∧ markAt s a = some b ∧ AccessBinds g.net (.inl ()) v a := by
  obtain ⟨v,h,complete,paths⟩ := family
  obtain ⟨z,run_,erased⟩ := LampingProjection.replay_history h.derivation.valid
    (s := initial t) (by rw [FiniteSourceHistory.initial_erase])
  rw [paths,ran] at run_
  cases Option.some.inj run_
  obtain ⟨g,replay,_⟩ := LampingProducerPorts.replay ((LampingProjection.index_scoped t 0).mpr ct) complete
  obtain ⟨reach,match_⟩ := LampingMarkedWireCheck.replay_domain ((LampingProjection.index_scoped t 0).mpr ct) replay
  exact ⟨g,reach,fun _ _ _ _ => graph_iff ran (erased ▸ match_)⟩

end S8S10.PortOrigin.VariablePortReference
