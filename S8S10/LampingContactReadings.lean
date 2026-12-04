import S8S10.LampingLinearContract

namespace S8S10.PortOrigin.LampingContactReadings

open Lamping
open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (initial step)
open ProducerBindingTransport (Key key)
open LampingProjection (encode)
open LampingPrefixMeaning (Fits)
open LampingPrefixObservation (Cells)

abbrev Table := Cells (Addr × Addr)

/-- All four readings retain the original port names. A derivation supplies
    a table of lexical edges, independently of any proposed patch. -/
inductive Report (t : Term) (g : Net Tag) (pair : Key) : Table → Prop where
  | producers {mid} {past : Lambda.ParallelHistory (encode t) mid} {s xs}
      (complete : Lambda.CompleteDerivation past) (read : LampingJoinedPorts.ReadsAt past g s pair xs) :
      Report t g pair xs
  | initialCut {pins cut next} (found : LampingCommonCut.ports g pair = some pins)
      (common : pins.commonCut t = some cut) (fire : step (initial t) cut = some next) :
      Report t g pair (pins.rows t next)
  | relocated {xs} (read : LampingResidualSocketMeaning.Observed t g pair xs) : Report t g pair xs
  | linear {xs} (read : LampingLinearPrefix.Observed t g pair xs) : Report t g pair xs

def Observed (t : Term) (r : RefState) (p n : Nat) (xs : Table) : Prop :=
  ∃ pair, key r p n = some pair ∧ Report t r.initialNet pair xs

theorem of_reference (h : LampingPrefixMeaning.ReferenceTable t r p n xs) : Observed t r p n xs := by
  obtain ⟨pair,named,_,_,_,whole,read⟩ := h
  exact ⟨pair,named,.producers whole read⟩

/-- When neither socket relocation nor an initial linear contraction is
    possible, the two producer histories exhaust the reference readings. -/
theorem only_producers (named : key r p n = some pair) (pins : LampingCommonCut.ports r.initialNet pair = none)
    (pivots : (FiniteSourceHistory.redexAddresses (initial t)).all (fun cut => (LampingLinearPrefix.pivot t cut).isNone) = true) :
    Observed t r p n xs ↔ LampingPrefixMeaning.ReferenceTable t r p n xs := by
  refine ⟨?_,of_reference⟩
  rintro ⟨other,id,h⟩
  cases Option.some.inj (named.symm.trans id)
  cases h with
  | producers whole read => exact ⟨pair,named,_,_,_,whole,read⟩
  | initialCut found _ _ => rw [pins] at found; contradiction
  | relocated h => obtain ⟨_,found,_⟩ := h; rw [pins] at found; contradiction
  | linear h =>
    obtain ⟨_,_,_,found⟩ := h
    obtain ⟨raw,cut,_⟩ := Option.bind_eq_some_iff.mp found
    have mem := FiniteSourceHistory.mem_redexAddresses.mpr ⟨_,(LampingLinearPrefix.pivot_spec cut).1⟩
    have none := List.all_eq_true.mp pivots _ mem
    simp [cut] at none

theorem observed_at_same (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep o') k' (refInit A t) u)
    (same : ProducerBindingTransport.Same r p n u a b) :
    Observed t r p n = Observed t u a b := by
  obtain ⟨pair,one,two⟩ := same
  funext xs
  simp only [Observed,one,two,RefState.initialNet_of_steps left,RefState.initialNet_of_steps right]

/-- Filters on source occurrences used by the four readings. The optional
    region restricts a relocated cut to the subtree developed in its family. -/
inductive Ports where
  | cut (region : Option Addr) (pins : LampingCommonCut.Ports) (before next : Marked)
  | histories (before left right : Marked) (xs ys : List Addr)

def Ports.admits (g : Net Tag) (pair : Key) : Ports → Bool → Bool → Addr → Addr → Prop
  | .cut region pins before next, i,j,v,_ =>
    (∀ cut ∈ region, cut <+: v) ∧ LampingSocketAccess.Selects (pins.pos.get i) before next v ∧
      LampingSocketAccess.Selects (pins.neg.get j) before next v
  | .histories s u z xs ys,i,j,v,b => LampingRootFanBindings.AdmittedByPorts g pair s u z xs ys i j v b

/-- A cut already contains all four decoded pins. For joined histories
    a cell also needs its own two ports and a common endpoint of replay. -/
def Ports.ready (seed : Net Tag) (pair : Key) : Ports → Bool → Bool → Bool
  | .cut .., _, _ => true
  | .histories s u z xs ys, i, j =>
    (LampingProducerPorts.positive seed u pair.1 i).isSome &&
    (LampingProducerPorts.negative seed s z pair.2 j).isSome &&
    ((FiniteSourceHistory.run (initial u.erase) xs).any fun a =>
      (FiniteSourceHistory.run (initial z.erase) ys).any fun b => a.erase == b.erase)

private theorem ready_join (found : LampingJoinedPorts.events seed s pair = some ((p,u),(q,z))) :
    (LampingJoinedPorts.table seed s pair xs ys i j).isSome = (Ports.histories s u z xs ys).ready seed pair i j := by
  cases lp : LampingProducerPorts.positive seed u pair.1 i <;> cases np : LampingProducerPorts.negative seed s z pair.2 j <;>
    simp [LampingJoinedPorts.table,found,lp,np,Ports.ready]
  cases FiniteSourceHistory.run (initial u.erase) xs <;> cases FiniteSourceHistory.run (initial z.erase) ys <;> simp
  rename_i a b
  by_cases eq : a.erase = b.erase <;> simp [eq,guard,failure]

private theorem relocated_ready (h : LampingResidualSocketMeaning.Observed t seed pair cells) (i j : Bool) :
    (cells i j).isSome = true := by
  obtain ⟨_,_,_,_,obs⟩ := h
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp obs
  obtain ⟨w,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  rfl

/-- All four cells of one observation have a common reachable Lamping
    graph. The branch filter comes from the source ports and histories. -/
theorem graph_ready (ct : t.Closed) (h : Observed t r p n cells) :
    ∃ pair ports, ∃ g : AG.ActualNet (AG.Boundary (encode t)), key r p n = some pair ∧
      AG.GraphReachable (AG.ActualNet.initial (encode t)) g ∧
      (∀ i j, (cells i j).isSome = ports.ready r.initialNet pair i j) ∧ ∀ i j v b,
        (∃ ws, cells i j = some ws ∧ (v,b) ∈ ws) ↔
          (∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) v b edges) ∧
          Ports.admits r.initialNet pair ports i j v b := by
  obtain ⟨pair,named,read⟩ := h
  cases read with
  | producers whole read =>
    have ref : LampingPrefixMeaning.ReferenceTable t r p n _ := ⟨pair,named,_,_,_,whole,read⟩
    obtain ⟨other,s,_,u,_,z,xs,ys,g,id,ev,reachable,eq,cells⟩ := LampingRootFanBindings.reference_loops ref
    exact ⟨other,.histories s u z xs ys,g,id,reachable,fun i j => eq ▸ ready_join ev,cells⟩
  | @initialCut pins cut next found common fire =>
    obtain ⟨g,_,_,tr,matching⟩ := LampingProjection.realize_first ct fire
    refine ⟨pair,.cut none pins (initial t) next,g,named,⟨_,tr⟩,fun _ _ => rfl,?_⟩
    intro i j v b
    have side (pin : PropagatedSocket.Socket) : (v,b) ∈ PropagatedSocket.wires (initial t) next pin ↔
        Source.binderAt next.erase v = some b ∧ LampingSocketAccess.Selects pin (initial t) next v :=
      PropagatedSocket.mem_wires
    simp only [LampingCommonCut.Ports.rows,Option.some.injEq,exists_eq_left',List.mem_filter,
      List.contains_iff_mem,side,Ports.admits,← LampingBindingCursor.binding_iff matching]
    simp [and_assoc,and_left_comm,and_comm]
  | relocated read =>
    obtain ⟨_,s,w,g,_,_,_,_,_,reachable,rows⟩ := LampingResidualSocketMeaning.graph ct named read
    refine ⟨pair,.cut (some w.cut) w.pins (initial s.erase) w.next,g,named,reachable,relocated_ready read,?_⟩
    intro i j v b
    simpa [Ports.admits,and_assoc,and_comm,and_left_comm] using rows i j v b
  | linear read =>
    obtain ⟨_,_,_,s,_,u,_,z,xs,ys,g,_,_,_,ev,_,_,reachable,eq,rows⟩ := LampingLinearPrefix.graph_table ct read
    exact ⟨pair,.histories s u z xs ys,g,named,reachable,fun i j => eq ▸ ready_join ev,rows⟩

theorem graph (ct : t.Closed) (h : Observed t r p n cells) :
    ∃ pair ports, ∃ g : AG.ActualNet (AG.Boundary (encode t)), key r p n = some pair ∧
      AG.GraphReachable (AG.ActualNet.initial (encode t)) g ∧ ∀ i j v b,
        (∃ ws, cells i j = some ws ∧ (v,b) ∈ ws) ↔
          (∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) v b edges) ∧
          Ports.admits r.initialNet pair ports i j v b := by
  obtain ⟨pair,ports,g,named,path,_,rows⟩ := graph_ready ct h
  exact ⟨pair,ports,g,named,path,rows⟩

/-- Compatibility with every resolved cell of every available reading.
    A missing report contributes no information about the two rewrites. -/
def Allows (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  ∀ xs, Observed t r p n xs → Fits xs d

theorem allows_at_same (left : Schedule.Steps (RefStep o) k (refInit A t) r)
    (right : Schedule.Steps (RefStep o') k' (refInit A t) u)
    (same : ProducerBindingTransport.Same r p n u a b) :
    Allows t r p n = Allows t u a b := by
  funext d
  simp only [Allows,observed_at_same left right same]

/-- Each piece of negative evidence also names the source observation
    that returned an empty list. A failed lookup cannot rule out a patch. -/
def CellEvidence (t : Term) (r : RefState) (p n : Nat) (i j occupied : Bool) : Prop :=
  ∃ xs ws, Observed t r p n xs ∧ xs i j = some ws ∧ (!ws.isEmpty) = occupied

private theorem binding_of_cell {xs : Table} (found : xs i j = some ws) :
    BindingChoice.binding xs i j ↔ (!ws.isEmpty) = true := by simp [BindingChoice.binding,found]

theorem allows_iff_cells :
    Allows t r p n d ↔ ∀ i j occupied, CellEvidence t r p n i j occupied →
      Patch.supports d i j = occupied := by
  constructor
  · rintro allow i j _ ⟨xs,ws,seen,found,rfl⟩
    have h := (allow xs seen i j (by simp [found])).trans (binding_of_cell found)
    cases bit : Patch.supports d i j <;> cases ws <;> simp_all
  · intro all xs seen i j has
    obtain ⟨ws,found⟩ := Option.isSome_iff_exists.mp has
    rw [binding_of_cell found,all i j _ ⟨xs,ws,seen,found,rfl⟩]

def EmptyDiagonal (t : Term) (r : RefState) (p n : Nat) : Prop :=
  ∃ i, CellEvidence t r p n i i false

def OffDiagonal (t : Term) (r : RefState) (p n : Nat) (occupied : Bool) : Prop :=
  ∃ i j, i ≠ j ∧ CellEvidence t r p n i j occupied

theorem allows_iff :
    Allows t r p n d ↔ ¬ EmptyDiagonal t r p n ∧ ¬ OffDiagonal t r p n d := by
  rw [allows_iff_cells]
  constructor
  · intro all
    refine ⟨?_,?_⟩
    · rintro ⟨i,found⟩
      have eq := all i i false found
      cases d <;> simp [Patch.supports_ann,Patch.supports_comm] at eq
    · rintro ⟨i,j,ne,found⟩
      have eq := all i j d found
      cases d <;> simp [Patch.supports_ann,Patch.supports_comm,ne] at eq
  · rintro ⟨diag,off⟩ i j b ev
    by_cases eq : i = j
    · subst j
      cases b with
      | false => exact (diag ⟨_,ev⟩).elim
      | true => cases d <;> simp [Patch.supports_ann,Patch.supports_comm]
    · have ne : b ≠ d := fun e => off ⟨i,j,eq,e ▸ ev⟩
      cases d <;> cases b <;> simp_all [Patch.supports_ann,Patch.supports_comm]

/-- A contradiction has a finite witness: one empty diagonal, or two
    off-diagonal observations of opposite occupancy, possibly on different
    legal source histories and supplied by different readings. -/
theorem no_choice_iff :
    (¬ ∃ d, Allows t r p n d) ↔ EmptyDiagonal t r p n ∨
      (OffDiagonal t r p n true ∧ OffDiagonal t r p n false) := by
  classical
  simp only [Bool.exists_bool,allows_iff]
  by_cases diag : EmptyDiagonal t r p n <;> simp [diag,and_comm]

theorem both_choices_iff :
    (Allows t r p n true ∧ Allows t r p n false) ↔
      ¬ EmptyDiagonal t r p n ∧ ¬ OffDiagonal t r p n true ∧ ¬ OffDiagonal t r p n false := by
  simp only [allows_iff]
  grind only

theorem unique_choice_iff :
    (∀ e, Allows t r p n e ↔ e = d) ↔ Allows t r p n d ∧ OffDiagonal t r p n (!d) := by
  classical
  cases d <;> simp only [Bool.forall_bool,allows_iff,Bool.not_false,Bool.not_true] <;> grind only

/-- Every fixed answer of the earlier, ordered decoder has a concrete
    full table among these readings. Other readings may add constraints. -/
theorem witness_of_verdict (h : LampingLinearContract.verdict t r p n = some d) :
    ∃ xs, Observed t r p n xs ∧ BindingChoice.select xs = some d := by
  rcases LampingLinearContract.verdict_source h with old | ⟨pair,named,cert,_⟩
  · rcases LampingBindingContract.verdict_source old with table | ⟨pair,named,common | compatible⟩
    · obtain ⟨⟨xs,read,pick⟩,_⟩ := table
      exact ⟨xs,of_reference read,pick⟩
    · unfold LampingContactAudit.common at common
      split at common <;> try contradiction
      obtain ⟨pins,hp,cut,hc,next,fire,pick⟩ :
          ∃ pins, LampingCommonCut.ports r.initialNet pair = some pins ∧ ∃ cut, pins.commonCut t = some cut ∧
          ∃ next, step (initial t) cut = some next ∧ BindingChoice.select (pins.rows t next) = some d := by
        obtain ⟨pins,hp,rest⟩ := Option.bind_eq_some_iff.mp common
        obtain ⟨cut,hc,rest⟩ := Option.bind_eq_some_iff.mp rest
        exact ⟨pins,hp,cut,hc,Option.bind_eq_some_iff.mp rest⟩
      exact ⟨_,⟨pair,named,.initialCut hp hc fire⟩,pick⟩
    · obtain ⟨xs,read,pick⟩ := compatible.1.1
      exact ⟨xs,⟨pair,named,.relocated read⟩,pick⟩
  · obtain ⟨xs,read,pick⟩ := cert.1
    exact ⟨xs,⟨pair,named,.linear read⟩,pick⟩

theorem agrees_with_verdict (h : LampingLinearContract.verdict t r p n = some d) (allow : Allows t r p n e) :
    e = d := by
  obtain ⟨xs,seen,select⟩ := witness_of_verdict h
  exact LampingPrefixMeaning.unique_of_select select (allow xs seen)

end S8S10.PortOrigin.LampingContactReadings
