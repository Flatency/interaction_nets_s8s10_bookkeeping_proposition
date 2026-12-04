import S8S10.ReplicaWindow
import S8S10.ReplicaOperandBinding
import S8S10.ReplicaOperandContact

namespace S8S10.PortOrigin.ReplicaOperandWindow

open Source (Addr)
open ReplicaWindow (cut owner Data Evidence resolve resolve_iff)
open ReplicaOperandContact (Site)
open CompilerForkPath (arm)
open Compiler.CompiledForks (Origin)
open SocketCausality (Tree groups)
open Schedule (Steps Trace)

private def relative (cut : Addr) (xs : List Addr) :=
  xs.map (fun x => x.drop (cut.length + 2))

private theorem relative_arm (d : Origin) (b : Bool) (h : d.owner = cutAt ++ [.fn]) :
    relative cutAt (GroupedRequestMachine.absoluteUses d b) = arm d b := by
  simp [relative,ForkChainLabels.absolute_arm,h,List.map_map,Function.comp_def,List.append_assoc]

private def sides (g : Net Tag) (tree : Tree) (cut : Addr) : Option (Branches (List Addr)) := do
  return ⟨relative cut (← groups g tree false), relative cut (← groups g tree true)⟩

/-- The two current use partitions are read separately. Only the positive
    crossing supplies the selected column; the opposing LAPP copy supplies
    the independently located variable occurrence. -/
def table (g : Net Tag) (s : Site) (m : Data) (i j : Bool) := do
  let rows ← sides g s.positive (cut s.crossing)
  let cols ← sides g s.negative (cut s.crossing)
  ReplicaOperandBinding.probe m.afterBeta (cut s.crossing) (owner s.crossing) rows.get cols.get
    (arm m.parent.origin s.crossing.branch) (arm m.inner.origin s.column) s.variable i j

def Aligned (s : Site) (m : Data) (inside : Addr) : Prop :=
  arm m.inner.origin s.column = [inside] ∧
    s.variable = ((cut s.crossing ++ [.arg]) ++ owner s.crossing) ++ .body :: inside

theorem bindings (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (contact : ReplicaOperandContact.locate r p n = some s)
    (resolved : resolve r s.crossing = some m) (align : Aligned s m inside) :
    (∀ i j, table r.initialNet s m i j = some (if i = j then
      ReplicaOperandBinding.expected (cut s.crossing) (owner s.crossing) inside (arm m.child.origin i) else [])) ∧
    BindingChoice.select (table r.initialNet s m) = some true := by
  have e := resolve_iff.mp resolved
  obtain rfl : t = m.src := Option.some.inj ((RefState.source_of_steps ct pre).symm.trans e.source)
  have seed := (ReplicaOperandContact.seeds contact).2.2.1
  have shared (b) := ReplicaForkSearch.groups_of_lookup ct pre seed e.child b
  have atPos b := (ReplicaOperandContact.groups_at s r.initialNet b).1.trans (shared b)
  have atNeg b := (ReplicaOperandContact.groups_at s r.initialNet b).2.trans (shared b)
  let c := m.child.origin
  let partition : Branches (List Addr) := ⟨arm c false,arm c true⟩
  have ar : partition.get = arm c := by funext b; cases b <;> rfl
  have pos : sides r.initialNet s.positive (cut s.crossing) = some partition := by
    simp [sides,atPos,relative_arm _ _ e.fn,partition,c]
  have neg : sides r.initialNet s.negative (cut s.crossing) = some partition := by
    simp [sides,atNeg,relative_arm _ _ e.fn,partition,c]
  have read : table r.initialNet s m = ReplicaOperandBinding.probe m.afterBeta (cut s.crossing)
      (owner s.crossing) (arm c) (arm c) (arm m.parent.origin s.crossing.branch)
      (arm m.inner.origin s.column) s.variable := by
    funext i j
    simp [table,pos,neg,ar]
  obtain ⟨u,beta,cells,choice⟩ := ReplicaOperandBinding.compiled
    (ReplicaForkSearch.lookup_sound ct pre e.child).1 (ReplicaForkSearch.lookup_sound ct pre e.inner).1
    e.fn (e.object.trans e.arg) e.redex (ReplicaForkSearch.edge_sound ct pre e.parent e.child e.edge).2.2
    align.1 align.2
  obtain rfl : u = m.afterBeta := Option.some.inj (beta.symm.trans e.beta)
  exact ⟨read ▸ cells,read ▸ choice⟩

/-- Having even one complete cell certifies that the two original
    occurrence addresses agree. This is independent of the cell's wires. -/
private theorem aligned_of_cell (h : (table g s m i j).isSome) : ∃ inside, Aligned s m inside := by
  obtain ⟨_,cell⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨rows,_,cell⟩ := Option.bind_eq_some_iff.mp cell
  obtain ⟨cols,_,cell⟩ := Option.bind_eq_some_iff.mp cell
  unfold ReplicaOperandBinding.probe at cell
  split at cell <;> try contradiction
  rename_i inside atColumn
  obtain ⟨_,test,_⟩ := Option.bind_eq_some_iff.mp cell
  have eq : (((cut s.crossing ++ [.arg]) ++ owner s.crossing) ++ .body :: inside) = s.variable := by
    simp [guard,failure] at test
    simpa using test
  exact ⟨inside,atColumn,eq.symm⟩

def query (r : RefState) (p n : Nat) := do
  let s ← ReplicaOperandContact.locate r p n
  let m ← resolve r s.crossing
  BindingChoice.select (table r.initialNet s m)

def Covered (r : RefState) (p n : Nat) : Prop :=
  ∃ s m inside, ReplicaOperandContact.locate r p n = some s ∧ Evidence r s.crossing m ∧ Aligned s m inside

theorem query_iff (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    query r p n = some b ↔ Covered r p n ∧ b = true := by
  constructor
  · intro hit
    obtain ⟨s,contact,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨m,resolved,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨i,align⟩ := aligned_of_cell (((BindingChoice.select_eq_some_iff ..).mp hit).1 false false)
    exact ⟨⟨s,m,i,contact,resolve_iff.mp resolved,align⟩,
      Option.some.inj (hit.symm.trans (bindings ct pre contact resolved align).2)⟩
  · rintro ⟨⟨s,m,i,contact,e,align⟩,rfl⟩
    have resolved := resolve_iff.mpr e
    simp [query,contact,resolved,(bindings ct pre contact resolved align).2]

theorem retained (path : Trace (RefFire o) fs r u) (live : HistoryOracle.LiveFan r p n)
    (away : ∀ f ∈ fs, DisjointPair f.positiveId f.negativeId p n) : query u p n = query r p n := by
  simp only [query,ReplicaOperandContact.retained path live away,ReplicaWindow.resolve_retained path,
    RefState.initialNet_steps path.steps]

theorem sound (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (hit : query r p n = some b) : FrontCopyFanHistory.compareRequests r p n = b := by
  obtain ⟨⟨_,_,_,contact,_⟩,rfl⟩ := (query_iff ct pre).mp hit
  exact ReplicaOperandContact.physical ct pre live contact

end S8S10.PortOrigin.ReplicaOperandWindow
