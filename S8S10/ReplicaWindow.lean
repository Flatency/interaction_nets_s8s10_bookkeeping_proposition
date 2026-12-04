import S8S10.ReplicaContact
import S8S10.ReplicaForkSearch
import S8S10.ReplicaBinding

namespace S8S10.PortOrigin.ReplicaWindow

open Schedule (Steps Trace)
open Source (Addr subtermAt)
open FiniteSourceHistory (initial step)
open ForkChildReference (Fork)
open ReplicaContact (Site)
open CompilerForkPath (arm positions)
open Compiler.CompiledForks (rootLookup)

def cut (s : Site) := s.child.owner.dropLast
def owner (s : Site) := s.object.drop ((cut s).length + 1)

structure Data where
  parent : Fork
  child : Fork
  inner : Fork
  src : Term
  arg : Term
  afterBeta : Development.Marked

private def argument (src : Term) (path : Addr) (body : Term) := do
  let .app fn arg ← subtermAt src path | none
  guard (fn == Term.lam body)
  return arg

private theorem argument_iff : argument src path body = some a ↔
    subtermAt src path = some (.app (.lam body) a) := by
  constructor
  · intro hit
    obtain ⟨obj,red,rest⟩ := Option.bind_eq_some_iff.mp hit
    cases obj with
    | app f u =>
      by_cases h : f = .lam body
      · obtain rfl : u = a := by simpa [h,guard] using rest
        simpa [h] using red
      · simp [h,guard,failure] at rest
    | _ => contradiction
  · intro h
    simp [argument,h,guard]

private def aligned (r : RefState) (s : Site) (parent child inner : Fork) :=
  ReplicaForkSearch.edge r parent s.branch child &&
  (child.origin.owner == cut s ++ [.fn]) &&
  (inner.origin.owner == s.object) && (s.object == (cut s ++ [.arg]) ++ owner s)

/-- Resolve the three independently recovered fork names on the input.
    The actual compiler edge checks which outer uses the replica received. -/
def resolve (r : RefState) (s : Site) : Option Data := do
  let parent ← ReplicaForkSearch.lookup r s.parent.owner s.parent.divider
  let child ← ReplicaForkSearch.lookup r s.child.owner s.child.divider
  let inner ← ReplicaForkSearch.lookup r s.inner.owner s.inner.divider
  guard (aligned r s parent child inner)
  let t ← r.source?
  return ⟨parent,child,inner,t,← argument t (cut s) child.origin.body,← step (initial t) (cut s)⟩

structure Evidence (r : RefState) (s : Site) (m : Data) : Prop where
  parent : ReplicaForkSearch.lookup r s.parent.owner s.parent.divider = some m.parent
  child : ReplicaForkSearch.lookup r s.child.owner s.child.divider = some m.child
  inner : ReplicaForkSearch.lookup r s.inner.owner s.inner.divider = some m.inner
  edge : ReplicaForkSearch.edge r m.parent s.branch m.child = true
  fn : m.child.origin.owner = cut s ++ [.fn]
  object : m.inner.origin.owner = s.object
  arg : s.object = (cut s ++ [.arg]) ++ owner s
  source : r.source? = some m.src
  redex : subtermAt m.src (cut s) = some (.app (.lam m.child.origin.body) m.arg)
  beta : step (initial m.src) (cut s) = some m.afterBeta

theorem resolve_iff : resolve r s = some m ↔ Evidence r s m := by
  constructor
  · intro hit
    obtain ⟨par,hp,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨ch,hc,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨inn,hi,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,guarded,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨src,hs,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨arg,hr,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨after_,hb,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    have a : aligned r s par ch inn = true := by
      by_cases a : aligned r s par ch inn = true
      · exact a
      · simp [guard,a,failure] at guarded
    simp only [aligned,Bool.and_eq_true,beq_iff_eq] at a
    exact ⟨hp,hc,hi,a.1.1.1,a.1.1.2,a.1.2,a.2,hs,argument_iff.mp hr,hb⟩
  · intro h
    obtain ⟨hp,hc,hi,edge,fn,obj,arg,src,red,beta⟩ := h
    simp [resolve,hp,hc,hi,aligned,edge,fn,obj,arg,src,argument_iff.mpr red,beta,guard]

theorem resolve_retained (path : Trace (RefFire o) fs r u) : resolve u s = resolve r s := by
  have src : u.source? = r.source? := congrArg (fun g => Readback.graphInput? (graphOf g))
    (RefState.initialNet_steps path.steps)
  simp only [resolve,ReplicaForkSearch.retained path,aligned,ReplicaForkSearch.edge_retained path,src]

def table (s : Site) (m : Data) :=
  ReplicaBinding.probe m.afterBeta (cut s) (owner s) (arm m.child.origin)
    (arm m.parent.origin s.branch) (arm m.inner.origin)

theorem bindings (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (h : resolve r s = some m) :
    (∀ i j, table s m i j = some (ReplicaBinding.expected (cut s) (owner s)
      (arm m.child.origin i) (arm m.inner.origin j))) ∧ BindingChoice.select (table s m) = some false := by
  have e := resolve_iff.mp h
  obtain rfl : t = m.src := Option.some.inj ((RefState.source_of_steps ct pre).symm.trans e.source)
  obtain ⟨u,legal,cells,choice⟩ := ReplicaBinding.compiled
    (ReplicaForkSearch.lookup_sound ct pre e.child).1 (ReplicaForkSearch.lookup_sound ct pre e.inner).1
    e.fn (e.object.trans e.arg) e.redex (ReplicaForkSearch.edge_sound ct pre e.parent e.child e.edge).2.2
  obtain rfl : u = m.afterBeta := Option.some.inj (legal.symm.trans e.beta)
  exact ⟨cells,choice⟩

def query (r : RefState) (p n : Nat) := do
  let s ← ReplicaContact.locate r p n
  let m ← resolve r s
  BindingChoice.select (table s m)

def Covered (r : RefState) (p n : Nat) :=
  ∃ s m, ReplicaContact.locate r p n = some s ∧ Evidence r s m

theorem query_iff (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) :
    query r p n = some b ↔ Covered r p n ∧ b = false := by
  constructor
  · intro hit
    obtain ⟨s,contact,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨m,h,hit⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨⟨s,m,contact,resolve_iff.mp h⟩,Option.some.inj (hit.symm.trans (bindings ct pre h).2)⟩
  · rintro ⟨⟨s,m,contact,e⟩,rfl⟩
    simp [query,contact,resolve_iff.mpr e,(bindings ct pre (resolve_iff.mpr e)).2]

theorem retained (path : Trace (RefFire o) fs r u) (live : HistoryOracle.LiveFan r p n)
    (away : ∀ f ∈ fs, DisjointPair f.positiveId f.negativeId p n) : query u p n = query r p n := by
  simp only [query,ReplicaContact.retained path live away,resolve_retained path]

theorem sound (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n)
    (hit : query r p n = some b) : FrontCopyFanHistory.compareRequests r p n = b := by
  obtain ⟨s,contact,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨m,h,hit⟩ := Option.bind_eq_some_iff.mp hit
  have bit := Option.some.inj (((bindings ct pre h).2).symm.trans hit)
  exact (ReplicaContact.physical ct pre live contact).trans bit

end S8S10.PortOrigin.ReplicaWindow
