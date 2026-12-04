import S8S10.DynamicBinderPorts
import S8S10.OmegaSocketSpec

namespace S8S10.PortOrigin.OmegaDynamicSource

open Development (Mark Marked)
open DynamicBinderPorts (Fork Label)
open SocketCausality (Tree)
open FiniteSourceHistory (step run initial)
open ReferenceExamples (omega)
open Source (Addr)

def arm (b : Bool) : Addr := [if b then .arg else .fn]

/-- The marked lambda and application in a copy of D = λx.x x. -/
structure Lambda where
  ports : Fork
  appMark : Mark

def Lambda.body (l : Lambda) : Marked := .app l.appMark (.var l.ports.uses.first 0) (.var l.ports.uses.second 0)
def Lambda.term (l : Lambda) : Marked := .lam l.ports.owner l.body
def Lambda.copy (use : Mark) (l : Lambda) : Lambda := ⟨l.ports.copy use,Lineage.inserted use l.appMark⟩

structure Call where
  appMark : Mark
  fn : Lambda
  arg : Lambda

def Call.term (c : Call) : Marked := .app c.appMark c.fn.term c.arg.term
def Call.next (c : Call) : Call :=
  ⟨c.fn.appMark,c.arg.copy c.fn.ports.uses.first,c.arg.copy c.fn.ports.uses.second⟩

theorem beta (c : Call) : step c.term [] = some c.next.term := rfl

def original (path : Addr) : Lambda :=
  ⟨⟨⟨path,[]⟩,⟨⟨path ++ [.body,.fn],[]⟩,⟨path ++ [.body,.arg],[]⟩⟩⟩,⟨path ++ [.body],[]⟩⟩

def call : Nat → Call
  | 0 => ⟨⟨[],[]⟩,original [.fn],original [.arg]⟩
  | k+1 => (call k).next

theorem source_history (k : Nat) : run (initial omega) (List.replicate k []) = some (call k).term := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ',CompiledIdentityBinding.after_script ih,beta]
    rfl

private theorem stuck (l : Lambda) (h : step l.term p = some u) : False := by
  have no {v : Term} (e : Term.Beta ReferenceExamples.dupTerm v) : False := by
    cases e with | body e => cases e with | fn h => cases h | arg h => cases h
  exact no (FiniteSourceHistory.step_beta h)

theorem only_beta (c : Call) (h : step c.term p = some u) : p = [] ∧ u = c.next.term := by
  cases p with
  | nil => exact ⟨rfl,Option.some.inj (h.symm.trans (beta c))⟩
  | cons b p =>
    unfold Call.term at h
    cases b with
    | fn => rw [FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at h
            exact False.elim (stuck _ h.choose_spec.1)
    | arg => rw [FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at h
             exact False.elim (stuck _ h.choose_spec.1)
    | body => contradiction

theorem legal_suffix (legal : run (call k).term moves = some u) :
    moves = List.replicate moves.length [] ∧ u = (call (k+moves.length)).term := by
  induction moves generalizing k with
  | nil => exact ⟨rfl,(Option.some.inj legal).symm⟩
  | cons p ps ih =>
    obtain ⟨s,one,rest⟩ := Option.bind_eq_some_iff.mp legal
    obtain ⟨rfl,rfl⟩ := only_beta _ one
    obtain ⟨all,last⟩ := ih (k := k+1) rest
    exact ⟨by simpa only [List.length_cons,List.replicate_succ] using congrArg ([] :: ·) all,
      by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using last⟩

theorem distinct (k : Nat) :
    (call k).fn.ports.uses.first.origin ≠ (call k).fn.ports.uses.second.origin ∧
    (call k).arg.ports.uses.first.origin ≠ (call k).arg.ports.uses.second.origin := by
  induction k with
  | zero => decide
  | succ k ih => exact ⟨ih.2,ih.2⟩

theorem different_binders (k : Nat) : (call k).fn.ports.owner ≠ (call k).arg.ports.owner := by
  cases k with
  | zero => decide
  | succ k =>
    intro same
    exact (distinct k).1 (congrArg Mark.origin ((CopiedSourceBinder.inserted_injective ..).mp same))

private structure Sized (k : Nat) (f : Fork) : Prop where
  owner : f.owner.copies.length + 1 = 2^k
  uses : ∀ b, (f.uses.get b).copies.length + 1 = 2^k

private theorem copy_size (u : Sized k q) (v : Sized k f) (i : Bool) :
    Sized (k+1) (f.copy (q.uses.get i)) := by
  have len (x : Mark) (hx : x.copies.length + 1 = 2^k) :
      (Lineage.inserted (q.uses.get i) x).copies.length + 1 = 2^(k+1) := by
    have hu := u.uses i
    simp only [Lineage.inserted,List.length_append,List.length_cons,List.length_nil,Nat.pow_succ]
    omega
  exact ⟨len _ v.owner,fun b => by
    cases b with
    | false => exact len _ (v.uses false)
    | true => exact len _ (v.uses true)⟩

private theorem sizes (k : Nat) : Sized k (call k).fn.ports ∧ Sized k (call k).arg.ports := by
  induction k with
  | zero => exact ⟨⟨rfl,fun b => by cases b <;> rfl⟩,⟨rfl,fun b => by cases b <;> rfl⟩⟩
  | succ k ih => exact ⟨copy_size ih.1 ih.2 false,copy_size ih.1 ih.2 true⟩

theorem owner_length (k : Nat) : (call k).fn.ports.owner.copies.length + 1 = 2^k := (sizes k).1.owner

theorem find (l : Lambda) (different : l.ports.uses.first.origin ≠ l.ports.uses.second.origin) (b : Bool) :
    DynamicBinderPorts.findUse l.body (l.ports.uses.get b) = some (arm b) := by
  have ne : l.ports.uses.first ≠ l.ports.uses.second := fun eq => different (congrArg Mark.origin eq)
  cases b <;> simp [DynamicBinderPorts.findUse,Lambda.body,FiniteSourceHistory.addresses,RepeatedSource.markAt,
    Marked.erase,Source.subtermAt,Branches.get,arm,ne]

/-- The moving request, the lambda being copied and its lexical fork
    have separate causal parents. Slots are local to the indicated RHS. -/
structure Parents where
  request : Tree
  object : Tree
  inner : Tree

def spread (p : Parents) (slot : Nat) := Tree.output (actionOf .lam .dupNeg false) slot p.object p.request
def crossFork (p : Parents) (slot : Nat) := Tree.output (actionOf .dupPos .dupNeg false) slot (spread p 2) p.inner
def Parents.next (p : Parents) : Parents := ⟨crossFork p 0,spread p 1,crossFork p 1⟩
def parents : Nat → Parents
  | 0 => ⟨.input (.fork [.fn] [.fn,.body,.arg]),.input (.lambda [.arg]),.input (.fork [.arg] [.arg,.body,.arg])⟩
  | k+1 => (parents k).next

def Gen (g : Net Tag) (p : Parents) (c : Call) : Prop :=
  DynamicBinderPorts.decode g p.request = some (.fork c.fn.ports) ∧
  DynamicBinderPorts.decode g p.object = some (.object c.arg.ports.owner) ∧
  DynamicBinderPorts.decode g p.inner = some (.fork c.arg.ports)

theorem port_front (h : Gen g p c) :
    DynamicBinderPorts.decode g (spread p 2) = some (.front c.arg.ports.owner c.fn.ports) := by
  simp only [spread,DynamicBinderPorts.decode,h.1,h.2.1]
  rfl

theorem next_gen (h : Gen g p c) : Gen g p.next c.next := by
  refine ⟨?_,?_,?_⟩ <;> simp only [Parents.next,crossFork,DynamicBinderPorts.decode,h.2.2,spread,h.1,h.2.1] <;> rfl

private theorem initial_gen (A : Placement) : Gen (compileRoot A omega) (parents 0) (call 0) := by
  rw [OmegaSocketCoverage.input_eq A]
  generalize A [] = a
  generalize A [.fn,.body] = f
  generalize A [.arg,.body] = x
  unfold Gen
  cases a <;> cases f <;> cases x <;> decide +kernel

theorem correspondence (A : Placement) (k : Nat) : Gen (compileRoot A omega) (parents k) (call k) := by
  induction k with
  | zero => exact initial_gen A
  | succ _ ih => exact next_gen ih

def window (c : Call) : DynamicBinderPorts.Window c.term [] [] c.arg.ports.owner c.fn.ports c.arg.ports :=
  ⟨c.fn.body,c.arg.term,c.arg.body,c.appMark,rfl,rfl,rfl⟩

private theorem exposed (c : Call) :
    DynamicBinderPorts.expose c.term [] [] c.arg.ports.owner c.fn.ports c.arg.ports = some (window c) := by
  simp [DynamicBinderPorts.expose,Call.term,Lambda.term,RepeatedLocalHistory.subtree,window]

private theorem lambda_root (l : Lambda) (h : RepeatedLocalHistory.subtree l.term path = some (.lam m body)) : path = [] := by
  cases path with
  | nil => rfl
  | cons dir p =>
    cases dir <;> try contradiction
    cases p with
    | nil => cases h
    | cons dir p =>
      cases dir <;> try contradiction
      all_goals cases p with
      | nil => cases h
      | cons dir _ => cases dir <;> contradiction

/-- All legal source scripts admitting this event agree on its generation
    and its location. Erasing the copy words would identify every stage. -/
theorem history_unique {k : Nat} (legal : run (initial omega) moves = some s)
    (w : DynamicBinderPorts.Window s cut owner (call k).arg.ports.owner (call k).fn.ports (call k).arg.ports) :
    moves = List.replicate k [] ∧ cut = [] ∧ owner = [] := by
  obtain ⟨all,rfl⟩ := legal_suffix (k := 0) legal
  obtain ⟨_,fire⟩ := CompiledForkBeta.step_here w.redex
  obtain ⟨rfl,_⟩ := only_beta _ fire
  have h := w.redex
  change some (call (0+moves.length)).term = some (.app _ (.lam _ _) _) at h
  obtain ⟨_,fn,arg⟩ := Marked.app.inj (Option.some.inj h)
  have same := (Marked.lam.inj fn).1
  have eq : 2^(0 + moves.length) = 2^k := (owner_length _).symm.trans
    ((congrArg (fun m : Mark => m.copies.length + 1) same).trans (owner_length _))
  have stage : moves.length = k := by
    simpa only [Nat.zero_add] using (Nat.pow_right_inj (by decide : 1 < 2)).mp eq
  exact ⟨stage ▸ all,rfl,lambda_root _ (arg.symm ▸ w.binder)⟩

def cells (A : Placement) (k : Nat) := DynamicBinderPorts.observe (compileRoot A omega) (call k).term [] []
  (spread (parents k) 2) (parents k).inner

theorem observed_history (A : Placement) (k : Nat) (legal : run (initial omega) moves = some s)
    (seen : DynamicBinderPorts.observe (compileRoot A omega) s cut owner (spread (parents k) 2)
      (parents k).inner i j = some ws) : moves = List.replicate k [] ∧ cut = [] ∧ owner = [] := by
  have g := correspondence A k
  simp only [DynamicBinderPorts.observe,port_front g,g.2.2] at seen
  change (DynamicBinderPorts.expose s cut owner (call k).arg.ports.owner (call k).fn.ports
    (call k).arg.ports >>= _) = some ws at seen
  obtain ⟨w,_,_⟩ := Option.bind_eq_some_iff.mp seen
  exact history_unique legal w

/-- The actual source beta, all four ordered bindings and their distinct
    variable/owner addresses at every finite generation. -/
theorem four (A : Placement) (k : Nat) (i j : Bool) :
    cells A k i j = some [(arm i,arm j)] ∧
    Source.binderAt (call (k+1)).term.erase (arm i ++ .body :: arm j) = some (arm i) := by
  let c := call k
  have h := correspondence A k
  have facts := (window c).bound (beta c) (find c.fn (distinct k).1 i) (find c.arg (distinct k).2 j)
  exact ⟨by simpa [cells,DynamicBinderPorts.observe,port_front h,h.2.2,beta,exposed,c] using facts.2,
    by simpa [c] using facts.1⟩

theorem choice (A : Placement) (k : Nat) : BindingChoice.select (cells A k) = some false := by
  exact DynamicBinderPorts.select_of_total (fun i j => by change (cells A k i j).isSome = true; rw [(four A k i j).1]; rfl)

theorem bound_marks (k : Nat) (i j : Bool) :
    let c := call k
    let next := (call (k+1)).term
    RepeatedSource.markAt next (arm i ++ .body :: arm j) =
        some (Lineage.inserted (c.fn.ports.uses.get i) (c.arg.ports.uses.get j)) ∧
      RepeatedSource.markAt next (arm i) = some (Lineage.inserted (c.fn.ports.uses.get i) c.arg.ports.owner) := by
  let c := call k
  simpa [c] using (window c).marks (beta c) (find c.fn (distinct k).1 i) (find c.arg (distinct k).2 j)

end S8S10.PortOrigin.OmegaDynamicSource
