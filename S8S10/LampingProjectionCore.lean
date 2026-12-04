import Lamping.Lamping.LabelledTraceProjection
import S8S10.LexicalSubtermCore
import S8S10.CompiledIdentityWindows

namespace S8S10.PortOrigin.LampingProjection

open Lamping
open Development (Marked)
open Source (Addr binderAt subtermAt)
open FiniteSourceHistory (step run initial)

def encode : Term → Lambda.Term
  | .var i => .var i
  | .app f a => .app (encode f) (encode a)
  | .lam b => .lam (encode b)

def direction : Branch → Lambda.Step
  | .body => .body
  | .fn => .fn
  | .arg => .arg

def branch : Lambda.Step → Branch
  | .body => .body
  | .fn => .fn
  | .arg => .arg

def address (p : Lambda.Path) : Addr := p.map branch

theorem index_scoped (t : Term) (n : Nat) : Lambda.Scoped n (encode t) ↔ t.Scoped n := by
  induction t generalizing n <;> simp_all [encode,Lambda.Scoped,Term.Scoped]

theorem lookup (t : Term) (p : Addr) :
    Lambda.subtermAt (encode t) (p.map direction) = (subtermAt t p).map encode := by
  induction p generalizing t with
  | nil => cases t <;> rfl
  | cons d p ih => cases t <;> cases d <;> first | exact ih _ | rfl

private theorem path_roundtrip (p : Lambda.Path) : (address p).map direction = p := by
  induction p with
  | nil => rfl
  | cons e p ih => cases e <;> exact congrArg (_ :: ·) ih

private theorem rename (t : Term) (ρ : Nat → Nat) :
    encode (t.rename ρ) = Lambda.rename ρ (encode t) := by
  induction t generalizing ρ with
  | var => rfl
  | app => simp_all [encode,Term.rename,Lambda.rename]
  | lam b ih =>
    have lift : Term.liftRename ρ = Lambda.liftRen ρ := by funext k; cases k <;> rfl
    simp [encode,Term.rename,Lambda.rename,ih,lift]

private theorem subst (t : Term) (σ : Nat → Term) :
    encode (t.substitute σ) = Lambda.subst (encode ∘ σ) (encode t) := by
  induction t generalizing σ with
  | var => rfl
  | app => simp_all [encode,Term.substitute,Lambda.subst]
  | lam b ih =>
    have lift : encode ∘ Term.liftSubst σ = Lambda.liftSub (encode ∘ σ) := by
      funext k
      cases k with
      | zero => rfl
      | succ k => exact rename (σ k) Nat.succ
    simp [encode,Term.substitute,Lambda.subst,ih,lift]

theorem contract (b a : Term) : encode (b.instantiate a) = Lambda.contract (encode b) (encode a) := by
  unfold Term.instantiate Lambda.contract
  rw [subst]
  congr 1
  funext k
  cases k <;> rfl

/-- A marked S8S10 source step is an upstream beta at precisely its current address. -/
theorem beta_at (h : step s p = some u) : Lambda.BetaAt (encode s.erase) (p.map direction) (encode u.erase) := by
  induction p generalizing s u with
  | nil =>
    cases s with
    | var | lam => contradiction
    | app m f a =>
      cases f with
      | var | app => contradiction
      | lam l b =>
        cases h
        exact ⟨_,_,rfl,congrArg some (by rw [Development.erase_inst,contract]) |>.symm⟩
  | cons d p ih =>
    cases s with
    | var => cases d <;> contradiction
    | lam m b =>
      cases d <;> try contradiction
      rw [FiniteSourceHistory.step_body,Option.map_eq_some_iff] at h
      obtain ⟨v,hv,rfl⟩ := h
      obtain ⟨body,arg,redex,repl⟩ := ih hv
      exact ⟨body,arg,redex,by simp [direction,encode,Marked.erase,Lambda.replaceAt,repl]⟩
    | app m f a =>
      cases d with
      | body => cases f <;> contradiction
      | fn | arg =>
        first | rw [FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at h
              | rw [FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at h
        obtain ⟨v,hv,rfl⟩ := h
        obtain ⟨body,arg,redex,repl⟩ := ih hv
        exact ⟨body,arg,redex,by simp [direction,encode,Marked.erase,Lambda.replaceAt,repl]⟩

/-- Reflect the actual upstream address, rather than choosing another beta with the same reduct. -/
theorem step_of_beta_at (h : Lambda.BetaAt (encode s.erase) p t) :
    ∃ u, step s (address p) = some u ∧ encode u.erase = t := by
  obtain ⟨b,a,redex,repl⟩ := h
  have atSource := lookup s.erase (address p)
  rw [path_roundtrip,redex,CompiledIdentityWindows.erased_subtree] at atSource
  cases found : RepeatedLocalHistory.subtree s (address p) with
  | none => simp [found] at atSource
  | some node =>
    cases node with
    | var | lam => simp [found,Marked.erase,encode] at atSource
    | app m f arg =>
      cases f with
      | var | app => simp [found,Marked.erase,encode] at atSource
      | lam l body =>
        obtain ⟨u,fire⟩ := CompiledForkBeta.step_here found
        obtain ⟨b',a',same,out⟩ := beta_at fire
        rw [path_roundtrip,redex] at same
        cases same
        rw [path_roundtrip,repl] at out
        exact ⟨u,fire,(Option.some.inj out).symm⟩

theorem replay_history {original target : Lambda.Term} (history : Lambda.BetaHistory ps original target)
    (start : encode s.erase = original) :
    ∃ u, run s (ps.map address) = some u ∧ encode u.erase = target := by
  induction history generalizing s with
  | nil => exact ⟨_,rfl,start⟩
  | cons one _ ih =>
    obtain ⟨v,fire,mid⟩ := step_of_beta_at (start ▸ one : Lambda.BetaAt (encode s.erase) _ _)
    obtain ⟨u,rest,last⟩ := ih mid
    exact ⟨u,by simp [run,fire,rest],last⟩

section Root
variable {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
  [Lamping.Graph.FiniteNames W] (g : Lamping.Graph.Net AG.signature N B W) (root : B)

/-- Test a proposed pair of S8S10 addresses using the graph's context-labelled
    access alone. The suffix index counts the lambdas between owner and use. -/
def AccessBinds (v owner : Addr) : Prop :=
  ∃ (es : AG.RootAccess g root) (rest : Addr), v = owner ++ .body :: rest ∧
    AG.accessWord g es.val = v.map direction ∧ AG.Observes g es.val (.var (rest.count .body))

theorem variable_owner (leaf : subtermAt t v = some (.var k)) :
    binderAt t v = some b ↔ ∃ q, v = b ++ .body :: q ∧ q.count .body = k := by
  simpa using LexicalSubterm.external_iff (v := []) (b := b) leaf (by rfl) (Nat.zero_le k)

theorem descend (part : subtermAt t b = some s) (q : Addr) :
    subtermAt t (b ++ q) = subtermAt s q := by
  induction b generalizing t with
  | nil => cases t <;> cases part <;> rfl
  | cons d b ih => cases t <;> cases d <;> first | exact ih part | contradiction

/-- In both directions, a binding observed by the actual upstream graph is
    exactly the lexical edge of the S8S10 term it represents. -/
theorem accessBinds_iff (matchesTerm : AG.Matches g root (encode t)) :
    AccessBinds g root v owner ↔ binderAt t v = some owner := by
  constructor
  · rintro ⟨es,rest,split,word,shape⟩
    obtain ⟨f,corr,_⟩ := matchesTerm
    obtain ⟨atPos,part,sub,obs⟩ := corr es
    rw [← atPos,word,lookup] at sub
    obtain ⟨node,found,rfl⟩ := Option.map_eq_some_iff.mp sub
    have eq := AG.Observes.unique g obs shape
    cases node with
    | lam | app => contradiction
    | var k =>
      cases eq
      exact (variable_owner found).mpr ⟨rest,split,rfl⟩
  · intro bound
    obtain ⟨body,rest,split,lam,leaf⟩ := LexicalSubterm.binder_iff.mp bound
    have atUse : subtermAt t v = some (.var (rest.count .body)) := by
      rw [split,descend lam]
      exact leaf
    have found := (lookup t v).trans (congrArg (Option.map encode) atUse)
    let pos : Lambda.Position (encode t) := ⟨v.map direction,Option.isSome_iff_exists.mpr ⟨_,found⟩⟩
    obtain ⟨es,word,node,h,seen⟩ := AG.Matches.observation g matchesTerm pos
    change Lambda.subtermAt (encode t) (v.map direction) = some node at h
    obtain rfl : node = encode (.var (rest.count .body)) := Option.some.inj (h.symm.trans found)
    exact ⟨es,rest,split,word,seen⟩
end Root

open Lambda.Labelled (initLabels LTerm)

/-- Project a finite *upstream* graph execution, keeping the source addresses
    of every beta in its projection. The S8S10 marked replay reconstructs
    both the ordinary reduct and its lexical binding observations. -/
theorem project {t : Term} (closed : t.Closed)
    (graph : AG.ActualNet (AG.Boundary (initLabels (encode t)).erase))
    (trace : AG.GraphTrace (AG.ActualNet.initial (initLabels (encode t)).erase) graph schemas) :
    ∃ (result : LTerm) (history : Lambda.ParallelHistory (initLabels (encode t)).erase result.erase) (u : Marked),
      AG.LabelledGraphProjection (AG.ActualNet.initial (initLabels (encode t)).erase) graph (.inl ()) schemas
        (initLabels (encode t)) result history ∧
      Lambda.Labelled.History history.derivation.paths (initLabels (encode t)) result ∧
      run (initial t) (history.derivation.paths.map address) = some u ∧
      encode u.erase = result.erase ∧ t.Reduces u.erase ∧ AG.Matches graph.net (.inl ()) (encode u.erase) ∧
      ∀ v b, AccessBinds graph.net (.inl ()) v b ↔ binderAt u.erase v = some b := by
  have initEq := Lambda.Labelled.erase_initLabels (encode t)
  have startClosed : Lambda.Closed (initLabels (encode t)).erase := initEq.symm ▸ (index_scoped t 0).mpr closed
  obtain ⟨result,hist,projection,labels,_,matching⟩ := AG.initial_labelled_trace_projection _ startClosed
    graph schemas trace
  obtain ⟨u,replay,term⟩ := replay_history (s := initial t) hist.derivation.valid
    (by rw [FiniteSourceHistory.initial_erase,initEq])
  have reduces := (FiniteSourceHistory.reach_of_run replay).erase
  rw [← term] at matching
  exact ⟨result,hist,u,projection,labels,replay,term,by simpa [FiniteSourceHistory.initial_erase] using reduces,
    matching,fun _ _ => accessBinds_iff _ _ matching⟩

end S8S10.PortOrigin.LampingProjection
