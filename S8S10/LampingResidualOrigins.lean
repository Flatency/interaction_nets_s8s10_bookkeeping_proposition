import S8S10.LampingFamilyWindow
import S8S10.LampingNormalResult
import Lamping.Lambda.LabelBoundaryAtoms
import Lamping.Lambda.LabelPermutation

namespace S8S10.PortOrigin.LampingResidualOrigins

open Lamping
open Lambda.Labelled (Label LTerm StepAt History)
open Source (Addr)
open Development (Mark Marked Image)
open FiniteSourceHistory (run step initial)
open LampingProjection (encode address direction)

/-- Give every original syntax address its own upstream atom. -/
def atom : Addr → Nat
  | [] => 0
  | .body :: p => 3 * atom p + 1
  | .fn :: p => 3 * atom p + 2
  | .arg :: p => 3 * atom p + 3

theorem atom_inj {p q : Addr} (h : atom p = atom q) : p = q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons d q => cases d <;> simp [atom] at h <;> omega
  | cons d p ih =>
    cases q with
    | nil => cases d <;> simp [atom] at h <;> omega
    | cons e q =>
      cases d <;> cases e <;> simp only [atom] at h <;>
        first | exact congrArg (_ :: ·) (ih (by omega)) | omega

def labelled : Marked → LTerm
  | .var m k => .var (.atom (atom m.origin)) k
  | .lam m b => .lam (.atom (atom m.origin)) (labelled b)
  | .app m f a => .app (.atom (atom m.origin)) (labelled f) (labelled a)

/-- A source node keeps its origin when the upstream substitution prepends
    a label to the incoming edge. The whole label need not stay constant. -/
private inductive Align : Marked → LTerm → Prop where
  | var (same : l.lastAtom = some (atom m.origin)) : Align (.var m i) (.var l i)
  | lam (same : l.lastAtom = some (atom m.origin)) (body : Align b c) : Align (.lam m b) (.lam l c)
  | app (same : l.lastAtom = some (atom m.origin)) (fn : Align f h) (arg : Align a b) :
      Align (.app m f a) (.app l h b)

private theorem start (s : Marked) : Align s (labelled s) := by
  induction s with
  | var => exact .var rfl
  | lam _ _ ih => exact .lam rfl ih
  | app _ _ _ ih ia => exact .app rfl ih ia

private theorem Align.erased (h : Align s u) : u.erase = encode s.erase := by
  induction h <;> simp_all [LTerm.erase,Marked.erase,encode]

private theorem Align.prepend (h : Align s u) (l : Label) : Align s (u.prepend l) := by
  cases h with
  | var eq => exact .var ((Label.lastAtom_concat ..).trans eq)
  | lam eq b => exact .lam ((Label.lastAtom_concat ..).trans eq) b
  | app eq f a => exact .app ((Label.lastAtom_concat ..).trans eq) f a

private theorem Align.push (h : Align s u) (tags : List Addr) : Align (s.push tags) u := by
  induction h with
  | var eq => exact .var eq
  | lam eq _ ih => exact .lam eq ih
  | app eq _ _ ih ia => exact .app eq ih ia

private theorem Align.rename (h : Align s u) (ρ : Nat → Nat) : Align (s.rename ρ) (u.rename ρ) := by
  have lift (f : Nat → Nat) : Term.liftRename f = Lambda.liftRen f := by funext k; cases k <;> rfl
  induction h generalizing ρ with
  | var eq => exact .var eq
  | lam eq _ ih => simp only [Marked.rename,LTerm.rename,lift]; exact .lam eq (ih _)
  | app eq _ _ ih ia => exact .app eq (ih ρ) (ia ρ)

private inductive AlignedImage : Image → LTerm.SubValue → Prop where
  | keep (i : Nat) : AlignedImage (.index i) (.keep i)
  | put (h : Align a b) : AlignedImage (.actual a) (.put b)

private theorem Align.subst (h : Align s u) {σ τ} (images : ∀ i, AlignedImage (σ i) (τ i)) :
    Align (s.subst σ) (u.subst τ) := by
  induction h generalizing σ τ with
  | @var m i l eq =>
    simp only [Marked.subst,LTerm.subst]
    generalize ha : σ i = a
    generalize hb : τ i = b
    cases ha ▸ hb ▸ images i with
    | keep => exact .var eq
    | put h => exact (h.push _).prepend _
  | lam eq _ ih =>
    refine .lam eq (ih (fun i => ?_))
    cases i with
    | zero => exact .keep 0
    | succ i =>
      simp only [Development.liftImage,LTerm.lift]
      generalize ha : σ i = a
      generalize hb : τ i = b
      cases ha ▸ hb ▸ images i with
      | keep => exact .keep _
      | put h => exact .put (h.rename Nat.succ)
  | app eq _ _ ih ia => exact .app eq (ih images) (ia images)

private theorem Align.contract (hb : Align b c) (ha : Align a d) (x y : Label) :
    Align (Development.inst b a) (LTerm.contract x y c d) := by
  apply Align.prepend
  apply hb.subst
  intro i
  cases i with
  | zero => exact .put (ha.prepend _)
  | succ i => exact .keep i

private theorem Align.turn (one : StepAt p src dst) (h : Align s src) :
    ∃ u, step s (address p) = some u ∧ Align u dst := by
  induction one generalizing s with
  | root beta alpha body arg =>
    cases h with
    | app _ hf ha =>
      cases hf with
      | lam _ hb => exact ⟨_,rfl,hb.contract ha _ _⟩
  | fn _ ih =>
    cases h with
    | app eq hf ha =>
      obtain ⟨_,fire,ok⟩ := ih hf
      exact ⟨_,by simp only [address,List.map_cons,LampingProjection.branch,FiniteSourceHistory.step_fn] at *; rw [fire]; rfl,.app eq ok ha⟩
  | arg _ ih =>
    cases h with
    | app eq hf ha =>
      obtain ⟨_,fire,ok⟩ := ih ha
      exact ⟨_,by simp only [address,List.map_cons,LampingProjection.branch,FiniteSourceHistory.step_arg] at *; rw [fire]; rfl,.app eq hf ok⟩
  | body _ ih =>
    cases h with
    | lam eq hb =>
      obtain ⟨_,fire,ok⟩ := ih hb
      exact ⟨_,by simp only [address,List.map_cons,LampingProjection.branch,FiniteSourceHistory.step_body] at *; rw [fire]; rfl,.lam eq ok⟩

private theorem Align.history (steps : History paths src dst) (h : Align s src) :
    ∃ u, run s (paths.map address) = some u ∧ Align u dst := by
  induction steps generalizing s with
  | nil => exact ⟨_,rfl,h⟩
  | cons head _ ih =>
    obtain ⟨_,fire,h⟩ := h.turn head
    obtain ⟨u,tail,h⟩ := ih h
    exact ⟨u,by simp [run,fire,tail],h⟩

/-- Read the original source position carried by a surviving node. -/
def originAt (s : Marked) (p : Addr) := (RepeatedSource.markAt s p).map Mark.origin

private theorem Align.at_path (h : Align s u) (p : Addr) :
    ((u.subterm (p.map direction)).bind fun t => t.label.lastAtom) = (originAt s p).map atom := by
  induction p generalizing s u with
  | nil => cases h <;> assumption
  | cons d ps ih =>
    cases h <;> cases d <;> first | rfl | apply ih; assumption

theorem labelled_erase (s : Marked) : (labelled s).erase = encode s.erase := (start s).erased

theorem history_atoms (hist : History ps (labelled s) lab) (ran : run s (ps.map address) = some image) (p : Addr) :
    ((lab.subterm (p.map direction)).bind fun node => node.label.lastAtom) = (originAt image p).map atom := by
  obtain ⟨_,found,aligned⟩ := (start s).history hist
  cases Option.some.inj (found.symm.trans ran)
  exact aligned.at_path p

/-- Replay two genuine permutation-equivalent upstream developments on the
    same source marking. Erasure and the source occurrence at every surviving
    position agree, even if the chronological copy words differ. -/
theorem permutation {l r : Lambda.ParallelHistory src dst} (perm : Lambda.PermEq l r)
    (input : encode s.erase = src) :
    ∃ a b, run s (l.derivation.paths.map address) = some a ∧
      run s (r.derivation.paths.map address) = some b ∧
      encode a.erase = dst ∧ encode b.erase = dst ∧ ∀ p, originAt a p = originAt b p := by
  have encoded := (start s).erased.trans input
  obtain ⟨left,hs,final⟩ := Lambda.Labelled.lift_history l.derivation.valid (labelled s) encoded
  obtain ⟨right,ht,_⟩ := Lambda.Labelled.lift_history r.derivation.valid (labelled s) encoded
  cases Lambda.Labelled.PermEq.labelled_unique perm encoded hs ht
  obtain ⟨a,ra,ha⟩ := (start s).history hs
  obtain ⟨b,rb,hb⟩ := (start s).history ht
  refine ⟨a,b,ra,rb,ha.erased.symm.trans final,hb.erased.symm.trans final,?_⟩
  intro p
  have eq := (ha.at_path p).symm.trans (hb.at_path p)
  cases a' : originAt a p <;> cases b' : originAt b p <;> simp_all
  exact atom_inj eq

private def rootMark : Marked → Mark
  | .var m _ | .lam m _ | .app m _ _ => m

private theorem at_node (s : Marked) (p : Addr) :
    RepeatedSource.markAt s p = (RepeatedLocalHistory.subtree s p).map rootMark := by
  induction p generalizing s with
  | nil => cases s <;> rfl
  | cons d p ih => cases s <;> cases d <;> first | rfl | exact ih _

theorem initial_origin (found : Source.subtermAt t p = some node) : originAt (initial t) p = some p := by
  rw [originAt,at_node,CompiledForkBeta.initial_subtree,found]
  cases node <;> rfl

private theorem old_exists (ran : run (initial s.erase) xs = some u) (atV : RepeatedSource.markAt u v = some m) :
    ∃ old, RepeatedSource.markAt s m.origin = some old := by
  obtain ⟨parts,_,inSource,eq⟩ := SourceMarkWords.factors (FiniteSourceHistory.reach_of_run ran)
    (SourceMarkWords.word_mem atV)
  have last : m.origin ∈ parts.flatten := by simp [eq,SourceMarkWords.code]
  obtain ⟨part,mem,node⟩ := List.mem_flatten.mp last
  obtain ⟨p,x,first,rfl⟩ := SourceMarkWords.exists_read_of_mem (inSource _ mem)
  rw [at_node,CompiledForkBeta.initial_subtree] at first
  cases hit : Source.subtermAt s.erase p with
  | none => simp [hit] at first
  | some term =>
    have stamp : rootMark (CompiledForkBeta.stamp p term) = ⟨p,[]⟩ := by cases term <;> rfl
    simp only [hit,Option.map_some,stamp,Option.some.injEq] at first
    subst x
    obtain rfl : m.origin = p := by simpa [SourceMarkWords.code] using node
    rw [CompiledIdentityWindows.erased_subtree] at hit
    obtain ⟨original,lookup,_⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨_,by rw [at_node,lookup]; rfl⟩

/-- Record the address *in the chosen earlier state* and the old mark there.
    Refreshing addresses is proof-side, and retains distinct dynamic copies
    even when their original lambda positions coincide. -/
def parent (s image : Marked) (p : Addr) : Option (Addr × Mark) := do
  let q ← originAt image p
  return (q, ← RepeatedSource.markAt s q)

def wire (s : Marked) (xs : List Addr) (v b : Addr) : Option ((Addr × Mark) × (Addr × Mark)) := do
  let image ← run (initial s.erase) xs
  guard (Source.binderAt image.erase v == some b)
  return (← parent s image v, ← parent s image b)

private theorem parent_initial (s : Marked) (p : Addr) :
    parent s (initial s.erase) p = (RepeatedSource.markAt s p).map (Prod.mk p) := by
  simp only [parent,originAt,at_node,CompiledForkBeta.initial_subtree,CompiledIdentityWindows.erased_subtree]
  cases h : RepeatedLocalHistory.subtree s p with
  | none => rfl
  | some part => cases part <;> simp [Marked.erase,CompiledForkBeta.stamp,rootMark,h]

private theorem parent_exists (ran : run (initial s.erase) xs = some u) (atV : Source.subtermAt u.erase p = some obj) :
    ∃ old, parent s u p = some old := by
  rw [CompiledIdentityWindows.erased_subtree] at atV
  obtain ⟨t,found,_⟩ := Option.map_eq_some_iff.mp atV
  have here : RepeatedSource.markAt u p = some (rootMark t) := by rw [at_node,found]; rfl
  obtain ⟨old,hit⟩ := old_exists ran here
  exact ⟨((rootMark t).origin,old),by simp [parent,originAt,here,hit]⟩

theorem wire_positions (ran : run (initial s.erase) xs = some u) (hit : wire s xs v b = some pair) :
    v ∈ FiniteSourceHistory.addresses u ∧ b ∈ FiniteSourceHistory.addresses u := by
  by_cases bound : Source.binderAt u.erase v = some b
  · cases hv : RepeatedSource.markAt u v <;> cases hb : RepeatedSource.markAt u b <;>
      first | exact ⟨SourceMarkWords.address_mem hv,SourceMarkWords.address_mem hb⟩ |
        simp [wire,ran,bound,guard,parent,originAt,hv,hb] at hit
  · simp [wire,ran,bound,guard] at hit
    cases hit

/-- Successful observations exactly cover the actual physical root bindings,
    including binders outside any previously selected source region. -/
theorem wire_domain {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    (g : Graph.Net AG.signature N B W) (root : B) (ran : run (initial s.erase) xs = some u)
    (matching : AG.Matches g root (encode u.erase)) :
    (wire s xs v b).isSome = true ↔ LampingProjection.AccessBinds g root v b := by
  rw [LampingProjection.accessBinds_iff _ _ matching]
  by_cases bound : Source.binderAt u.erase v = some b
  · obtain ⟨body,q,split,lam,leaf⟩ := LexicalSubterm.binder_iff.mp bound
    have atV : Source.subtermAt u.erase v = some (.var (q.count .body)) := by
      rw [split,LampingProjection.descend lam]; exact leaf
    obtain ⟨_,varP⟩ := parent_exists ran atV
    obtain ⟨_,lamP⟩ := parent_exists ran lam
    simp [wire,ran,bound,varP,lamP,guard]
  · simp [wire,ran,bound,guard]

/-- Both the domain and the two earlier marked endpoints are invariant.
    No restriction is placed on the nesting of members of a selection. -/
theorem wire_permutation {l r : Lambda.ParallelHistory (encode s.erase) dst} (perm : Lambda.PermEq l r) :
    wire s (l.derivation.paths.map address) = wire s (r.derivation.paths.map address) := by
  have erased := congrArg encode (FiniteSourceHistory.initial_erase s.erase)
  obtain ⟨a,b,ra,rb,ha,hb,origins⟩ := permutation perm erased
  funext v binder
  simp [wire,ra,rb,parent,origins,LampingProjection.encode_injective (ha.trans hb.symm)]

/-- Pull the final wire back to the two actual occurrences immediately
    after a chosen source event. Use that event's input to interpret the
    independent native sockets. No equality of variable and binder origins
    or choice of patch enters the query. -/
def Cell (s u : Marked) (xs : List Addr) (r : RefState) (p n : Nat) (i j : Bool) (v b : Addr) : Prop :=
  ∃ (left right : LampingForkIncidence.Pin) (var lam : Addr × Mark) (varUse leaf lamUse owner : Addr),
    LampingForkIncidence.pin r p .dupPos i = some left ∧ LampingForkIncidence.pin r n .dupNeg j = some right ∧
    wire u xs v b = some (var,lam) ∧
    SourceMarkWords.origins s (SourceMarkWords.code var.2) = some [varUse,leaf] ∧
    SourceMarkWords.origins s (SourceMarkWords.code lam.2) = some [lamUse,owner] ∧
    left.sees lamUse leaf owner ∧ right.sees varUse leaf owner

instance (pin : LampingForkIncidence.Pin) (a v b : Addr) : Decidable (pin.sees a v b) := by
  unfold LampingForkIncidence.Pin.sees
  cases pin.focus <;> infer_instance

private def pairOf : List Addr → Option (Addr × Addr)
  | [a,b] => some (a,b)
  | _ => none

private theorem pairOf_eq (xs : List Addr) : pairOf xs = some (a,b) ↔ xs = [a,b] := by
  match xs with
  | [] | [_] | _ :: _ :: _ :: _ => simp [pairOf]
  | [x,y] => simp [pairOf]

/-- Executable membership in this proof-side four-port relation. -/
def check (s u : Marked) (xs : List Addr) (r : RefState) (p n : Nat) (i j : Bool) (v b : Addr) : Bool :=
  (do
    let left ← LampingForkIncidence.pin r p .dupPos i
    let right ← LampingForkIncidence.pin r n .dupNeg j
    let (var,lam) ← wire u xs v b
    let (varUse,leaf) ← (SourceMarkWords.origins s (SourceMarkWords.code var.2)).bind pairOf
    let (lamUse,owner) ← (SourceMarkWords.origins s (SourceMarkWords.code lam.2)).bind pairOf
    return decide (left.sees lamUse leaf owner ∧ right.sees varUse leaf owner)).getD false

theorem check_iff : check s u xs r p n i j v b = true ↔ Cell s u xs r p n i j v b := by
  unfold check Cell
  have yes (ans : Option Bool) : ans.getD false = true ↔ ans = some true := by cases ans <;> simp
  rw [yes]
  simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,
    Option.some.injEq,decide_eq_true_eq,pairOf_eq]
  grind

theorem cell_permutation {l r : Lambda.ParallelHistory (encode u.erase) dst} (perm : Lambda.PermEq l r) :
    Cell s u (l.derivation.paths.map address) = Cell s u (r.derivation.paths.map address) := by
  unfold Cell
  rw [wire_permutation perm]

/-- With an empty residual development this gives the existing physical
    four-port specification, for every socket and proposed binder. -/
theorem cell_nil {N B W : Type} [Graph.FiniteNames N] [Graph.FiniteNames B] [Graph.FiniteNames W]
    (g : Graph.Net AG.signature N B W) (root : B) (matching : AG.Matches g root (encode u.erase)) :
    Cell s u [] r p n i j v b ↔ LampingForkIncidence.Cell g root s u r p n i j v b := by
  simp only [Cell,wire,run,Bind.bind,Option.bind,parent_initial,FiniteSourceHistory.initial_erase,
    LampingForkIncidence.Cell,LampingForkIncidence.Wire,SourceEventOrigins.read,
    LampingProjection.accessBinds_iff _ _ matching]
  cases hv : RepeatedSource.markAt u v <;> cases hb : RepeatedSource.markAt u b <;>
    by_cases bound : Source.binderAt u.erase v = some b <;> simp [guard,bound] <;> grind

/-- Every member of the computed physical fibre can be taken first. The
    remaining development may duplicate, move or erase nodes of its result.
    All its complete realizations give the same earlier endpoints for each
    final wire and answer exactly the bindings in the physical successor. -/
theorem family_wires (ct : t.Closed) (past : Lambda.ParallelHistory (encode t) mid)
    (complete : Lambda.CompleteDerivation past) (chosen : Lambda.RedexOcc mid) :
    ∃ s : Marked, run (initial t) (past.derivation.paths.map address) = some s ∧ encode s.erase = mid ∧
    ∃ members before after_, LampingProjection.familyAt (encode t) past.derivation.paths chosen.val = some members ∧
      LampingProjection.FamilyAccess (encode t) (encode s.erase) (Lambda.Marked.mark members (encode s.erase)).dev.erase
        members before after_ ∧
      ∀ {cut u} (fire : step s cut = some u), cut.map direction ∈ members →
        let beta := Lambda.singleContraction (LampingProjection.beta_at fire)
        let dst := (Lambda.Marked.mark members (encode s.erase)).dev.erase
        ∃ tail : Lambda.ParallelStep (beta.residualSet members) (encode u.erase) dst,
          Lambda.PermEq (.single (LampingProjection.developSelection members (encode s.erase)))
            ((Lambda.ParallelHistory.single beta).append (.single tail)) ∧
          ∀ {otherDst} (other : Lambda.ParallelStep (beta.residualSet members) (encode u.erase) otherDst),
            otherDst = dst ∧ wire u (other.paths.map address) = wire u (tail.paths.map address) ∧
            ∀ v b, (wire u (other.paths.map address) v b).isSome = true ↔
              LampingProjection.AccessBinds after_.net (.inl ()) v b := by
  obtain ⟨s,ranSource,e⟩ := LampingProjection.replay_history (s := initial t) past.derivation.valid
    (congrArg encode (FiniteSourceHistory.initial_erase _))
  subst mid
  refine ⟨s,ranSource,rfl,?_⟩
  obtain ⟨members,before,after_,found,stage⟩ := LampingProjection.realize_current
    ((LampingProjection.index_scoped t 0).mpr ct) past complete chosen
  refine ⟨members,before,after_,found,stage,?_⟩
  intro cut u fire mem
  have beta := LampingProjection.beta_at fire
  let red : Lambda.RedexOcc (encode s.erase) := ⟨_,beta.redex⟩
  obtain ⟨_,head,tail,perm⟩ := (LampingProjection.developSelection members _).selected_factor red mem
  cases beta.unique head
  refine ⟨tail,perm,?_⟩
  intro otherDst other
  have e := other.endpoint tail
  subst otherDst
  refine ⟨rfl,?_,?_⟩
  · simpa only [Lambda.ParallelHistory.single_derivation] using wire_permutation (.development other tail)
  obtain ⟨image,ran,eq⟩ := LampingProjection.replay_history (s := initial u.erase) other.derivation.valid
    (congrArg encode (FiniteSourceHistory.initial_erase _))
  exact fun v b => wire_domain _ _ ran (eq.symm ▸ stage.after_matches)

end S8S10.PortOrigin.LampingResidualOrigins
