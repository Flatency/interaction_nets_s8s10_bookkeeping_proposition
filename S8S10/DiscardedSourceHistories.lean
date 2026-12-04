import S8S10.SourceMarkSubstitution
import S8S10.SourceHistoryPrefix
import S8S10.NeededResultSpec
import S8S10.IdentityOperandCells

namespace S8S10.PortOrigin.DiscardedSourceHistories

open Source (Addr)
open Development (Mark Marked Image inst liftImage)
open FiniteSourceHistory (step run initial step_body step_fn step_arg run_append)
open CompiledForkBeta (stamp)
open SourceMarkSubstitution (lift expand)
open RepeatedSource (markAt)

private theorem subst_fixed (b : Marked) (sc : b.erase.Scoped depth) (σ : Nat → Image)
    (fixed : ∀ k, k < depth → σ k = .index k) : b.subst σ = b := by
  induction b generalizing depth σ with
  | var m k => simp [Marked.subst,fixed k sc]
  | lam m b ih =>
    apply congrArg (Marked.lam m)
    apply ih sc
    intro k hk
    cases k with
    | zero => rfl
    | succ k => simp [liftImage,fixed k (Nat.lt_of_succ_lt_succ hk)]
  | app m f x hf hx =>
    simp only [Marked.subst, hf sc.1 σ fixed, hx sc.2 σ fixed]

/-- An unused substitution leaves all origin words in a closed body intact. -/
theorem discard (cb : b.erase.Closed) (a : Marked) : inst b a = b :=
  subst_fixed b cb _ (fun _ h => (Nat.not_lt_zero _ h).elim)

abbrev wrapped (appMark lamMark : Mark) (b a : Marked) : Marked := .app appMark (.lam lamMark b) a

/-- Addresses in the current term, up to the first contraction of the outer redex. -/
abbrev Move := Sum Addr Addr

def address : Move → Addr
  | .inl p => .fn :: .body :: p
  | .inr p => .arg :: p

def bodyMoves (moves : List Move) := moves.filterMap (fun m => m.elim some (fun _ => none))
def argumentMoves (moves : List Move) := moves.filterMap (fun m => m.elim (fun _ => none) some)

private theorem body_step (am lm : Mark) (b a : Marked) (p : Addr) :
    step (wrapped am lm b a) (address (.inl p)) =
      (step b p).map (fun b' => wrapped am lm b' a) := by
  simp only [wrapped,address,step_fn,step_body,Option.map_map]
  rfl

private theorem arg_step (am lm : Mark) (b a : Marked) (p : Addr) :
    step (wrapped am lm b a) (address (.inr p)) =
      (step a p).map (wrapped am lm b) := step_arg .. 

/-- Exact legality of any interleaving before the outer beta. The two
    component scripts are extracted from its addresses. -/
theorem before (am lm : Mark) (b a : Marked) (moves : List Move) :
    run (wrapped am lm b a) (moves.map address) =
      (do let b' ← run b (bodyMoves moves)
          let a' ← run a (argumentMoves moves)
          return wrapped am lm b' a') := by
  induction moves generalizing b a with
  | nil => rfl
  | cons m rest ih =>
    cases m with
    | inl p =>
      simp only [List.map_cons,run,bodyMoves,argumentMoves,List.filterMap_cons,Sum.elim_inl]
      rw [body_step]
      cases h : step b p <;> first | rfl | exact ih _ _
    | inr p =>
      simp only [List.map_cons,run,bodyMoves,argumentMoves,List.filterMap_cons,Sum.elim_inr]
      rw [arg_step]
      cases h : step a p with
      | none =>
        change none = (run b (bodyMoves rest)).bind (fun _ => none)
        cases run b (bodyMoves rest) <;> rfl
      | some a' => exact ih _ a'

private theorem parsed_step (am lm : Mark) (b a : Marked)
    (proper : p ≠ []) (legal : step (wrapped am lm b a) p = some s) :
    ∃ m b' a', p = address m ∧ s = wrapped am lm b' a' := by
  cases p with
  | nil => contradiction
  | cons d q =>
    cases d with
    | body => cases legal
    | arg =>
      obtain ⟨a',_,eq⟩ := Option.map_eq_some_iff.mp ((arg_step am lm b a q).symm.trans legal)
      exact ⟨.inr q,b,a',rfl,eq.symm⟩
    | fn =>
      cases q with
      | nil => cases legal
      | cons e q =>
        cases e with
        | fn | arg => cases legal
        | body =>
          obtain ⟨b',_,eq⟩ := Option.map_eq_some_iff.mp ((body_step am lm b a q).symm.trans legal)
          exact ⟨.inl q,b',a,rfl,eq.symm⟩

/-- Every legal ordinary prefix before the outer beta admits this split. -/
theorem parse (legal : run (wrapped am lm b a) ps = some s) (proper : [] ∉ ps) :
    ∃ moves : List Move, moves.map address = ps := by
  induction ps generalizing b a with
  | nil => exact ⟨[],rfl⟩
  | cons p ps ih =>
    obtain ⟨u,one,rest⟩ := Option.bind_eq_some_iff.mp legal
    obtain ⟨m,b',a',rfl,rfl⟩ := parsed_step _ _ _ _ (fun e => proper (e ▸ List.mem_cons_self)) one
    obtain ⟨moves,rfl⟩ := ih rest (fun h => proper (List.mem_cons_of_mem _ h))
    exact ⟨m :: moves,rfl⟩

/-- Evaluate the very same source script across the erasing beta. A selected
    illegal argument step still fails. Every successful operand history is
    forgotten once the outer binder is removed. -/
theorem across (cb : b.erase.Closed) (am lm : Mark) (a : Marked) (moves : List Move) (post : List Addr) :
    run (wrapped am lm b a) (moves.map address ++ [] :: post) =
      (do let _ ← run a (argumentMoves moves)
          run b (bodyMoves moves ++ post)) := by
  rw [run_append,before,run_append]
  cases body : run b (bodyMoves moves) with
  | none => cases run a (argumentMoves moves) <;> rfl
  | some b' =>
    have closed := (FiniteSourceHistory.reach_of_run body).erase.scoped cb
    cases run a (argumentMoves moves) with
    | none => rfl
    | some a' => exact congrArg (fun t => run t post) (discard closed a')

def bodyOrigin (p : Addr) : Mark := ⟨.fn :: .body :: p,[]⟩

/-- Both origin and every use in the copy history have the same two-branch
    lexical prefix. Removing it recovers the original dynamic occurrence. -/
theorem unprefix (m : Mark) :
    let lifted := expand bodyOrigin m
    (⟨lifted.origin.drop 2, lifted.copies.map (List.drop 2)⟩ : Mark) = m := by
  cases m with
  | mk orig copies =>
    have copyList : copies.flatMap (SourceMarkWords.code ∘ bodyOrigin) =
        copies.map (fun p => Branch.fn :: .body :: p) := by
      induction copies with
      | nil => rfl
      | cons p ps ih => exact congrArg ((Branch.fn :: .body :: p) :: ·) ih
    change (⟨orig,((copies.flatMap (SourceMarkWords.code ∘ bodyOrigin)) ++ []).map (List.drop 2)⟩ : Mark) = _
    rw [copyList]
    simp [List.map_map,Function.comp_def]

theorem injective : Function.Injective (expand bodyOrigin) := fun x y same =>
  (unprefix x).symm.trans ((congrArg (fun m : Mark => (⟨m.origin.drop 2,m.copies.map (List.drop 2)⟩ : Mark)) same).trans (unprefix y))

private theorem stamped (t : Term) : initial t = stamp [] t := by
  simpa [RepeatedLocalHistory.subtree,Source.subtermAt] using CompiledForkBeta.initial_subtree t []

private theorem body_stamp (t : Term) (p : Addr) :
    stamp (.fn :: .body :: p) t = lift bodyOrigin (stamp p t) := by
  induction t generalizing p with
  | var => rfl
  | lam b ih => exact congrArg (Marked.lam (bodyOrigin p)) (ih (p ++ [Branch.body]))
  | app f x hf hx =>
    exact congr (congrArg (Marked.app (bodyOrigin p)) (hf (p ++ [Branch.fn]))) (hx (p ++ [Branch.arg]))

abbrev program (b a : Term) := Term.app (.lam b) a

/-- Any finite source history whose first outer beta has been exposed factors
    through a legal history of the body. Both sides include all origin marks.
    The discarded operand may have taken any finite sequence of beta steps. -/
theorem project (cb : b.Closed) (legal : run (initial (program b a)) (pre ++ [] :: post) = some s)
    (first : [] ∉ pre) :
    ∃ (moves : List Move) (u : Marked), moves.map address = pre ∧ run (initial b) (bodyMoves moves ++ post) = some u ∧
      s = lift bodyOrigin u := by
  rw [stamped] at legal
  let am : Mark := ⟨[],[]⟩
  let lm : Mark := ⟨[.fn],[]⟩
  let body := stamp [.fn,.body] b
  let arg := stamp [.arg] a
  change run (wrapped am lm body arg) (pre ++ [] :: post) = some s at legal
  obtain ⟨v,ran,_⟩ := Option.bind_eq_some_iff.mp ((run_append ..).symm.trans legal)
  obtain ⟨moves,rfl⟩ := parse ran first
  have closed : body.erase.Closed := (CompiledForkBeta.stamp_erase b _).symm ▸ cb
  rw [across closed] at legal
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp legal
  change run (stamp (.fn :: .body :: []) b) (bodyMoves moves ++ post) = some s at tail
  rw [body_stamp,← stamped,SourceMarkSubstitution.run_eq] at tail
  obtain ⟨u,ok,eq⟩ := Option.map_eq_some_iff.mp tail
  exact ⟨moves,u,rfl,ok,eq.symm⟩

open IdentityOperandCells (Candidates cell wire read mapPair mapCells)

/-- Inspect both marks of every actual lexical wire under a source-word embedding. -/
theorem cells (env : Addr → Mark) (s : Marked) (ports : Candidates) :
    read (lift env s) ports = mapCells (expand env) (read s ports) := by
  have one (p : Addr) : wire (lift env s) p = (wire s p).map (mapPair (expand env)) := by
    simp only [wire,SourceMarkSubstitution.erase,SourceMarkSubstitution.at_path]
    cases h : Source.binderAt s.erase p with
    | none => rfl
    | some b =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases markAt s p <;> cases markAt s b <;> rfl
  have many (ps : List Addr) : cell (lift env s) ps = (cell s ps).map (List.map (mapPair (expand env))) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      unfold cell at *
      simp only [List.mapM_cons,one,ih]
      cases wire s p <;> cases List.mapM (wire s) ps <;> rfl
  exact funext fun i => funext fun j => many (ports i j)

/-- Compare the sets of all four-port reports on the two terms after the
    erasing beta. This includes partially unreadable tables. -/
theorem reports_iff (cb : b.Closed) (a : Term) (ports : Candidates) (rows : FanJointWitness.Cells) :
    (∃ pre post s, [] ∉ pre ∧ run (initial (program b a)) (pre ++ [] :: post) = some s ∧ read s ports = rows) ↔
    ∃ ps u, run (initial b) ps = some u ∧ mapCells (expand bodyOrigin) (read u ports) = rows := by
  constructor
  · rintro ⟨pre,post,s,first,legal,rfl⟩
    obtain ⟨moves,u,_,ran,rfl⟩ := project cb legal first
    exact ⟨_,u,ran,(cells ..).symm⟩
  · rintro ⟨ps,u,ran,rfl⟩
    refine ⟨[],ps,lift bodyOrigin u,List.not_mem_nil,?_,cells ..⟩
    have h := across (b := stamp [.fn,.body] b)
      ((CompiledForkBeta.stamp_erase b _).symm ▸ cb) ⟨[],[]⟩ ⟨[.fn],[]⟩ (stamp [.arg] a) [] ps
    change run (stamp [] (program b a)) ([] :: ps) = run (stamp (.fn :: .body :: []) b) ps at h
    rw [body_stamp,SourceMarkSubstitution.run_eq,← stamped b,ran] at h
    simpa only [stamped,List.nil_append] using h

/-- All optional decisions, including failure to select either patch, have
    exactly the same attainable outcomes. -/
theorem choices_iff (cb : b.Closed) (a : Term) (ports : Candidates) (d : Option Bool) :
    (∃ pre post s, [] ∉ pre ∧ run (initial (program b a)) (pre ++ [] :: post) = some s ∧
      BindingChoice.select (read s ports) = d) ↔
    ∃ ps u, run (initial b) ps = some u ∧ BindingChoice.select (read u ports) = d := by
  constructor
  · rintro ⟨pre,post,s,first,tr,selected⟩
    obtain ⟨moves,u,_,ran,rfl⟩ := project cb tr first
    exact ⟨_,u,ran,by simpa only [cells,IdentityOperandCells.select_mapCells] using selected⟩
  · rintro ⟨ps,u,ran,selected⟩
    obtain ⟨pre,post,s,first,tr,eq⟩ := (reports_iff cb a ports _).mpr ⟨ps,u,ran,rfl⟩
    exact ⟨pre,post,s,first,tr,by rwa [eq,IdentityOperandCells.select_mapCells]⟩

theorem next (cb : b.Closed) (a : Term) : (program b a).nextBeta = some b := by
  have h := congrArg Marked.erase (discard (b := stamp [] b)
    ((CompiledForkBeta.stamp_erase b _).symm ▸ cb) (stamp [] a))
  simp only [Development.erase_inst,CompiledForkBeta.stamp_erase] at h
  exact congrArg some h

/-- Flatency's source standardization yields the same normal-form condition
    for every closed body, even with an open or divergent discarded argument. -/
theorem normalForm (cb : b.Closed) (a v : Term) : (program b a).NormalFormOf v ↔ b.NormalFormOf v := by
  constructor
  · intro nf
    obtain ⟨norm,k,steps⟩ := LampingFrozenCompleteness.normalFormOf_iff.mp nf
    cases steps with
    | nil => cases norm
    | cons first rest =>
      apply LampingFrozenCompleteness.normalFormOf_iff.mpr
      exact ⟨norm,_,(Option.some.inj ((next cb a).symm.trans first)).symm ▸ rest⟩
  · intro nf
    exact ⟨.step (Term.nextBeta_sound (next cb a)) nf.1,nf.2⟩

/-- The observable answer is that of the actual upstream graph programs. -/
theorem needed (cb : b.Closed) (cw : (program b a).Closed) (v : Term) :
    (∃ h, NeededResultSpec.result cw h = LampingProjection.encode v) ↔
      ∃ h, NeededResultSpec.result cb h = LampingProjection.encode v := by
  rw [← NeededResultSpec.graph_result_iff cw,← NeededResultSpec.graph_result_iff cb,
    LampingProjection.lampingResult_iff cw,LampingProjection.lampingResult_iff cb]
  exact normalForm cb a v

end S8S10.PortOrigin.DiscardedSourceHistories
