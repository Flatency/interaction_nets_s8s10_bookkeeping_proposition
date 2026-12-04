import S8S10.GroupedBetaProjection
import S8S10.GroupedRequestMachine

namespace S8S10.PortOrigin.CompiledForkBeta

open Compiler.CompiledForks (Origin rootLookup)
open Compiler.BinderUsePartition (Tree)
open GroupedRequestOrigins
open GroupedRequestMachine (rootRequest absoluteUses)
open Source (Addr subtermAt)
open Development (Mark Marked)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open FiniteSourceHistory (initial step)

/-- Give a subtree the addresses it has at a specified position in the input. -/
def stamp (base : Addr) : Term → Marked
  | .var k => .var ⟨base,[]⟩ k
  | .lam b => .lam ⟨base,[]⟩ (stamp (base ++ [.body]) b)
  | .app f a => .app ⟨base,[]⟩ (stamp (base ++ [.fn]) f) (stamp (base ++ [.arg]) a)

private theorem stamp_initial (src : Term) : initial src = stamp [] src := by
  unfold initial Development.run
  generalize ([] : Addr) = base
  induction src generalizing base with
  | var => rfl
  | lam b ih => exact congrArg (Marked.lam _) (ih _)
  | app f a ihf iha =>
    have pair := congr (congrArg (Marked.app (⟨base,[]⟩ : Mark)) (ihf (base ++ [.fn]))) (iha (base ++ [.arg]))
    cases f <;> exact pair

theorem stamp_erase (t : Term) (base : Addr) : (stamp base t).erase = t := by
  induction t generalizing base <;> simp_all [stamp,Marked.erase]

private theorem subtree_stamp (t : Term) (base p : Addr) :
    subtree (stamp base t) p = (subtermAt t p).map (stamp (base ++ p)) := by
  induction p generalizing t base with
  | nil => simp [subtree,subtermAt]
  | cons edge tail ih =>
    have extend (e : Branch) : (base ++ [e]) ++ tail = base ++ e :: tail := List.append_assoc ..
    cases t <;> cases edge <;> try rfl
    case lam.body b => exact (ih b (base ++ [.body])).trans (congrArg (fun p => (subtermAt b tail).map (stamp p)) (extend .body))
    case app.fn f a => exact (ih f (base ++ [.fn])).trans (congrArg (fun p => (subtermAt f tail).map (stamp p)) (extend .fn))
    case app.arg f a => exact (ih a (base ++ [.arg])).trans (congrArg (fun p => (subtermAt a tail).map (stamp p)) (extend .arg))

theorem initial_subtree (src : Term) (cut : Addr) :
    subtree (initial src) cut = (subtermAt src cut).map (stamp cut) := by
  simpa only [stamp_initial,List.nil_append] using subtree_stamp src [] cut

theorem mark_stamp (t : Term) (base p : Addr) (hit : subtermAt t p = some v) :
    markAt (stamp base t) p = some ⟨base ++ p,[]⟩ := by
  induction p generalizing t base with
  | nil => cases t <;> simp [stamp,markAt]
  | cons edge tail ih =>
    have extend (e : Branch) : (base ++ [e]) ++ tail = base ++ e :: tail := List.append_assoc ..
    cases t <;> cases edge <;> try contradiction
    case lam.body b => exact (ih b (base ++ [.body]) hit).trans (congrArg (fun p => some (⟨p,[]⟩ : Mark)) (extend .body))
    case app.fn f a => exact (ih f (base ++ [.fn]) hit).trans (congrArg (fun p => some (⟨p,[]⟩ : Mark)) (extend .fn))
    case app.arg f a => exact (ih a (base ++ [.arg]) hit).trans (congrArg (fun p => some (⟨p,[]⟩ : Mark)) (extend .arg))

theorem step_here {s : Marked} {cut : Addr}
    (atCut : subtree s cut = some (.app m (.lam owner b) a)) : ∃ u, step s cut = some u := by
  induction cut generalizing s with
  | nil =>
    have eq : s = .app m (.lam owner b) a := by simpa [subtree] using atCut
    subst s
    exact ⟨_,rfl⟩
  | cons edge tail ih =>
    cases s <;> cases edge <;> first | contradiction | (
      obtain ⟨u,hu⟩ := ih atCut
      first | exact ⟨_,by rw [FiniteSourceHistory.step_body,hu]; rfl⟩
            | exact ⟨_,by rw [FiniteSourceHistory.step_fn,hu]; rfl⟩
            | exact ⟨_,by rw [FiniteSourceHistory.step_arg,hu]; rfl⟩)

private theorem group_inputs (b : Term) (base : Addr) (ps : List Addr)
    (bound : ∀ p ∈ ps, subtermAt b p = some (.var (p.count .body))) :
    ps.mapM (inputUse (stamp base b)) = some (ps.map (fun p => (⟨base ++ p,[]⟩ : Mark))) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have head := bound p (by simp)
    have read : inputUse (stamp base b) p = some ⟨base ++ p,[]⟩ := by
      simp [inputUse,guard,stamp_erase,head,mark_stamp b base p head]
    simp [List.mapM_cons,read,ih (fun x hx => bound x (by simp [hx]))]

private theorem subtree_uses {t part : Tree α} {path : List Bool}
    (atPath : subtreeOn t path = some part) : ∀ v ∈ part.uses, v ∈ t.uses := by
  induction path generalizing t with
  | nil => cases atPath; exact fun _ h => h
  | cons b bs ih =>
    cases t with
    | erase | leaf => cases atPath
    | fork id l r =>
      intro v hv
      cases b
      · exact List.mem_append_left _ (ih (t := l) atPath v hv)
      · exact List.mem_append_right _ (ih (t := r) atPath v hv)

private theorem source_copy_marks (owner object : Addr) (sites : List Addr) :
    (History.copy (.source owner) sites (.source object)).marks =
      sites.map (fun p => Lineage.inserted ⟨p,[]⟩ ⟨object,[]⟩) := by
  change ([⟨owner,[]⟩] : List Mark).flatMap (fun o => sites.flatMap (fun p =>
    ([⟨object,[]⟩] : List Mark).map (Lineage.inserted ⟨p,o.copies⟩))) = _
  induction sites with
  | nil => rfl
  | cons p ps ih => simpa using congrArg (List.cons (Lineage.inserted ⟨p,[]⟩ ⟨object,[]⟩)) ih

/-- Follow any existing path below the fork's first copy. All the native
    LAM-copy outputs along the binder tree refine the marks produced by a
    single lexical substitution at the selected source redex. -/
theorem initial_fork_path {A : Placement} {src actual payload : Term} {id : Nat} {d : Origin}
    {cut inner : Addr} (fork : rootLookup A src id = some d)
    (owner : d.owner = cut ++ [.fn]) (redex : subtermAt src cut = some (.app (.lam d.body) actual))
    (lambda : subtermAt actual inner = some (.lam payload)) :
    ∃ q u, rootRequest A src id = some q ∧ step (initial src) cut = some u ∧
      ∀ branch : Bool,
        let arm := if branch then d.right else d.left
        let object := History.source ((cut ++ [.arg]) ++ inner)
        let address := fun (use : Addr × Endpoint) => d.owner ++ .body :: use.1
        ∃ first, localNewborn .lam .dupNeg (some (.syntax object)) (some (.fork q))
            ((nativeRhs false .lam .dupNeg).getD default) branch.toNat = some (.syntax first) ∧
          ∀ path part, subtreeOn arm path = some part → ∃ out,
            descend address (.source d.owner) arm first path = some (part,out) ∧
            (part.uses.map Prod.fst).mapM (fun p => markAt u (cut ++ (p ++ inner))) = some out.marks := by
  have live := (Compiler.CompiledForks.rootLookup_domain A src id).mp
    (Option.isSome_iff_exists.mpr ⟨d,fork⟩)
  obtain ⟨d',hit,valid⟩ := Compiler.CompiledForks.compileRoot_fork A src id live
  have eq : d' = d := Option.some.inj (hit.symm.trans fork)
  subst d'
  obtain ⟨q,req⟩ := Option.isSome_iff_exists.mp ((GroupedRequestMachine.rootRequest_domain ..).mpr live)
  obtain ⟨fromRequest,whereAt,ownerQ,_,groups⟩ := GroupedRequestMachine.rootRequest_lexical req
  have eq : fromRequest = d := Option.some.inj (whereAt.symm.trans fork)
  subst fromRequest
  have atCut := subtree_stamp src [] cut
  rw [redex,List.nil_append] at atCut
  rw [← stamp_initial] at atCut
  obtain ⟨u,fired⟩ := step_here atCut
  refine ⟨q,u,req,fired,?_⟩
  intro branch
  dsimp only
  let object := History.source ((cut ++ [.arg]) ++ inner)
  refine ⟨q.through branch object,(lam_birth q object branch .body).1,?_⟩
  intro path part hitPart
  let arm := if branch then d.right else d.left
  let address := fun (v : Addr × Endpoint) => d.owner ++ .body :: v.1
  have balanced : arm.Balanced := by cases branch <;>
    first | exact valid.split.childrenBalanced.1 | exact valid.split.childrenBalanced.2
  have first : q.through branch object = .copy (.source d.owner) (arm.uses.map address) object := by
    simp only [Request.through,object,Request.copyBase,ownerQ,(groups branch).1]
    rfl
  refine ⟨.copy (.source d.owner) (part.uses.map address) object,?_,?_⟩
  · rw [first,descend_path _ _ _ _ arm balanced,hitPart]
    rfl
  · have bound : ∀ p ∈ part.uses.map Prod.fst, subtermAt d.body p = some (.var (p.count .body)) := by
      intro p hp
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
      have inArm := subtree_uses hitPart v hv
      apply valid.bound
      apply List.mem_map.mpr
      refine ⟨v,?_,rfl⟩
      cases branch
      · exact List.mem_append_left _ inArm
      · exact List.mem_append_right _ inArm
    have inputs := group_inputs d.body ((cut ++ [.fn]) ++ [.body]) _ bound
    have result := group_after_beta fired atCut inputs (mark_stamp actual (cut ++ [.arg]) inner lambda)
    rw [source_copy_marks]
    simpa [address,owner,List.map_map,Function.comp_def,List.append_assoc] using result

/-- Both immediate RHS slots read exactly the corresponding source uses. -/
theorem initial_fork_copy {A : Placement} {src actual payload : Term} {id : Nat} {d : Origin}
    {cut inner : Addr} (fork : rootLookup A src id = some d)
    (owner : d.owner = cut ++ [.fn]) (redex : subtermAt src cut = some (.app (.lam d.body) actual))
    (lambda : subtermAt actual inner = some (.lam payload)) :
    ∃ q u, rootRequest A src id = some q ∧ step (initial src) cut = some u ∧
      ∀ branch : Bool,
        let positions := (if branch then d.right else d.left).uses.map Prod.fst
        let object := History.source ((cut ++ [.arg]) ++ inner)
        ∃ out, localNewborn .lam .dupNeg (some (.syntax object)) (some (.fork q))
            ((nativeRhs false .lam .dupNeg).getD default) branch.toNat = some (.syntax out) ∧
          positions.mapM (fun p => markAt u (cut ++ (p ++ inner))) = some out.marks := by
  obtain ⟨q,u,req,fired,follow⟩ := initial_fork_path fork owner redex lambda
  refine ⟨q,u,req,fired,fun branch => ?_⟩
  obtain ⟨first,birth,next⟩ := follow branch
  obtain ⟨out,eq,read⟩ := next [] _ rfl
  cases Option.some.inj eq
  exact ⟨_,birth,read⟩

end S8S10.PortOrigin.CompiledForkBeta
