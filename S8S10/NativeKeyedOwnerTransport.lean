import S8S10.NativeKeyedDependencyAncestry

namespace S8S10.PortOrigin.NativeKeyedOwnerTransport
open NativeReadCorridorTransfer (Move)
open NativeBalancedFanRead (positions)
open NativeKeyedBetaScopeDemand (queried)

/-- Finite old-cursor alignment under a physical owner map. Lambda owners
and binder queries may change, while corresponding lexical positions do not.
No decoded term or target read is part of this relation. -/
def Aligned (left : Move K) (right : Move L) (ownerMap : Nat → Nat) :
    Nat → FanContext.Context K → FanContext.Context L → Endpoint → Endpoint → Prop
  | 0,_,_,_,_ => True
  | k+1,ctx,other,e,q =>
    let (v,next) := left e ctx
    let (w,next') := right q other
    match v,w with
    | .stuck,.stuck => True
    | .binder n,.binder n' => n' = ownerMap n
    | .abstraction n,.abstraction n' => n' = ownerMap n ∧
        Aligned left right ownerMap k next next' (.port n 2) (.port n' 2)
    | .application f a,.application f' a' =>
        Aligned left right ownerMap k next next' f f' ∧ Aligned left right ownerMap k next next' a a'
    | .follow p,.follow p' => Aligned left right ownerMap k next next' p p'
    | _,_ => False

private theorem positions_cons (n x : Nat) (env : List Nat) :
    positions (x :: env) n = (if x = n then [0] else []) ++ (positions env n).map Nat.succ := by
  unfold positions
  rw [List.zipIdx_cons,List.zipIdx_succ,List.filterMap_cons,List.filterMap_map,List.map_filterMap]
  by_cases eq : x = n <;> simp [eq,Function.comp_def]

/-- Injectivity preserves ALL occurrences, so singleton lookup remains
singleton even when environments contain other repeated owner IDs. -/
theorem positions_map (injective : Function.Injective ownerMap) (env : List Nat) (n : Nat) :
    positions (env.map ownerMap) (ownerMap n) = positions env n := by
  induction env with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,positions_cons,ih]
    have eq : ownerMap x = ownerMap n ↔ x = n := ⟨fun h => injective h,congrArg ownerMap⟩
    simp only [eq]

/-- Actual strict indexed decoding is preserved under paired physical
owners and the corresponding lexical environment map, including under λ. -/
theorem read_transfer (injective : Function.Injective ownerMap)
    (same : Aligned left right ownerMap fuel ctx other e q)
    (old : NativeBalancedFanRead.decode left fuel env ctx e = some t) :
    NativeBalancedFanRead.decode right fuel (env.map ownerMap) other q = some t := by
  induction fuel generalizing env ctx other e q t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨v,next,step⟩ : ∃ v next, left e ctx = (v,next) := ⟨_,_,rfl⟩
    obtain ⟨w,next',step'⟩ : ∃ w next', right q other = (w,next') := ⟨_,_,rfl⟩
    cases v <;> cases w <;> simp only [Aligned,step,step'] at same <;> try contradiction
    all_goals simp only [NativeBalancedFanRead.decode.eq_2,step] at old
    case stuck.stuck => contradiction
    case binder.binder n n' =>
      subst n'
      simpa only [NativeBalancedFanRead.decode.eq_2,step',positions_map injective] using old
    case abstraction.abstraction n n' =>
      obtain ⟨b,hit,rfl⟩ := Option.map_eq_some_iff.mp old
      obtain ⟨rfl,child⟩ := same
      simp only [NativeBalancedFanRead.decode.eq_2,step']
      exact congrArg (Option.map Term.lam) (ih child hit)
    case application.application f a f' a' =>
      obtain ⟨fn,lh,rest⟩ := Option.bind_eq_some_iff.mp old
      obtain ⟨arg,rh,rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [NativeBalancedFanRead.decode.eq_2,step',ih same.1 lh,ih same.2 rh,Option.bind_some,Option.map_some]
    case follow.follow p p' =>
      simpa only [NativeBalancedFanRead.decode.eq_2,step'] using ih same old

/-- The same alignment transports the physical query footprint, rather
than pretending the original physical binder ID remains fixed. -/
theorem queries_map (same : Aligned left right ownerMap fuel ctx other e q) :
    queried right fuel other q = (queried left fuel ctx e).map ownerMap := by
  induction fuel generalizing ctx other e q with
  | zero => rfl
  | succ k ih =>
    obtain ⟨v,next,step⟩ : ∃ v next, left e ctx = (v,next) := ⟨_,_,rfl⟩
    obtain ⟨w,next',step'⟩ : ∃ w next', right q other = (w,next') := ⟨_,_,rfl⟩
    cases v <;> cases w <;> simp only [Aligned,step,step'] at same <;> try contradiction
    all_goals simp only [queried,step,step']
    case stuck.stuck => rfl
    case binder.binder n n' => simp only [same,List.map_cons,List.map_nil]
    case abstraction.abstraction n n' => exact ih same.2
    case application.application f a f' a' => rw [ih same.1,ih same.2,List.map_append]
    case follow.follow p p' => exact ih same

/-- Capture exclusion transfers when the paired owner map fixes the
inserted frames. Internal and free queries are treated by the same exact
singleton-position map, without asserting all queries are outer owners. -/
theorem avoid_transfer {locals : List Nat} (injective : Function.Injective ownerMap)
    (same : Aligned left right ownerMap fuel ctx other e q)
    (fixed : ∀ n ∈ locals, ownerMap n = n)
    (safe : ∀ n ∈ queried left fuel ctx e, n ∉ locals) :
    ∀ n ∈ queried right fuel other q, n ∉ locals := by
  intro n asked member
  rw [queries_map same] at asked
  obtain ⟨m,old,rfl⟩ := List.mem_map.mp asked
  have eq : ownerMap m = m := injective (fixed _ member)
  exact safe m old (eq ▸ member)

/-- Dependencies transport with their physical owner, rather than keeping
a stale owner ID while moving to the paired lexical occurrence. -/
theorem dependency_transfer (injective : Function.Injective ownerMap)
    (need : NativeKeyedCutDependency.Needs left owner fuel ctx e)
    (same : Aligned left right ownerMap fuel ctx other e q) :
    NativeKeyedCutDependency.Needs right (ownerMap owner) fuel other q := by
  induction need generalizing other q with
  | binder step =>
    obtain ⟨v,next,move⟩ : ∃ v next, right q other = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [Aligned,step,move] at same <;> try contradiction
    subst_vars
    exact .binder move
  | lam step different tail ih =>
    obtain ⟨v,next,move⟩ : ∃ v next, right q other = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [Aligned,step,move] at same <;> try contradiction
    obtain ⟨rfl,child⟩ := same
    exact .lam move (fun eq => different (injective eq)) (ih child)
  | fn step tail ih =>
    obtain ⟨v,next,move⟩ : ∃ v next, right q other = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [Aligned,step,move] at same <;> try contradiction
    exact .fn move (ih same.1)
  | arg step tail ih =>
    obtain ⟨v,next,move⟩ : ∃ v next, right q other = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [Aligned,step,move] at same <;> try contradiction
    exact .arg move (ih same.2)
  | follow step tail ih =>
    obtain ⟨v,next,move⟩ : ∃ v next, right q other = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [Aligned,step,move] at same <;> try contradiction
    exact .follow move (ih same)

/-- Ordinary same-owner compatibility is the identity-map instance. -/
theorem of_compatible (same : NativeKeyedBetaBody.Compatible m fuel ctx other e) :
    Aligned m m id fuel ctx other e e := by
  induction fuel generalizing ctx other e with
  | zero => trivial
  | succ k ih =>
    obtain ⟨v,next,step⟩ : ∃ v next, m e ctx = (v,next) := ⟨_,_,rfl⟩
    have head := same.1
    have child := same.2
    have step' : m e other = (v,(m e other).2) :=
      Prod.ext (by simpa only [step] using head.symm) rfl
    rw [Aligned,step,step']
    cases v <;> simp only [step] at child <;> dsimp only
    case abstraction n => exact ⟨rfl,ih child⟩
    case application f a => exact ⟨ih child.1,ih child.2⟩
    case follow q => exact ih child
    all_goals trivial

/-- Physical survival depends on old heads and entries, so ordinary
Compatible transports it even though the arriving stacks differ. -/
theorem safe_transfer [DecidableEq K] {key : Nat → Tag → K}
    (same : NativeKeyedBetaBody.Compatible (NativeBalancedFanRead.rawMove g key) fuel ctx other e)
    (safe : NativeKeyedBetaLeaf.ReadSafe g key i j fuel ctx e) :
    NativeKeyedBetaLeaf.ReadSafe g key i j fuel other e := by
  induction fuel generalizing ctx other e with
  | zero => trivial
  | succ k ih =>
    refine ⟨safe.1,?_⟩
    have head := same.1
    have child := same.2
    have kept := safe.2
    obtain ⟨v,next,step⟩ : ∃ v next, NativeBalancedFanRead.rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    have step' : NativeBalancedFanRead.rawMove g key e other =
        (v,(NativeBalancedFanRead.rawMove g key e other).2) := by
      exact Prod.ext (by simpa only [step] using head.symm) rfl
    cases v <;> simp only [step] at child kept <;> rw [step'] <;> dsimp only
    case abstraction n => exact ⟨kept.1,ih child kept.2⟩
    case application f a => exact ⟨⟨kept.1.1,ih child.1 kept.1.2⟩,⟨kept.2.1,ih child.2 kept.2.2⟩⟩
    case follow q => exact ⟨kept.1,ih child kept.2⟩

end S8S10.PortOrigin.NativeKeyedOwnerTransport
