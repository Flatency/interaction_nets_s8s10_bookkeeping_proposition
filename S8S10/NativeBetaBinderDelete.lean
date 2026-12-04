import S8S10.NativeBetaEnvironmentRename

/-! Delete one lexical frame by its position, not by banning its node ID.
The old finite read must not select that position (shifted under lambdas).
Repeated binder IDs are allowed. Physical beta support and replacement
leaves remain separate local obligations; no shared invariant is assumed.
-/
namespace S8S10.PortOrigin.NativeBetaBinderDelete

open DemandTransparentRead (readAt view ReadsAt)
open NativeResidualBetaNonDirect (ReadSafe)
open NativeBetaEnvironmentRename (LookupMap)

/-- At the deleted index the value is arbitrary; that case is excluded.
The recursive form makes lifting under a lambda definitionally exact. -/
def lower : Nat → Nat → Nat
  | 0,i => i-1
  | d+1,i => Term.liftRename (lower d) i

/-- No occurrence selects the removed frame. Internal binders increase the
cutoff, so a local variable zero is never mistaken for the removed frame. -/
def avoids (d : Nat) : Term → Bool
  | .var i => i != d
  | .lam b => avoids (d+1) b
  | .app f a => avoids d f && avoids d a

/-- An executable old-reader check. Only successful first-index selections
are tested; views, branches and lambda depth are those of the actual reader. -/
def unusedAt (g : Net Tag) : Nat → List Nat → Endpoint → Nat → Bool
  | 0,_,_,_ => true
  | k+1,env,e,d => match view g e with
    | .binder n => env.idxOf? n != some d
    | .abstraction n => unusedAt g k (n :: env) (.port n 2) (d+1)
    | .application f a => unusedAt g k env f d && unusedAt g k env a d
    | .follow next => unusedAt g k env next d
    | .stuck => true

/-- Exact on every successful old read; neither side mentions a target net
or target environment. Thus this is precisely the no-selected-frame check. -/
theorem unused_eq (hit : readAt g fuel env e = some t) :
    unusedAt g fuel env e d = avoids d t := by
  induction fuel generalizing env e t d with
  | zero => contradiction
  | succ k ih =>
    cases layer : view g e <;> simp only [readAt,layer] at hit
    case stuck => contradiction
    case binder n =>
      obtain ⟨i,index,rfl⟩ := Option.map_eq_some_iff.mp hit
      have old : env.idxOf? n = some i.val := by
        rw [List.idxOf?_eq_map_finIdxOf?_val,index]; rfl
      simp only [unusedAt,layer,old,avoids]
      apply Bool.eq_iff_iff.mpr
      simp
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      simpa only [unusedAt,layer,avoids] using ih (d := d+1) read
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [unusedAt,layer,avoids,ih left,ih right]
    case follow next => simpa only [unusedAt,layer] using ih (d := d) hit

/-- Only indices other than the removed position must be transported. -/
def ExceptLookup (Γ Δ : List Nat) (d : Nat) (ρ : Nat → Nat) : Prop :=
  ∀ n i, i ≠ d → Γ.idxOf? n = some i → Δ.idxOf? n = some (ρ i)

theorem ExceptLookup.cons (h : ExceptLookup Γ Δ d ρ) (n : Nat) :
    ExceptLookup (n :: Γ) (n :: Δ) (d+1) (Term.liftRename ρ) := by
  intro m i away hit
  by_cases eq : n = m
  · subst m
    have zero : i = 0 := by simpa [List.idxOf?_cons] using hit.symm
    subst i
    simp [List.idxOf?_cons,Term.liftRename]
  · simp only [List.idxOf?_cons,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,if_false] at hit ⊢
    obtain ⟨k,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    simp only [h m k (by omega) found,Option.map_some,Term.liftRename]

/-- Restricted lookup correspondence suffices exactly when the successful
old term avoids the excluded index, recursively under every lambda. -/
theorem read_except (h : ExceptLookup Γ Δ d ρ)
    (hit : readAt g fuel Γ e = some t) (noUse : avoids d t = true) :
    readAt g fuel Δ e = some (t.rename ρ) := by
  induction fuel generalizing Γ Δ d ρ e t with
  | zero => contradiction
  | succ k ih =>
    cases layer : view g e <;> simp only [readAt,layer] at hit ⊢
    case stuck => contradiction
    case binder n =>
      obtain ⟨i,index,rfl⟩ := Option.map_eq_some_iff.mp hit
      have old : Γ.idxOf? n = some i.val := by
        rw [List.idxOf?_eq_map_finIdxOf?_val,index]; rfl
      have moved := h n i.val (by simpa [avoids] using noUse) old
      rw [List.idxOf?_eq_map_finIdxOf?_val,Option.map_eq_some_iff] at moved
      obtain ⟨j,found,eq⟩ := moved
      simp only [found,Option.map_some,Term.rename,eq]
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp only [ih (h.cons n) read noUse,Option.map_some,Term.rename]
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      have both := Bool.and_eq_true_iff.mp noUse
      simp only [ih h left both.1,ih h right both.2,Option.bind_some,Option.map_some,Term.rename]
    case follow next => exact ih h hit noUse

/-- Delete the specified occurrence even if its ID appears elsewhere.
First-index lookup, rather than name uniqueness, determines what survives. -/
theorem lookup_delete (pre : List Nat) (removed : Nat) (tail : List Nat) :
    ExceptLookup (pre ++ removed :: tail) (pre ++ tail) pre.length (lower pre.length) := by
  induction pre with
  | nil =>
    intro n i away hit
    by_cases eq : removed = n
    · subst n
      have zero : i = 0 := by simpa [List.idxOf?_cons] using hit.symm
      exact (away zero).elim
    · simp only [List.nil_append,List.idxOf?_cons,beq_eq_false_iff_ne.mpr eq,
        Bool.false_eq_true,if_false] at hit
      obtain ⟨k,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      simpa [lower] using found
  | cons n pre ih => exact ih.cons n

theorem lower_below (h : i < d) : lower d i = i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih => cases i with
    | zero => rfl
    | succ i => simp only [lower,Term.liftRename,ih (i := i) (by omega)]

theorem lower_above (h : d < i) : lower d i = i-1 := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => cases i with
    | zero => omega
    | succ i =>
      simp only [lower,Term.liftRename,ih (i := i) (by omega)]
      omega

/-- Same-fuel deletion for an arbitrary readable graph, including duplicate
IDs. No well-formedness, freshness or target-read assumption is needed. -/
theorem read_delete (hit : readAt g fuel (pre ++ removed :: tail) e = some t)
    (noUse : avoids pre.length t = true) :
    readAt g fuel (pre ++ tail) e = some (t.rename (lower pre.length)) :=
  read_except (lookup_delete pre removed tail) hit noUse

theorem read_delete_checked (hit : readAt g fuel (pre ++ removed :: tail) e = some t)
    (noUse : unusedAt g fuel (pre ++ removed :: tail) e pre.length = true) :
    readAt g fuel (pre ++ tail) e = some (t.rename (lower pre.length)) :=
  read_delete hit ((unused_eq hit).symm.trans noUse)

/-- Compose same-environment physical beta transport with lexical deletion.
The avoidance condition is checked on the old read, before either change. -/
theorem transfer_delete (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (safe : ReadSafe g i j fuel e)
    (hit : readAt g fuel (pre ++ removed :: tail) e = some t)
    (head : ∀ n k, g.HasWire e (.port n k) → (IdentityBetaContext.after g i j).HasWire e' (.port n k))
    (noUse : avoids pre.length t = true) :
    readAt (IdentityBetaContext.after g i j) fuel (pre ++ tail) e' = some (t.rename (lower pre.length)) :=
  read_delete (NativeResidualBetaNonDirect.read_transfer wf live safe hit head) noUse

theorem retained_delete (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (safe : ReadSafe g i j fuel e)
    (hit : readAt g fuel (pre ++ removed :: tail) e = some t)
    (away : e.away i j) (noUse : avoids pre.length t = true) :
    readAt (IdentityBetaContext.after g i j) fuel (pre ++ tail) e = some (t.rename (lower pre.length)) := by
  apply transfer_delete wf live safe hit ?_ noUse
  intro n k wire
  have nodeAway : n ≠ i ∧ n ≠ j := by
    cases fuel with
    | zero => contradiction
    | succ fuel => exact safe.1 n k (ReadbackSockets.mate_of_wire (.of_wellFormed wf) wire)
  exact wire.elim (fun mem => .inl (contract_retains_wire mem away nodeAway))
    (fun mem => .inr (contract_retains_wire mem nodeAway away))

/-- Selecting the deleted position identifies its physical owner and proves
it was not shadowed by the local prefix, even with repeated IDs in the tail. -/
theorem cut_owner {pre tail : List Nat} {removed n : Nat} (hit : (pre ++ removed :: tail).idxOf? n = some pre.length) :
    n = removed ∧ n ∉ pre := by
  induction pre with
  | nil =>
    by_cases eq : removed = n
    · exact ⟨eq.symm,by simp⟩
    · simp only [List.nil_append,List.idxOf?_cons,beq_eq_false_iff_ne.mpr eq,
        Bool.false_eq_true,if_false] at hit
      obtain ⟨k,_,impossible⟩ := Option.map_eq_some_iff.mp hit
      simp at impossible
  | cons a pre ih =>
    by_cases eq : a = n
    · subst n
      simp [List.idxOf?_cons] at hit
    · simp only [List.cons_append,List.idxOf?_cons,beq_eq_false_iff_ne.mpr eq,
        Bool.false_eq_true,if_false] at hit
      obtain ⟨k,found,eqIndex⟩ := Option.map_eq_some_iff.mp hit
      have val : k = pre.length := by simpa using eqIndex
      obtain ⟨owner,missing⟩ := ih (val ▸ found)
      exact ⟨owner,by simp [Ne.symm eq,missing]⟩

/-- Complementary replaced-leaf branch: its old first-index lookup selects
the cut, so the actual binder seam supplies the argument under the locals.
Unlike deletion, this branch intentionally reads the removed frame. -/
theorem substitute_cut_leaf (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (selected : (locals ++ i :: Γ).idxOf? n = some locals.length)
    (path : Compiler.BinderReadPath g use (.port n 1)) (away : use.away i j)
    (safe : ReadSafe g i j fuel (.port j 1)) (hit : readAt g fuel Γ (.port j 1) = some a)
    (fresh : ∀ m ∈ Γ, m ∉ locals) :
    ReadsAt (IdentityBetaContext.after g i j) (locals ++ Γ) use
      (a.rename (fun k => locals.length+k)) := by
  obtain ⟨rfl,_⟩ := cut_owner selected
  exact NativeBetaEnvironmentRename.argument_at_use_weaken wf live path away safe hit fresh

end S8S10.PortOrigin.NativeBetaBinderDelete
