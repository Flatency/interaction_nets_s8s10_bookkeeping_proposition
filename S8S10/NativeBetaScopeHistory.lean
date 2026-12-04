import S8S10.NativeBetaSupportInference

namespace S8S10.PortOrigin.NativeBetaScopeHistory
open DemandTransparentRead (view readAt ReadsAt)
open NativeBetaBodySubstitution
open NativeBetaSupportInference

/-- Every lexical frame came from an enclosing successful old body read.
The current syntax is no larger than that ancestor's body. This local
history is initialized by the empty stack and inherited by reader rules. -/
def Ancestors (g : Net Tag) (env : List Nat) (size : Nat) : Prop :=
  ∀ n ∈ env, ∃ k ctx t, readAt g k ctx (.port n 2) = some t ∧ size ≤ t.treeSize

theorem Ancestors.nil : Ancestors g [] size := by intro n mem; contradiction

theorem Ancestors.mono (h : Ancestors g env big) (le : small ≤ big) : Ancestors g env small := by
  intro n mem
  obtain ⟨k,ctx,t,read,bound⟩ := h n mem
  exact ⟨k,ctx,t,read,Nat.le_trans le bound⟩

theorem Ancestors.push (h : Ancestors g env b.treeSize)
    (read : readAt g k (n :: env) (.port n 2) = some b) : Ancestors g (n :: env) b.treeSize := by
  intro m mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact ⟨k,m :: env,b,read,Nat.le_refl _⟩
  · exact h m old

/-- A lambda cannot repeat an ancestral binder in a successful finite read:
its body would have the same size as, and be smaller than, that ancestor. -/
theorem lambda_fresh (h : Ancestors g env (b.treeSize+1))
    (read : readAt g k (n :: env) (.port n 2) = some b) : n ∉ env := by
  intro mem
  obtain ⟨l,ctx,t,old,bound⟩ := h n mem
  have eq := same_size old read
  omega

def freshAt (g : Net Tag) : Nat → List Nat → Endpoint → Bool
  | 0,_,_ => true
  | k+1,env,e => match view g e with
    | .abstraction n => !env.contains n && freshAt g k (n :: env) (.port n 2)
    | .application f a => freshAt g k env f && freshAt g k env a
    | .follow q => freshAt g k env q
    | _ => true

/-- Freshness is obtained from coherent old-read ancestry, without compiler
assumptions or target reads. Pure follow edges use fuel induction, not a
claim that syntax treeSize decreases along transparent edges. -/
theorem fresh_read (hit : readAt g fuel env e = some t) (history : Ancestors g env t.treeSize) :
    freshAt g fuel env e = true := by
  induction fuel generalizing env e t with
  | zero => contradiction
  | succ k ih =>
    cases layer : view g e <;> simp only [readAt,layer] at hit
    case stuck => contradiction
    case binder => simp only [freshAt,layer]
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      have no := lambda_fresh history read
      have next := ih read ((history.mono (by change b.treeSize ≤ b.treeSize+1; omega)).push read)
      simp [freshAt,layer,no,next]
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      have hleft : fn.treeSize ≤ (fn.app arg).treeSize := by simp only [Term.treeSize]; omega
      have hright : arg.treeSize ≤ (fn.app arg).treeSize := by simp only [Term.treeSize]; omega
      simp only [freshAt,layer,ih left (history.mono hleft),ih right (history.mono hright),Bool.and_self]
    case follow q => simpa only [freshAt,layer] using ih hit history

theorem root_fresh (hit : readAt g fuel [] e = some t) : freshAt g fuel [] e = true :=
  fresh_read hit Ancestors.nil

private theorem cut_index (pre : List Nat) (fresh : i ∉ pre) :
    (pre ++ i :: Γ).idxOf? i = some pre.length := by
  induction pre with
  | nil => simp [List.idxOf?_cons]
  | cons n ns ih =>
    have ne : n ≠ i := by intro eq; subst n; exact fresh (.head _)
    have no : i ∉ ns := fun mem => fresh (.tail _ mem)
    simp [List.idxOf?_cons,ne,ih no]

private theorem supported_bounded (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (limit : ∀ k env v, readAt g k env (.port i 2) = some v → budget ≤ v.treeSize)
    (hit : readAt g fuel (locals ++ i :: Γ) e = some t) (small : t.treeSize ≤ budget)
    (lexical : freshAt g fuel (locals ++ i :: Γ) e = true)
    (fresh : i ∉ locals) (cutAway : view g e = .binder i → e.away i j) :
    supported g i j Γ fuel locals e = true := by
  induction fuel generalizing locals e t with
  | zero => contradiction
  | succ k ih =>
    have head := body_head wf live limit hit small
    have cut {n} (layer : view g e = .binder n) (lookup : (locals ++ i :: Γ).idxOf? n = some locals.length) :
        survives i j e = true := by
      have owner := NativeBetaBinderDelete.cut_owner lookup
      exact survives_iff.mpr (cutAway (owner.1 ▸ layer))
    cases layer : view g e <;> simp only [readAt,layer] at hit
    case stuck => contradiction
    case binder n =>
      simp only [supported,layer]
      split
      · rename_i selected
        exact cut layer (by simpa using selected)
      · rename_i other
        rcases head with kept | own
        · exact kept
        · have eq : n = i := by simpa [layer] using own
          subst n
          exact (other (by simp [cut_index locals fresh])).elim
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      have kept : headKept g i j e = true := head.resolve_right (by simp [layer])
      have child : (Endpoint.port n 2).away i j := by simpa [layer] using children_away kept
      have no : i ∉ n :: locals := by simp only [List.mem_cons,not_or]; exact ⟨Ne.symm child.1,fresh⟩
      have below : b.treeSize ≤ budget := by change b.treeSize+1 ≤ budget at small; omega
      have lex := lexical
      simp only [freshAt,layer,Bool.and_eq_true] at lex
      have absent : n ∉ Γ := by
        have all : n ∉ locals ++ i :: Γ := by simpa using lex.1
        exact fun mem => all (List.mem_append_right _ (.tail _ mem))
      have next := ih read below lex.2 no (fun _ => child)
      simp [supported,layer,kept,absent,survives_iff.mpr child,next]
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      have kept : headKept g i j e = true := head.resolve_right (by simp [layer])
      have child : f.away i j ∧ a.away i j := by simpa [layer] using children_away kept
      change fn.treeSize+arg.treeSize+1 ≤ budget at small
      have lex := lexical
      simp only [freshAt,layer,Bool.and_eq_true] at lex
      have left' := ih left (by omega) lex.1 fresh (fun _ => child.1)
      have right' := ih right (by omega) lex.2 fresh (fun _ => child.2)
      simp only [supported,layer,kept,survives_iff.mpr child.1,survives_iff.mpr child.2,left',right',Bool.and_self]
    case follow q =>
      have kept : headKept g i j e = true := head.resolve_right (by simp [layer])
      have child : q.away i j := by simpa [layer] using children_away kept
      have lex : freshAt g k (locals ++ i :: Γ) q = true := by simpa only [freshAt,layer] using lexical
      have next := ih hit small lex fresh (fun _ => child)
      simp only [supported,layer,kept,survives_iff.mpr child,next,Bool.and_self]

/-- General open bodies: successful old reading plus actual lexical ancestry
supplies all support checks. No target read or global sharing invariant. -/
theorem body_supported (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (nonidentity : ¬ g.HasWire (.port i 1) (.port i 2))
    (hit : readAt g fuel (i :: Γ) (.port i 2) = some t)
    (history : Ancestors g (i :: Γ) t.treeSize) :
    supported g i j Γ fuel [] (.port i 2) = true := by
  apply supported_bounded (budget := t.treeSize) wf live
    (fun _ _ _ read => Nat.le_of_eq (same_size hit read)) hit (Nat.le_refl _) (fresh_read hit history) (by simp)
  intro layer
  exact (nonidentity (binder_wire layer).symm).elim

/-- Both body support and operand safety are inferred from old-read facts. -/
theorem window (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (nonidentity : ¬ g.HasWire (.port i 1) (.port i 2))
    (body : readAt g bodyFuel (i :: Γ) (.port i 2) = some b)
    (argument : readAt g argFuel Γ (.port j 1) = some a)
    (history : Ancestors g (i :: Γ) b.treeSize) (fresh : i ∉ Γ)
    (result : g.HasWire (.port j 2) out) (away : out.away i j) :
    ReadsAt (IdentityBetaContext.after g i j) Γ out (b.instantiate a) := by
  have impossible : view g (.port i 2) ≠ .binder i := fun layer => nonidentity (binder_wire layer).symm
  have kept := (body_head (budget := b.treeSize) wf live
    (fun _ _ _ read => Nat.le_of_eq (same_size body read)) body (Nat.le_refl _)).resolve_right impossible
  have no : isCut g (i :: Γ) 0 (.port i 2) = false := by
    cases layer : view g (.port i 2) <;> simp only [isCut,layer]
    case binder n =>
      by_cases eq : i = n
      · subst n; exact (impossible layer).elim
      · simp [List.idxOf?_cons,eq]
    all_goals rfl
  exact body_instantiate wf live (argument_safe wf live argument fresh) argument
    (body_supported wf live nonidentity body history) body (body_link wf live kept no result away)

end S8S10.PortOrigin.NativeBetaScopeHistory
