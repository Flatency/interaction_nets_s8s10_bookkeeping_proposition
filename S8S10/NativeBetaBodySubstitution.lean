import S8S10.NativeBetaBinderDelete
import S8S10.LambdaSubstitution

/-! Structural substitution of a finite successful old reader derivation.
The support checker sees only old views, mates, labels and lexical names.
RootLink supplies one local installed-wire interface, never a target read.
-/
namespace S8S10.PortOrigin.NativeBetaBodySubstitution
open DemandTransparentRead (view readAt ReadsAt)
open NativeBetaBinderDelete
open NativeResidualBetaNonDirect (ReadSafe)

/-- The source's ordinary capture-avoiding substitution, lifted d times. -/
def replacement (a : Term) : Nat → Nat → Term
  | 0 => fun | 0 => a | k+1 => .var k
  | d+1 => Term.liftSubst (replacement a d)

private theorem rename_id (t : Term) : t.rename id = t := by
  induction t with
  | var => rfl
  | app f a hf ha => simp only [Term.rename,hf,ha]
  | lam b ih =>
    have eq : Term.liftRename id = id := by funext k; cases k <;> rfl
    simp only [Term.rename,eq,ih]

theorem replacement_cut (a : Term) (d : Nat) :
    replacement a d d = a.rename (fun k => d+k) := by
  induction d with
  | zero => simpa [replacement] using (rename_id a).symm
  | succ d ih =>
    simp only [replacement,Term.liftSubst,ih,Term.rename_compose]
    congr 1
    funext k
    omega

theorem replacement_other (a : Term) (away : k ≠ d) :
    replacement a d k = .var (lower d k) := by
  induction d generalizing k with
  | zero => cases k with
    | zero => contradiction
    | succ k => rfl
  | succ d ih => cases k with
    | zero => rfl
    | succ k => simp only [replacement,Term.liftSubst,ih (k := k) (by omega),Term.rename,lower,Term.liftRename]

def survives (i j : Nat) : Endpoint → Bool
  | .pin _ => true
  | .port n _ => n != i && n != j

theorem survives_iff : survives i j e = true ↔ e.away i j := by
  cases e <;> simp [survives,Endpoint.away]

/-- Only the single node consulted at this old view must survive. -/
def headKept (g : Net Tag) (i j : Nat) (e : Endpoint) : Bool :=
  match Readback.mate g e with
  | some (.port n _) => match Readback.label g n with
    | some _ => n != i && n != j
    | none => false
  | _ => false

private theorem kept_data (h : headKept g i j e = true) :
    ∃ n s t, Readback.mate g e = some (.port n s) ∧ Readback.label g n = some t ∧ n ≠ i ∧ n ≠ j := by
  unfold headKept at h
  split at h <;> try contradiction
  rename_i n s mate
  split at h <;> try contradiction
  rename_i t tag
  exact ⟨n,s,t,mate,tag,by simpa using h⟩

private theorem kept_away (wf : g.WellFormed nativeSignature bd)
    (h : headKept g i j e = true) (wire : g.HasWire e (.port n s)) : n ≠ i ∧ n ≠ j := by
  obtain ⟨m,k,t,mate,_,away⟩ := kept_data h
  have eq := ReadbackSockets.mate_of_wire (.of_wellFormed wf) wire
  rw [mate] at eq
  obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj eq)
  exact away

/-- Retained old mate and label imply the same view at the installed entry. -/
theorem retained_view (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (kept : headKept g i j e = true)
    (head : ∀ n s, g.HasWire e (.port n s) → (IdentityBetaContext.after g i j).HasWire e' (.port n s)) :
    view (IdentityBetaContext.after g i j) e' = view g e := by
  obtain ⟨n,s,t,mate,tag,ni,nj⟩ := kept_data kept
  have rh := FanNativeWires.Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have wire := head n s (PassiveReadNormal.mate_wire mate)
  have node : (n,t) ∈ (IdentityBetaContext.after g i j).nodes := contract_retains_node (PassiveReadNormal.label_live tag) ni nj
  cases t <;> rcases s with _|_|_|s <;>
    simp only [view,Readback.view,mate,tag,ReadbackSockets.mate_of_wire rh wire,
      ReadbackSockets.label_of_mem rh node] <;> rfl

def isCut (g : Net Tag) (env : List Nat) (d : Nat) (e : Endpoint) : Bool :=
  match view g e with
  | .binder n => env.idxOf? n == some d
  | _ => false

/-- Executable old-tree support. Selected leaves need a surviving seam use;
other layers keep only their current mate. Recursive entries must survive.
Freshness is checked only at entered lambdas, against the argument stack. -/
def supported (g : Net Tag) (i j : Nat) (Γ : List Nat) : Nat → List Nat → Endpoint → Bool
  | 0,_,_ => true
  | k+1,locals,e => match view g e with
    | .stuck => false
    | .binder n =>
      if (locals ++ i :: Γ).idxOf? n == some locals.length then survives i j e else headKept g i j e
    | .abstraction n => headKept g i j e && !Γ.contains n &&
        survives i j (.port n 2) && supported g i j Γ k (n :: locals) (.port n 2)
    | .application f a => headKept g i j e &&
        (survives i j f && supported g i j Γ k locals f) &&
        (survives i j a && supported g i j Γ k locals a)
    | .follow q => headKept g i j e && survives i j q && supported g i j Γ k locals q

/-- For the root only: retain its first wire, or leave a selected seam use
in place. This permits a moved syntax root (e.g. the deleted LAM body port). -/
def RootLink (g : Net Tag) (i j : Nat) (Γ locals : List Nat) (e e' : Endpoint) : Prop :=
  if isCut g (locals ++ i :: Γ) locals.length e then e' = e
  else ∀ n s, g.HasWire e (.port n s) → (IdentityBetaContext.after g i j).HasWire e' (.port n s)

private theorem supported_head (h : supported g i j Γ (k+1) locals e = true)
    (no : isCut g (locals ++ i :: Γ) locals.length e = false) : headKept g i j e = true := by
  cases layer : view g e <;> simp [supported,layer,isCut] at h no
  case binder n => simpa [no] using h
  all_goals simp_all

/-- A recursive root link follows from local old support and a surviving
entry, rather than being a separate post-net premise for every subtree. -/
theorem retained_link (wf : g.WellFormed nativeSignature bd)
    (support : supported g i j Γ fuel locals e = true)
    (hit : readAt g fuel (locals ++ i :: Γ) e = some t) (away : e.away i j) :
    RootLink g i j Γ locals e e := by
  unfold RootLink
  split
  · rfl
  · rename_i no
    have kept : headKept g i j e = true := by
      cases fuel with
      | zero => contradiction
      | succ k => exact supported_head support (by simpa using no)
    intro n s wire
    have nodeAway := kept_away wf kept wire
    exact wire.elim (fun mem => .inl (contract_retains_wire mem away nodeAway))
      (fun mem => .inr (contract_retains_wire mem nodeAway away))

/-- The body-entry link is supplied by the actual second beta seam using
only its old APP-result wire and the old retained body-head check. -/
theorem body_link (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (kept : headKept g i j (.port i 2) = true)
    (notCut : isCut g (locals ++ i :: Γ) locals.length (.port i 2) = false)
    (result : g.HasWire (.port j 2) e') (away : e'.away i j) :
    RootLink g i j Γ locals (.port i 2) e' := by
  simp only [RootLink,notCut,Bool.false_eq_true,if_false]
  intro n s wire
  exact (NativeResidualBetaNonDirect.seam wf live 2 (.inr rfl) wire result
    (kept_away wf kept wire) away).symm

/-- Inverting a binder view supplies its actual direct binding wire. -/
theorem binder_wire (layer : view g e = .binder n) : g.HasWire e (.port n 1) := by
  cases mate : Readback.mate g e with
  | none => simp [view,Readback.view,mate] at layer
  | some ep => cases ep with
    | pin => simp [view,Readback.view,mate] at layer
    | port m s =>
      cases tag : Readback.label g m with
      | none => rcases s with _|_|_|s <;> simp only [view,Readback.view,mate,tag] at layer <;> cases layer
      | some t =>
        cases t <;> rcases s with _|_|_|s <;>
          simp only [view,Readback.view,mate,tag] at layer <;> cases layer
        exact PassiveReadNormal.mate_wire mate

private theorem app_read (layer : view g e = .application f a)
    (left : ReadsAt g env f t) (right : ReadsAt g env a u) : ReadsAt g env e (.app t u) := by
  obtain ⟨k,hk⟩ := left
  obtain ⟨l,hl⟩ := right
  exact ⟨max k l+1,by simp only [readAt,layer,
    DemandTransparentRead.readAt_mono hk (Nat.le_max_left k l),
    DemandTransparentRead.readAt_mono hl (Nat.le_max_right k l),Option.bind_some,Option.map_some]⟩

/-- Arbitrary finite old body-reader trees: the source result is the ordinary
capture-avoiding substitution, not an assumed or evaluated target read. -/
theorem read_substitute (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (argSafe : ReadSafe g i j argFuel (.port j 1))
    (argRead : readAt g argFuel Γ (.port j 1) = some a)
    (support : supported g i j Γ fuel locals e = true)
    (hit : readAt g fuel (locals ++ i :: Γ) e = some t)
    (fresh : ∀ n ∈ Γ, n ∉ locals)
    (link : RootLink g i j Γ locals e e') :
    ReadsAt (IdentityBetaContext.after g i j) (locals ++ Γ) e'
      (t.substitute (replacement a locals.length)) := by
  induction fuel generalizing locals e e' t with
  | zero => contradiction
  | succ k ih =>
    have child {ls q v} (ok : supported g i j Γ k ls q = true)
        (read : readAt g k (ls ++ i :: Γ) q = some v)
        (away : survives i j q = true) (fr : ∀ n ∈ Γ, n ∉ ls) :=
      ih ok read fr (retained_link wf ok read (survives_iff.mp away))
    cases layer : view g e <;> simp only [readAt,layer] at hit
    case stuck => contradiction
    case binder n =>
      obtain ⟨idx,index,rfl⟩ := Option.map_eq_some_iff.mp hit
      have old : (locals ++ i :: Γ).idxOf? n = some idx.val := by
        rw [List.idxOf?_eq_map_finIdxOf?_val,index]; rfl
      by_cases selected : idx.val = locals.length
      · have lookup := old.trans (congrArg some selected)
        have same : e' = e := by simpa [RootLink,isCut,layer,lookup] using link
        subst e'
        have away : e.away i j := survives_iff.mp (by simpa [supported,layer,lookup] using support)
        simpa only [Term.substitute,selected,replacement_cut] using
          substitute_cut_leaf wf live lookup (.direct (binder_wire layer)) away argSafe argRead fresh
      · have no : isCut g (locals ++ i :: Γ) locals.length e = false := by simp [isCut,layer,old,selected]
        have kept := supported_head support no
        have moved := retained_view wf live kept (by simpa [RootLink,no] using link)
        have read : readAt (IdentityBetaContext.after g i j) 1 (locals ++ i :: Γ) e' = some (.var idx.val) := by
          simp only [readAt,moved,layer,index,Option.map_some]
        have deleted := read_delete read (show avoids locals.length (.var idx.val) = true by simpa [avoids] using selected)
        exact ⟨1,by simpa only [Term.substitute,replacement_other a selected,Term.rename] using deleted⟩
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      have ok := support
      simp only [supported,layer,Bool.and_eq_true] at ok
      have fr : ∀ m ∈ Γ, m ∉ n :: locals := by
        intro m mem
        have nm : n ∉ Γ := by simpa using ok.1.1.2
        simp only [List.mem_cons,not_or]
        exact ⟨fun eq => nm (eq ▸ mem),fresh m mem⟩
      have body := child ok.2 read ok.1.2 fr
      obtain ⟨l,hr⟩ := body
      have moved := retained_view wf live ok.1.1.1 (by simpa [RootLink,isCut,layer] using link)
      have hr' : readAt (IdentityBetaContext.after g i j) l (n :: (locals ++ Γ)) (.port n 2) =
          some (b.substitute (Term.liftSubst (replacement a locals.length))) := by
        simpa only [List.cons_append,List.length_cons,replacement] using hr
      exact ⟨l+1,by simp only [readAt,moved,layer,hr',Option.map_some,Term.substitute]⟩
    case application f x =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      have ok := support
      simp only [supported,layer,Bool.and_eq_true] at ok
      have moved := retained_view wf live ok.1.1 (by simpa [RootLink,isCut,layer] using link)
      exact app_read (moved.trans layer) (child ok.1.2.2 left ok.1.2.1 fresh)
        (child ok.2.2 right ok.2.1 fresh)
    case follow q =>
      have ok := support
      simp only [supported,layer,Bool.and_eq_true] at ok
      obtain ⟨l,read⟩ := child ok.2 hit ok.1.2 fresh
      have moved := retained_view wf live ok.1.1 (by simpa [RootLink,isCut,layer] using link)
      exact ⟨l+1,by simpa only [readAt,moved,layer] using read⟩

/-- A complete body at empty local prefix yields exactly Term.instantiate. -/
theorem body_instantiate (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (argSafe : ReadSafe g i j argFuel (.port j 1))
    (argRead : readAt g argFuel Γ (.port j 1) = some a)
    (support : supported g i j Γ fuel [] e = true)
    (hit : readAt g fuel (i :: Γ) e = some t)
    (link : RootLink g i j Γ [] e e') :
    ReadsAt (IdentityBetaContext.after g i j) Γ e' (t.instantiate a) :=
  read_substitute wf live argSafe argRead support hit (by simp) link

end S8S10.PortOrigin.NativeBetaBodySubstitution
