import S8S10.NativeKeyedBetaLeaf

namespace S8S10.PortOrigin.NativeKeyedBetaBody
open NativeBalancedFanRead (rawRead rawMove positions)
open NativeReadCorridorTransfer (Move)
open NativeKeyedBetaLeaf (ReadSafe RenameSafe)
open NativeBetaBodySubstitution (replacement replacement_cut replacement_other headKept)
open NativeBetaBinderDelete (lower)

/-- Old-to-old cursor compatibility: identical layers and recursively
compatible successor stacks. It mentions no terms or post-net reads. -/
def Compatible (m : Move K) : Nat → FanContext.Context K → FanContext.Context K → Endpoint → Prop
  | 0,_,_,_ => True
  | k+1,left,right,e =>
    (m e left).1 = (m e right).1 ∧
    let next := (m e left).2
    let next' := (m e right).2
    match (m e left).1 with
    | .abstraction n => Compatible m k next next' (.port n 2)
    | .application f a => Compatible m k next next' f ∧ Compatible m k next next' a
    | .follow q => Compatible m k next next' q
    | _ => True

theorem compatible_read (ok : Compatible m fuel left right e)
    (hit : NativeBalancedFanRead.decode m fuel env left e = some t) :
    NativeBalancedFanRead.decode m fuel env right e = some t := by
  induction fuel generalizing env left right e t with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨v,next,step⟩ : ∃ v next, m e left = (v,next) := ⟨_,_,rfl⟩
    obtain ⟨v',next',step'⟩ : ∃ v next, m e right = (v,next) := ⟨_,_,rfl⟩
    have eq := ok.1
    simp only [step,step'] at eq
    subst v'
    cases v <;> simp only [NativeBalancedFanRead.decode.eq_2,step,step'] at hit ⊢
    all_goals simp only [Compatible,step,step'] at ok
    case stuck => contradiction
    case binder => exact hit
    case abstraction =>
      obtain ⟨b,rd,rfl⟩ := Option.map_eq_some_iff.mp hit
      simp only [ih ok.2 rd,Option.map_some]
    case application =>
      obtain ⟨f,rf,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨a,ra,rfl⟩ := Option.map_eq_some_iff.mp rest
      simp only [ih ok.2.1 rf,ih ok.2.2 ra,Option.bind_some,Option.map_some]
    case follow => exact ih ok.2 hit

theorem compatible_refl (m : Move K) (fuel : Nat) (ctx) (e) : Compatible m fuel ctx ctx e := by
  induction fuel generalizing ctx e with
  | zero => trivial
  | succ k ih =>
    refine ⟨rfl,?_⟩
    cases (m e ctx).1 <;> first | exact ih _ _ | exact ⟨ih _ _,ih _ _⟩ | trivial

private theorem positions_cons (n x : Nat) (env : List Nat) :
    positions (x :: env) n = (if x = n then [0] else []) ++ (positions env n).map Nat.succ := by
  unfold positions
  rw [List.zipIdx_cons,List.zipIdx_succ,List.filterMap_cons,List.filterMap_map,List.map_filterMap]
  by_cases eq : x = n <;> simp [eq,Function.comp_def]

private theorem positions_empty (env : List Nat) (n : Nat) : positions env n = [] ↔ n ∉ env := by
  induction env with
  | nil => simp [positions]
  | cons x xs ih =>
    rw [positions_cons]
    by_cases eq : x = n <;> simp [eq,ih,Ne.symm]

/-- Singleton selection survives deleting any different frame, even with
repeated physical owner IDs. No freshness condition is needed. -/
theorem lookup_delete (pre : List Nat) (removed : Nat) (tail : List Nat)
    (hit : positions (pre ++ removed :: tail) n = [idx]) (away : idx ≠ pre.length) :
    positions (pre ++ tail) n = [lower pre.length idx] := by
  induction pre generalizing idx with
  | nil =>
    simp only [List.nil_append,List.length_nil] at hit away ⊢
    by_cases same : removed = n
    · simp only [positions_cons,if_pos same,List.singleton_append,List.cons.injEq] at hit
      exact (away hit.1.symm).elim
    · simp only [positions_cons,if_neg same,List.nil_append] at hit
      cases found : positions tail n with
      | nil => simp [found] at hit
      | cons k ks =>
        simp only [found,List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at hit
        obtain ⟨rfl,rfl⟩ := hit
        simp only [lower,Nat.add_one_sub_one]
  | cons x pre ih =>
    simp only [List.cons_append,List.length_cons] at hit away ⊢
    by_cases same : x = n
    · simp only [positions_cons,if_pos same,List.singleton_append,List.cons.injEq,
        List.map_eq_nil_iff] at hit
      obtain ⟨rfl,empty⟩ := hit
      have no := (positions_empty _ _).mp empty
      have no' : n ∉ pre ++ tail := by
        simp only [List.mem_append,List.mem_cons,not_or] at no ⊢
        exact ⟨no.1,no.2.2⟩
      have oldEmpty := (positions_empty _ _).mpr no'
      simp only [positions_cons,if_pos same,oldEmpty,List.map_nil,List.append_nil,lower,Term.liftRename]
    · simp only [positions_cons,if_neg same,List.nil_append] at hit ⊢
      cases found : positions (pre ++ removed :: tail) n with
      | nil => simp [found] at hit
      | cons k ks =>
        simp only [found,List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at hit
        obtain ⟨rfl,rfl⟩ := hit
        rw [ih found (by omega)]
        rfl

/-- Select a lexical occurrence by its actual singleton index, not by an
owner-name freshness convention. -/
def isCut [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i : Nat)
    (Γ locals : List Nat) (ctx : FanContext.Context K) (e : Endpoint) : Bool :=
  match (rawMove g key e ctx).1 with
  | .binder n => positions (locals ++ i :: Γ) n == [locals.length]
  | _ => false

theorem positions_at (h : idx ∈ positions env n) : env[idx]? = some n := by
  obtain ⟨⟨x,k⟩,inside,chosen⟩ := List.mem_filterMap.mp h
  change (if x = n then some k else none) = some idx at chosen
  split at chosen <;> try contradiction
  cases Option.some.inj chosen
  exact (by assumption : x = n) ▸ List.mk_mem_zipIdx_iff_getElem?.mp inside

theorem cut_owner (h : positions (locals ++ i :: Γ) n = [locals.length]) : n = i := by
  have atCut := positions_at (env := locals ++ i :: Γ) (n := n) (idx := locals.length)
    (by rw [h]; simp)
  simpa using atCut.symm

theorem binder_wire [DecidableEq K] {key : Nat → Tag → K}
    (step : (rawMove g key e ctx).1 = .binder n) : g.HasWire e (.port n 1) := by
  cases mate : Readback.mate g e with
  | none => simp [rawMove,mate] at step
  | some ep => cases ep with
    | pin => simp [rawMove,mate] at step
    | port m slot =>
      cases label : Readback.label g m with
      | none =>
        simp only [rawMove,mate,label,Option.map_none,NativeBalancedFanRead.action,
          NativeOrdinaryComponentRead.classify] at step
        cases step
      | some tag =>
        cases tag <;> rcases slot with _|_|_|slot <;>
          simp only [rawMove,mate,label,Option.map_some,NativeBalancedFanRead.action,
            NativeOrdinaryComponentRead.classify] at step <;> try cases step
        · exact PassiveReadNormal.mate_wire mate
        · split at step <;> cases step

/-- All obligations concern old wires, old moves or old singleton indices.
At a selected leaf, compatibility transports the one root argument read to
this use's stack; neither a new term nor a new read occurs in the predicate. -/
def Supported [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (Γ : List Nat) (argFuel : Nat) (argCtx : FanContext.Context K) :
    Nat → List Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_,_ => True
  | k+1,locals,ctx,e =>
    if isCut g key i Γ locals ctx e then
      e.away i j ∧
      Compatible (rawMove g key) argFuel argCtx ctx (.port j 1) ∧
      ReadSafe g key i j argFuel ctx (.port j 1) ∧
      RenameSafe (rawMove g key) argFuel (fun k => locals.length+k) Γ (locals ++ Γ) ctx (.port j 1)
    else
      headKept g i j e = true ∧
      let (v,next) := rawMove g key e ctx
      match v with
      | .abstraction n => (Endpoint.port n 2).away i j ∧ Supported g key i j Γ argFuel argCtx k (n :: locals) next (.port n 2)
      | .application f a => (f.away i j ∧ Supported g key i j Γ argFuel argCtx k locals next f) ∧
          (a.away i j ∧ Supported g key i j Γ argFuel argCtx k locals next a)
      | .follow q => q.away i j ∧ Supported g key i j Γ argFuel argCtx k locals next q
      | _ => True

/-- The same retained body geometry, with a parameter for evidence at
an actual selected use. The parameter is never inspected at other nodes. -/
def SupportedBy [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (Γ : List Nat) (Cut : List Nat → FanContext.Context K → Prop) :
    Nat → List Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_,_ => True
  | k+1,locals,ctx,e =>
    if isCut g key i Γ locals ctx e then
      e.away i j ∧
      Cut locals ctx
    else
      headKept g i j e = true ∧
      let (v,next) := rawMove g key e ctx
      match v with
      | .abstraction n => (Endpoint.port n 2).away i j ∧ SupportedBy g key i j Γ Cut k (n :: locals) next (.port n 2)
      | .application f a => (f.away i j ∧ SupportedBy g key i j Γ Cut k locals next f) ∧
          (a.away i j ∧ SupportedBy g key i j Γ Cut k locals next a)
      | .follow q => q.away i j ∧ SupportedBy g key i j Γ Cut k locals next q
      | _ => True

/-- Read the original argument in the actual use stack and enlarged
lexical scope. A different safe path may yield the same renamed term;
each use can supply its own finite read fuel. -/
def ScopedOperand [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (Γ : List Nat) (a : Term) (locals : List Nat) (ctx : FanContext.Context K) : Prop :=
  ∃ k, ReadSafe g key i j k ctx (.port j 1) ∧
    rawRead g key k (locals ++ Γ) ctx (.port j 1) = some (a.rename (fun n => locals.length+n))

theorem supported_scoped [DecidableEq K] {key : Nat → Tag → K}
    (operand : rawRead g key argFuel Γ argCtx (.port j 1) = some a)
    (support : Supported g key i j Γ argFuel argCtx fuel locals ctx e) :
    SupportedBy g key i j Γ (ScopedOperand g key i j Γ a) fuel locals ctx e := by
  induction fuel generalizing locals ctx e with
  | zero => trivial
  | succ k ih =>
    by_cases cut : isCut g key i Γ locals ctx e = true
    · simp only [Supported,SupportedBy,if_pos cut] at support ⊢
      exact ⟨support.1,argFuel,support.2.2.1,
        NativeKeyedBetaLeaf.rename_read support.2.2.2 (compatible_read support.2.1 operand)⟩
    · simp only [Supported,SupportedBy,if_neg cut] at support ⊢
      refine ⟨support.1,?_⟩
      have rest := support.2
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v <;> simp only [step] at rest ⊢
      all_goals first
        | exact ⟨rest.1,ih rest.2⟩
        | exact ⟨⟨rest.1.1,ih rest.1.2⟩,⟨rest.2.1,ih rest.2.2⟩⟩
        | trivial

def RootLink [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (Γ locals : List Nat) (ctx : FanContext.Context K) (e e' : Endpoint) : Prop :=
  if isCut g key i Γ locals ctx e then e' = e
  else ∀ n s, g.HasWire e (.port n s) → (IdentityBetaContext.after g i j).HasWire e' (.port n s)

private theorem kept_data (h : headKept g i j e = true) :
    ∃ n s tag, Readback.mate g e = some (.port n s) ∧ Readback.label g n = some tag ∧ n ≠ i ∧ n ≠ j := by
  unfold headKept at h
  split at h <;> try contradiction
  rename_i n s mate
  split at h <;> try contradiction
  rename_i tag label
  exact ⟨n,s,tag,mate,label,by simpa using h⟩

private theorem kept_away (wf : g.WellFormed nativeSignature bd)
    (h : headKept g i j e = true) (wire : g.HasWire e (.port n s)) : n ≠ i ∧ n ≠ j := by
  obtain ⟨m,k,tag,mate,_,away⟩ := kept_data h
  have eq := ReadbackSockets.mate_of_wire (.of_wellFormed wf) wire
  rw [mate] at eq
  obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj eq)
  exact away

/-- Every recursive entry of a retained physical head is automatically
retained, including fan routes with arbitrary incoming stacks. The explicit
child guards in Supported are therefore redundant local checks. -/
theorem children_away [DecidableEq K] {key : Nat → Tag → K}
    (kept : headKept g i j e = true) :
    NativeReadCorridorTransfer.Children (fun q => q.away i j) (rawMove g key e ctx).1 := by
  obtain ⟨n,s,tag,mate,label,away⟩ := kept_data kept
  cases tag <;> rcases s with _|_|_|s <;>
    simp only [rawMove,mate,label,Option.map_some,NativeBalancedFanRead.action,
      NativeOrdinaryComponentRead.classify,NativeReadCorridorTransfer.Children] <;>
    first | exact away | exact ⟨away,away⟩ | trivial | skip
  cases ctx (key n .dupPos) with
  | nil => trivial
  | cons b tail => cases b <;> exact away

theorem retained_move [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (keys : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (kept : headKept g i j e = true)
    (head : ∀ n s, g.HasWire e (.port n s) → (IdentityBetaContext.after g i j).HasWire e' (.port n s)) :
    rawMove (IdentityBetaContext.after g i j) nextKey e' ctx = rawMove g key e ctx := by
  obtain ⟨n,s,tag,mate,label,ni,nj⟩ := kept_data kept
  have rh := FanNativeWires.Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have node := PassiveReadNormal.label_live label
  have mate' := ReadbackSockets.mate_of_wire rh (head n s (PassiveReadNormal.mate_wire mate))
  have label' := ReadbackSockets.label_of_mem rh (contract_retains_node node ni nj)
  simp only [rawMove,mate',label',mate,label,Option.map_some,← keys n tag node ni nj]

/-- Only the top entry requires a supplied installation link. Every child
link is proved from old support and retained physical edges. -/
theorem retained_link [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (support : Supported g key i j Γ argFuel argCtx fuel locals ctx e)
    (hit : rawRead g key fuel (locals ++ i :: Γ) ctx e = some t) (away : e.away i j) :
    RootLink g key i j Γ locals ctx e e := by
  unfold RootLink
  split
  · rfl
  · rename_i no
    cases fuel with
    | zero => contradiction
    | succ k =>
      have ok := support
      simp only [Supported,if_neg no] at ok
      have kept : headKept g i j e = true := ok.1
      intro n s wire
      have na := kept_away wf kept wire
      exact wire.elim (fun w => .inl (contract_retains_wire w away na))
        (fun w => .inr (contract_retains_wire w na away))

private theorem retained_link_by [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd)
    (support : SupportedBy g key i j Γ Cut fuel locals ctx e)
    (hit : rawRead g key fuel (locals ++ i :: Γ) ctx e = some t) (away : e.away i j) :
    RootLink g key i j Γ locals ctx e e := by
  unfold RootLink
  split
  · rfl
  · rename_i no
    cases fuel with
    | zero => contradiction
    | succ k =>
      have ok := support
      simp only [SupportedBy,if_neg no] at ok
      have kept : headKept g i j e = true := ok.1
      intro n s wire
      have na := kept_away wf kept wire
      exact wire.elim (fun w => .inl (contract_retains_wire w away na))
        (fun w => .inr (contract_retains_wire w na away))

/-- Arbitrary finite keyed body tree. The conclusion is computed source
substitution installed in the actual beta net, not an assumed target read.
Repeated physical lambda owners are allowed. -/
theorem read_substitute_scoped [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (keys : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (support : SupportedBy g key i j Γ (ScopedOperand g key i j Γ a) fuel locals ctx e)
    (hit : rawRead g key fuel (locals ++ i :: Γ) ctx e = some t)
    (link : RootLink g key i j Γ locals ctx e e') :
    ∃ outFuel, rawRead (IdentityBetaContext.after g i j) nextKey outFuel (locals ++ Γ) ctx e' =
      some (t.substitute (replacement a locals.length)) := by
  induction fuel generalizing locals ctx e e' t with
  | zero => contradiction
  | succ k ih =>
    have child {ls st q v} (ok : SupportedBy g key i j Γ (ScopedOperand g key i j Γ a) k ls st q)
        (rd : rawRead g key k (ls ++ i :: Γ) st q = some v) (away : q.away i j) :=
      ih ok rd (retained_link_by wf ok rd away)
    obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
    cases v <;> simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
    case stuck => contradiction
    case binder n =>
      split at hit <;> try contradiction
      rename_i idx found
      cases Option.some.inj hit
      by_cases selected : idx = locals.length
      · have cut : isCut g key i Γ locals ctx e = true := by simp [isCut,step,found,selected]
        have ok := support
        simp only [SupportedBy,cut,if_true] at ok
        have same : e' = e := by simpa only [RootLink,cut,if_true] using link
        subst e'
        have binderOwner : n = i := cut_owner (by simpa only [selected] using found)
        subst n
        have binding := binder_wire (by simp only [step] : (rawMove g key e ctx).1 = .binder i)
        obtain ⟨localFuel,safe,readAtCut⟩ := ok.2
        have rg := FanNativeWires.Regular.of_wellFormed wf
        have leaf := NativeKeyedBetaLeaf.read_transfer wf live keys safe readAtCut (e' := e) (by
          intro owner slot wire
          have retained := by
            cases localFuel with
            | zero => contradiction
            | succ k => exact safe.1 owner slot (ReadbackSockets.mate_of_wire rg wire)
          exact NativeResidualBetaNonDirect.seam wf live 1 (.inl rfl) binding.symm wire ok.1 retained)
        exact ⟨localFuel,by simpa only [selected,Term.substitute,replacement_cut] using leaf⟩
      · have no : isCut g key i Γ locals ctx e = false := by simp [isCut,step,found,selected]
        have ok := support
        simp only [SupportedBy,no,Bool.false_eq_true,if_false] at ok
        have moved := retained_move wf live keys ok.1 (by simpa only [RootLink,no,Bool.false_eq_true,if_false] using link) (ctx := ctx)
        have deleted := lookup_delete locals i Γ found selected
        exact ⟨1,by simp only [rawRead,NativeBalancedFanRead.decode.eq_2,moved,step,deleted,
          Term.substitute,replacement_other a selected]⟩
    case abstraction n =>
      obtain ⟨b,rd,rfl⟩ := Option.map_eq_some_iff.mp hit
      have no : isCut g key i Γ locals ctx e = false := by simp only [isCut,step]
      have ok := support
      simp only [SupportedBy,no,Bool.false_eq_true,if_false,step] at ok
      obtain ⟨l,body⟩ := child ok.2.2 rd ok.2.1
      have moved := retained_move wf live keys ok.1 (by simpa only [RootLink,no,Bool.false_eq_true,if_false] using link) (ctx := ctx)
      exact ⟨l+1,by simpa only [rawRead,NativeBalancedFanRead.decode.eq_2,moved,step,List.cons_append,
        List.length_cons,replacement,Term.substitute,Option.map_some] using congrArg (Option.map Term.lam) body⟩
    case application f x =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      have no : isCut g key i Γ locals ctx e = false := by simp only [isCut,step]
      have ok := support
      simp only [SupportedBy,no,Bool.false_eq_true,if_false,step] at ok
      obtain ⟨l,rdL⟩ := child ok.2.1.2 left ok.2.1.1
      obtain ⟨r,rdR⟩ := child ok.2.2.2 right ok.2.2.1
      have moved := retained_move wf live keys ok.1 (by simpa only [RootLink,no,Bool.false_eq_true,if_false] using link) (ctx := ctx)
      have left' := NativeReadCorridorTransfer.mono rdL (Nat.le_max_left l r)
      have right' := NativeReadCorridorTransfer.mono rdR (Nat.le_max_right l r)
      exact ⟨max l r+1,by simp only [rawRead,NativeBalancedFanRead.decode.eq_2,moved,step,
        left',right',Option.bind_some,Option.map_some,Term.substitute]⟩
    case follow q =>
      have no : isCut g key i Γ locals ctx e = false := by simp only [isCut,step]
      have ok := support
      simp only [SupportedBy,no,Bool.false_eq_true,if_false,step] at ok
      obtain ⟨l,rd⟩ := child ok.2.2 hit ok.2.1
      have moved := retained_move wf live keys ok.1 (by simpa only [RootLink,no,Bool.false_eq_true,if_false] using link) (ctx := ctx)
      exact ⟨l+1,by simpa only [rawRead,NativeBalancedFanRead.decode.eq_2,moved,step] using rd⟩

/-- Arbitrary finite keyed body tree. The conclusion is computed source
substitution installed in the actual beta net, not an assumed target read.
Repeated physical lambda owners are allowed. -/
theorem read_substitute [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (keys : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (operand : rawRead g key argFuel Γ argCtx (.port j 1) = some a)
    (support : Supported g key i j Γ argFuel argCtx fuel locals ctx e)
    (hit : rawRead g key fuel (locals ++ i :: Γ) ctx e = some t)
    (link : RootLink g key i j Γ locals ctx e e') :
    ∃ outFuel, rawRead (IdentityBetaContext.after g i j) nextKey outFuel (locals ++ Γ) ctx e' =
      some (t.substitute (replacement a locals.length)) :=
  read_substitute_scoped wf live keys (supported_scoped operand support) hit link

/-- The non-direct body root link is the actual beta result seam, derived
from its old head and result wire. No post-net reading is supplied. -/
theorem body_link [DecidableEq K] {key : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (kept : headKept g i j (.port i 2) = true)
    (notCut : isCut g key i Γ locals ctx (.port i 2) = false)
    (result : g.HasWire (.port j 2) e') (away : e'.away i j) :
    RootLink g key i j Γ locals ctx (.port i 2) e' := by
  simp only [RootLink,notCut,Bool.false_eq_true,if_false]
  intro n s wire
  exact (NativeResidualBetaNonDirect.seam wf live 2 (.inr rfl) wire result
    (kept_away wf kept wire) away).symm

theorem body_instantiate [DecidableEq K] {key nextKey : Nat → Tag → K}
    (wf : g.WellFormed nativeSignature bd) (live : ActiveAt nativeSignature g i j .lam .app)
    (keys : ∀ n tag, (n,tag) ∈ g.nodes → n ≠ i → n ≠ j → key n tag = nextKey n tag)
    (operand : rawRead g key argFuel Γ argCtx (.port j 1) = some a)
    (support : Supported g key i j Γ argFuel argCtx fuel [] ctx (.port i 2))
    (hit : rawRead g key fuel (i :: Γ) ctx (.port i 2) = some b)
    (notCut : isCut g key i Γ [] ctx (.port i 2) = false)
    (result : g.HasWire (.port j 2) e') (away : e'.away i j) :
    ∃ outFuel, rawRead (IdentityBetaContext.after g i j) nextKey outFuel Γ ctx e' = some (b.instantiate a) := by
  have kept : headKept g i j (.port i 2) = true := by
    cases fuel with
    | zero => contradiction
    | succ k =>
      have ok := support
      simp only [Supported,notCut,Bool.false_eq_true,if_false] at ok
      exact ok.1
  exact read_substitute wf live keys operand support hit (body_link wf live kept notCut result away)

/-- Real RefFire, real retained producer names, arbitrary finite body.
The argument may start at another stack; each selected use's old-only
Compatible predicate is the explicit outstanding transport obligation. -/
theorem firing_body_instantiate
    (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (operand : rawRead r.net (NativeRetainedFanNames.labelKey r) argFuel Γ argCtx (.port f.negativeId 1) = some a)
    (support : Supported r.net (NativeRetainedFanNames.labelKey r) f.positiveId f.negativeId Γ argFuel argCtx fuel [] ctx (.port f.positiveId 2))
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel (f.positiveId :: Γ) ctx (.port f.positiveId 2) = some b)
    (notCut : isCut r.net (NativeRetainedFanNames.labelKey r) f.positiveId Γ [] ctx (.port f.positiveId 2) = false)
    (result : r.net.HasWire (.port f.negativeId 2) e') (away : e'.away f.positiveId f.negativeId) :
    ∃ outFuel, rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel Γ ctx e' = some (b.instantiate a) := by
  have keys := NativeRetainedFanNames.retained_labelKeys fire
  cases fire with
  | @fire i j p n rhs live rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    exact body_instantiate wf live keys operand support hit notCut result away

/-- One expanded visible redex occurrence, with its finite body support,
contracts to its derived source beta reduct. This is local: a physical step
may have other, zero or multiple occurrences in a whole root unfolding. -/
theorem firing_occurrence
    (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (entry : r.net.HasWire e (.port f.negativeId 2)) (away : e.away f.positiveId f.negativeId)
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) (fuel+2) Γ ctx e = some t)
    (support : Supported r.net (NativeRetainedFanNames.labelKey r) f.positiveId f.negativeId Γ (fuel+1) ctx fuel [] ctx (.port f.positiveId 2))
    (notCut : isCut r.net (NativeRetainedFanNames.labelKey r) f.positiveId Γ [] ctx (.port f.positiveId 2) = false) :
    ∃ u outFuel, rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel Γ ctx e = some u ∧ Term.Beta t u := by
  have keys := NativeRetainedFanNames.retained_labelKeys fire
  cases fire with
  | @fire i j p n rhs live rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    obtain ⟨b,a,body,arg,_,sourceStep⟩ := NativeKeyedBetaLeaf.beta_decompose wf live entry hit
    obtain ⟨k,read⟩ := body_instantiate wf live keys arg support body notCut entry.symm away
    exact ⟨b.instantiate a,k,read,sourceStep⟩

end S8S10.PortOrigin.NativeKeyedBetaBody
