import S8S10.FrozenHeadWires
import S8S10.FrozenHeadBindings

namespace S8S10.PortOrigin.FrozenHeadSubstitution

open FrozenHeadBeta
open FrozenHeadWires (pull)
open ContractColorExtension (Mono)
open Compiler (SyntaxAt BinderReadPath)
open ReadbackSockets (ReadsAt)

private abbrev before (b x : Term) := (initial b x).net
private abbrev after (b x : Term) := (afterBeta b x).net

private theorem before_reg (ct : (source b x).Closed) : FanNativeWires.Regular (before b x) :=
  .of_wellFormed (compileRoot_wellFormed allLAPP _ ct)

private theorem after_reg (ct : (source b x).Closed) : FanNativeWires.Regular (after b x) :=
  .of_wellFormed (reference_compiled_wellFormed ct (FrozenHeadBeta.trace (fun _ _ _ => false) ct).1.steps)

private theorem retained (old : (i,a) ∈ (before b x).nodes) (lo : 3 ≤ i) :
    (i,a) ∈ (after b x).nodes := by
  have hi : i < base b x := (before b x).lt_nextId_of_mem old
  exact contract_retains_node (contract_retains_node old (by omega) (by omega)) (by omega) (by omega)

private def Located (b x : Term) (sink old : Endpoint) : Prop :=
  ∀ c arg, Mono (pull (base b x+1) arg c) (before b x).wires → c sink = pull (base b x+1) arg c old

private theorem Located.along (loc : Located b x sink old) (wire : (before b x).HasWire old e) :
    Located b x sink e := fun c arg mono => (loc c arg mono).trans (WireObservation.Monochrome.across mono wire)

private theorem pull_inside (lo : 3 ≤ n) :
    pull d arg c (.port n s) = c (.port n s) := by simp [pull,show n ≠ 0 by omega,show n ≠ 1 by omega,show n ≠ 2 by omega]

private theorem same_port (lo : 3 ≤ n) : Located b x (.port n s) (.port n s) :=
  fun _ _ _ => (pull_inside lo).symm

private def Negative (g : Net Tag) (e : Endpoint) : Prop :=
  ∃ n tag s, e = .port n s ∧ (n,tag) ∈ g.nodes ∧ tag.ports[s]? = some .neg

private theorem neg {g : Net Tag} (node : (i,tag) ∈ g.nodes) (sign : tag.ports[s]? = some .neg) :
    Negative g (.port i s) := ⟨_,_,_,rfl,node,sign⟩

private theorem Located.wire (ct : (source b x).Closed) (atEnd : Located b x sink (.port i s))
    (low : 3 ≤ i) (node : (i,tag) ∈ (before b x).nodes) (positive : tag.ports[s]? = some .pos)
    (sinkNeg : Negative (after b x) sink) : (after b x).HasWire sink (.port i s) := by
  refine (FrozenHeadWires.wire_iff ct ..).mpr ⟨?_,fun c arg m => (atEnd c arg m).trans (pull_inside low)⟩
  rintro rfl
  obtain ⟨_,other,_,eq,live,sign⟩ := sinkNeg
  cases eq
  cases (after_reg ct).tag_eq (retained node low) live
  rw [positive] at sign
  contradiction

/-- The root lambda is also located by traversing its principal's actual wire. -/
private theorem parts (ct : (source b x).Closed) :
    (before b x).HasWire (.port 1 2) (.port 2 0) ∧ (2,.lam) ∈ (before b x).nodes ∧
    SyntaxAt (before b x) [2] (.port 2 2) b ∧ SyntaxAt (before b x) [] (.port 1 1) x := by
  have head := rotation_active b x
  have reg := before_reg ct
  have term := Compiler.compileRoot_syntax allLAPP (source b x) ct
  cases term with
  | app _ wire _ _ => cases unique_mate reg.unique wire head.2.2.2.2.2.symm
  | @lapp _ _ _ _ i _ wire fn arg =>
    obtain ⟨rfl,_⟩ := Endpoint.port.inj (unique_mate reg.unique wire head.2.2.2.2.2.symm)
    cases fn with
    | @lam _ _ _ j node link body =>
      have apart : j ≠ 1 := by rintro rfl; cases reg.tag_eq node head.2.1
      have nonzero : j ≠ 0 := by rintro rfl; cases reg.tag_eq node head.2.2.1
      have wf := compileRoot_wellFormed allLAPP _ ct
      have fn := FrozenHeadSchedule.rotation_wire (n := 0) (slot := 0) wf head link.symm
        (by simp [ContractWire.oldEnd,apart,nonzero]) rfl (by decide)
        (by simpa using Nat.ne_of_lt ((before b x).lt_nextId_of_mem node))
      have rotReg := FanNativeWires.Regular.of_wellFormed ((two_firings (fun _ _ _ => false) ct).1.wellFormed wf)
      obtain ⟨rfl,_⟩ := Endpoint.port.inj (unique_mate rotReg.unique fn.symm (beta_active ct).2.2.2.2.2.symm)
      exact ⟨link,node,body,arg⟩

private def Interior (e : Endpoint) : Prop := e ≠ .port 0 0 ∧ e ≠ .port 1 2

private theorem inside (lo : 3 ≤ n) (s) : Interior (.port n s) := by
  constructor <;> intro h <;> obtain ⟨eq,_⟩ := Endpoint.port.inj h <;> omega

private theorem syntax_node (ct : (source b x).Closed) (node : (i,tag) ∈ (before b x).nodes)
    (wire : (before b x).HasWire old (.port i slot)) (safe : Interior old)
    (entry : (tag = .lam ∧ slot = 0) ∨ (tag = .lapp ∧ slot = 0) ∨ tag = .app ∨ tag = .dupNeg) :
    3 ≤ i := by
  have reg := before_reg ct
  have head := rotation_active b x
  obtain ⟨fn,lam,_⟩ := parts ct
  by_cases lo : 3 ≤ i
  · exact lo
  exfalso
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · obtain rfl := reg.tag_eq node head.2.2.1
    simp at entry
  · obtain rfl := reg.tag_eq node head.2.1
    have s : slot = 0 := by simpa using entry
    subst slot
    exact safe.1 (unique_mate reg.unique wire.symm head.2.2.2.2.2)
  · obtain rfl := reg.tag_eq node lam
    have s : slot = 0 := by simpa using entry
    subst slot
    exact safe.2 (unique_mate reg.unique wire.symm fn.symm)

/-- Follow the compiler's use tree. At its root the lexical owner can
    denote an ordinary lambda port or the substituted argument. -/
private theorem use_tree (ct : (source b x).Closed) (path : BinderReadPath (before b x) old owner)
    (safe : Interior old) (loc : Located b x sink old) (sign : Negative (after b x) sink)
    (value : ∀ e, Located b x e owner → Negative (after b x) e → ReadsAt (after b x) env e t) :
    ReadsAt (after b x) env sink t := by
  induction path generalizing sink with
  | direct wire => exact value _ (loc.along wire) sign
  | via wire aux fan _ tail =>
    have lo := syntax_node ct fan wire safe (Or.inr (Or.inr (Or.inr rfl)))
    have kept := retained fan lo
    have pos {s : Nat} (h : s = 1 ∨ s = 2) : Tag.dupNeg.ports[s]? = some .pos := by rcases h with rfl | rfl <;> rfl
    exact ReadbackSockets.fan (after_reg ct) ((loc.along wire).wire ct lo fan (pos aux) sign) kept aux
      (tail (inside lo 0) (same_port lo) (neg kept rfl) value)

private def lifts (σ : Nat → Term) : Nat → Nat → Term
  | 0 => σ
  | n+1 => Term.liftSubst (lifts σ n)

private theorem lifts_local (lt : i < depth) : lifts σ depth i = .var i := by
  induction depth generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp [lifts,Term.liftSubst,ih (Nat.lt_of_succ_lt_succ lt),Term.rename]

private theorem local_index {locals extra : List Nat} {id : Nat} (lt : i < locals.length) (nd : locals.Nodup)
    (found : locals[i]? = some id) :
    ∃ k : Fin (locals ++ extra).length, k.val = i ∧ (locals ++ extra).finIdxOf? id = some k := by
  have bound : i < (locals ++ extra).length := by simp; omega
  refine ⟨⟨i,bound⟩,rfl,List.finIdxOf?_eq_some_iff.mpr ⟨?_,?_⟩⟩
  · exact Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans ((List.getElem?_append_left lt).trans found))
  · intro j earlier eq
    have small : j.val < locals.length := Nat.lt_trans earlier lt
    have earlierVal := (List.getElem?_eq_getElem j.isLt).trans (congrArg some eq)
    have same : locals[j.val]? = locals[i]? :=
      ((List.getElem?_append_left small).symm.trans earlierVal).trans found.symm
    exact (Nat.ne_of_lt earlier) (List.getElem?_inj small nd same)

/-- Variables belonging to the outer environment may denote a whole
    shared operand. Variables under intervening lambdas keep their index. -/
private theorem render (ct : (source b x).Closed) (outer extra : List Nat) (σ : Nat → Term)
    (outerValue : ∀ locals : List Nat, ∀ i id, outer[i]? = some id →
      ∀ sink, Located b x sink (.port id 1) → Negative (after b x) sink →
        ReadsAt (after b x) (locals ++ extra) sink (lifts σ locals.length (locals.length+i)))
    (t : Term) {locals : List Nat} {old sink : Endpoint}
    (tree : SyntaxAt (before b x) (locals ++ outer) old t)
    (localIds : ∀ id ∈ locals, 3 ≤ id) (safe : Interior old)
    (loc : Located b x sink old) (sign : Negative (after b x) sink) :
    ReadsAt (after b x) (locals ++ extra) sink (t.substitute (lifts σ locals.length)) := by
  induction t generalizing locals old sink with
  | var i =>
    cases tree with
    | var distinct lookup tag path =>
      apply use_tree ct path safe loc sign
      intro e atOwner signE
      by_cases lt : i < locals.length
      · have found := (List.getElem?_append_left lt).symm.trans lookup
        obtain ⟨_,val⟩ := List.getElem?_eq_some_iff.mp found
        have low := localIds _ (val ▸ List.getElem_mem lt)
        obtain ⟨k,hk,index⟩ := local_index (extra := extra) lt (List.nodup_append.mp distinct).1 found
        have seen := ReadbackSockets.var (after_reg ct) (atOwner.wire ct low tag rfl signE) (retained tag low) index
        change ReadsAt _ _ _ (lifts σ locals.length i)
        rwa [lifts_local lt,← hk]
      · have ge := Nat.le_of_not_gt lt
        have found := (List.getElem?_append_right ge).symm.trans lookup
        have seen := outerValue locals _ _ found e atOwner signE
        simpa [show locals.length + (i-locals.length) = i by omega,Term.substitute] using seen
  | lam t ih =>
    cases tree with
    | @lam _ _ _ id resident wire child =>
      have lo := syntax_node ct resident wire safe (Or.inl ⟨rfl,rfl⟩)
      have born := retained resident lo
      apply ReadbackSockets.lam (after_reg ct) ((loc.along wire).wire ct lo resident rfl sign) born
      exact ih (locals := id :: locals) child
        (fun n h => (List.mem_cons.mp h).elim (fun eq => eq ▸ lo) (localIds n))
        (inside lo 2) (same_port lo) (neg born rfl)
  | app f a ihf iha =>
    cases tree with
    | app resident wire fn arg =>
      have lo := syntax_node ct resident wire safe (Or.inr (Or.inr (Or.inl rfl)))
      have node := retained resident lo
      exact ReadbackSockets.app (after_reg ct) ((loc.along wire).wire ct lo resident rfl sign) node
        (ihf fn localIds (inside lo 0) (same_port lo) (neg node rfl))
        (iha arg localIds (inside lo 1) (same_port lo) (neg node rfl))
    | lapp resident wire fn arg =>
      have lo := syntax_node ct resident wire safe (Or.inr (Or.inl ⟨rfl,rfl⟩))
      have node := retained resident lo
      exact ReadbackSockets.lapp (after_reg ct) ((loc.along wire).wire ct lo resident rfl sign) node
        (ihf fn localIds (inside lo 2) (same_port lo) (neg node rfl))
        (iha arg localIds (inside lo 1) (same_port lo) (neg node rfl))

private theorem rename_fixed (t : Term) (sc : t.Scoped d) (ρ : Nat → Nat)
    (fix : ∀ i, i < d → ρ i = i) : t.rename ρ = t := by
  induction t generalizing d ρ with
  | var i => exact congrArg Term.var (fix i sc)
  | app f a ihf iha => simp only [Term.rename,ihf sc.1 ρ fix,iha sc.2 ρ fix]
  | lam b ih =>
    apply congrArg Term.lam
    apply ih sc
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact congrArg (· + 1) (fix i (Nat.lt_of_succ_lt_succ h))

private theorem lifts_operand (closed : x.Closed) (initialValue : σ 0 = x) (n : Nat) : lifts σ n n = x := by
  induction n with
  | zero => exact initialValue
  | succ n ih =>
    change (lifts σ n n).rename Nat.succ = x
    rw [ih]
    exact rename_fixed x closed Nat.succ (fun i h => (Nat.not_lt_zero i h).elim)

/-- Substitution on the physical residual. The argument is traversed from
    the sink reached by the particular variable use, through its native DUP−
    tree and with the lexical stack of that use. -/
theorem read (ct : (source b x).Closed) :
    ReadsAt (afterBeta b x).net [] (.port (base b x+1) 0) (b.instantiate x) := by
  obtain ⟨_,_,body,argument⟩ := parts ct
  let σ : Nat → Term := fun | 0 => x | i+1 => .var i
  have operand (extra : List Nat) {sink} (loc : Located b x sink (.port 1 1)) (sign : Negative (after b x) sink) :
      ReadsAt (after b x) extra sink x := by
    have value := render ct [] extra Term.var (by simp) x (locals := []) argument
      (by simp) (by simp [Interior]) loc sign
    simpa [lifts,Term.substitute_var] using value
  have outerValue (locals : List Nat) (i owner : Nat) (found : ([2] : List Nat)[i]? = some owner)
      (sink : Endpoint) (loc : Located b x sink (.port owner 1)) (sign : Negative (after b x) sink) :
      ReadsAt (after b x) (locals ++ []) sink (lifts σ locals.length (locals.length+i)) := by
    cases i with
    | zero =>
      have own : owner = 2 := by simpa using found.symm
      subst owner
      have atArg : Located b x sink (.port 1 1) := loc
      rw [Nat.add_zero,lifts_operand ct.2 (show σ 0 = x from rfl)]
      exact operand _ atArg sign
    | succ i => simp at found
  have result := render ct [2] [] σ outerValue b (locals := []) body (by simp) (by simp [Interior])
    (sink := .port (base b x+1) 0) (fun _ _ _ => rfl) (neg (FrozenHeadBindings.residual ct).2.1 rfl)
  exact result

/-- For any closed root redex one reachable Lamping graph answers every
    native syntax and binder query after the two compulsory interactions. -/
theorem correspondence (ct : (source b x).Closed) {K : Type} [DecidableEq K] (keys : Nat → Option K)
    (available : ∀ i, (i,.dupNeg) ∈ (afterBeta b x).net.nodes → keys i ≠ none) :
    ∃ g schemas, LampingProjection.FirstExposure (LampingProjection.encode (source b x)) [] g schemas ∧
      Lamping.AG.GraphTrace (Lamping.AG.ActualNet.initial (LampingProjection.encode (source b x))) g schemas ∧
      Lamping.AG.Matches g.net (.inl ()) (LampingProjection.encode (b.instantiate x)) ∧
      LampingTerminalPaths.Covers (after b x) keys (FrozenHeadBindings.cursor K b x) g (.inl ()) ∧
      ∀ v owner, LampingTerminalPaths.Binds (after b x) keys (FrozenHeadBindings.cursor K b x) v owner ↔
        ∃ edges, LampingBindingCursor.LexicalLoop g.net (.inl ()) v owner edges := by
  obtain ⟨g,schemas,fiber,trace,matching⟩ := FrozenHeadBindings.source_graph ct
  have cover : LampingTerminalPaths.Covers (after b x) keys (FrozenHeadBindings.cursor K b x) g (.inl ()) := by
    apply (LampingTerminalPaths.covers_iff_read matching).mpr
    obtain ⟨k,hit⟩ := read ct
    refine ⟨k,?_⟩
    rw [FanFreeReadback.finite_read keys (FrozenHeadBindings.residual ct).2.2 available]
    exact hit
  exact ⟨g,schemas,fiber,trace,matching,cover,fun _ _ =>
    (LampingTerminalPaths.binds_iff matching cover).trans
      ((LampingProjection.accessBinds_iff _ _ matching).trans (LampingBindingCursor.binding_iff matching))⟩

theorem graph_input (ct : (source b x).Closed) :
    Readback.graphInput? (graphOf (afterBeta b x).net) = some (b.instantiate x) := by
  let keys : Nat → Option Unit := fun _ => some ()
  have available : ∀ i, (i,.dupNeg) ∈ (afterBeta b x).net.nodes → keys i ≠ none := by simp [keys]
  obtain ⟨g,_,_,_,matching,cover,_⟩ := correspondence ct keys available
  exact (FrozenHeadBindings.paths_iff ct keys available matching).mp cover

/-- Observe any two-step allowed prefix, including its actual history. At
    this point unit keys suffice because no positive fan has been born. -/
theorem prefix_binds (ct : (source b x).Closed)
    (run : Schedule.Steps (Schedule.Unlabelled (LampingReadingSpec.PermittedFire (source b x)))
      2 (initial b x) r) :
    Readback.graphInput? (graphOf r.net) = some (b.instantiate x) ∧
      ∀ v owner, LampingTerminalPaths.Binds r.net (fun _ => some ()) (FrozenHeadBindings.cursor Unit b x) v owner ↔
        Source.binderAt (b.instantiate x) v = some owner := by
  obtain ⟨one,two⟩ := FrozenHeadSchedule.permitted ct
  obtain rfl := (one.two_steps_iff two).mp run
  obtain ⟨g,_,_,_,matching,_,binds⟩ := correspondence ct (fun _ => some ()) (by simp)
  exact ⟨graph_input ct,fun v owner => (binds v owner).trans (LampingBindingCursor.binding_iff matching).symm⟩

/-- Substituting a shared operand into both children of an application
    preserves each internal binding at precisely the queried copy. -/
theorem duplicated_operand (cx : x.Closed) (bound : Source.binderAt x v = some owner)
    (run : Schedule.Steps (Schedule.Unlabelled (LampingReadingSpec.PermittedFire
      (source (.app (.var 0) (.var 0)) x))) 2 (initial (.app (.var 0) (.var 0)) x) r)
    (leftVar leftBinder : Bool) :
    LampingTerminalPaths.Binds r.net (fun _ => some ()) (FrozenHeadBindings.cursor Unit (.app (.var 0) (.var 0)) x)
      ((if leftVar then .fn else .arg) :: v) ((if leftBinder then .fn else .arg) :: owner) ↔
        leftVar = leftBinder := by
  have ct : (source (.app (.var 0) (.var 0)) x).Closed := ⟨⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,cx⟩
  rw [(prefix_binds ct run).2]
  have atFn : Source.binderAt (.app x x) (.fn :: v) = some (.fn :: owner) :=
    (LexicalSubterm.under_iff (p := [.fn]) (show Source.subtermAt (.app x x) [.fn] = some x by cases x <;> rfl)).mpr bound
  have atArg : Source.binderAt (.app x x) (.arg :: v) = some (.arg :: owner) :=
    (LexicalSubterm.under_iff (p := [.arg]) (show Source.subtermAt (.app x x) [.arg] = some x by cases x <;> rfl)).mpr bound
  change Source.binderAt (.app x x) _ = _ ↔ _
  cases leftVar <;> cases leftBinder <;> simp [atFn,atArg]

end S8S10.PortOrigin.FrozenHeadSubstitution
