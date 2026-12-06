import S8S10.NativeKeyedBetaBodyCheck

/-! One physical beta develops a finite frontier of old keyed redex
occurrences. All support concerns old cursors; the post-read and its term
are constructed. Counts are logical frontier size, not physical length. -/
namespace S8S10.PortOrigin.NativeKeyedBetaFrontier
open NativeBalancedFanRead (rawMove rawRead)
open NativeBetaBodySubstitution (headKept)
open NativeKeyedBetaBody (Supported isCut)
open Schedule (Steps)

/-- Pure relation lifting; no reader or graph assumption. -/
theorem steps_map {R : α → α → Prop} {Q : β → β → Prop} (C : α → β)
    (lift : ∀ {a b}, R a b → Q (C a) (C b)) (h : Steps R n a b) : Steps Q n (C a) (C b) := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons (lift first) ih

/-- Pure counted concatenation; logical counts add. -/
theorem steps_append (left : Steps R n a b) (right : Steps R m b c) : Steps R (n+m) a c := by
  induction left with
  | nil => simpa only [Nat.zero_add] using right
  | cons first _ ih => simpa only [Nat.succ_add] using Steps.cons first (ih right)

/-- Stop at the first selected occurrence on each syntax branch. Body and
operand are read by the existing local substitution theorem, not recursively
developed. The support below certifies that this single source contraction
already yields the physically installed subtree. -/
def count [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (j : Nat) :
    Nat → FanContext.Context K → Endpoint → Nat
  | 0,_,_ => 0
  | k+1,ctx,e =>
    if Readback.mate g e = some (.port j 2) then 1 else
    let (v,next) := rawMove g key e ctx
    match v with
    | .abstraction n => count g key j k next (.port n 2)
    | .application f a => count g key j k next f + count g key j k next a
    | .follow q => count g key j k next q
    | _ => 0

/-- Actual selected old keyed cursors contribute source syntax paths.
Fan hops consume read fuel but do not contribute syntax components. -/
def addresses [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (j : Nat) :
    Nat → FanContext.Context K → Endpoint → List (List Branch)
  | 0,_,_ => []
  | k+1,ctx,e =>
    if Readback.mate g e = some (.port j 2) then [[]] else
    let (v,next) := rawMove g key e ctx
    match v with
    | .abstraction n => (addresses g key j k next (.port n 2)).map (.body :: ·)
    | .application f a =>
        (addresses g key j k next f).map (.fn :: ·) ++ (addresses g key j k next a).map (.arg :: ·)
    | .follow q => addresses g key j k next q
    | _ => []

theorem addresses_length [DecidableEq K] {key : Nat → Tag → K} :
    (addresses g key j fuel ctx e).length = count g key j fuel ctx e := by
  induction fuel generalizing ctx e with
  | zero => rfl
  | succ k ih =>
    by_cases atResult : Readback.mate g e = some (.port j 2)
    · simp [addresses,count,atResult]
    · obtain ⟨v,next,move⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v <;> simp [addresses,count,atResult,move,ih]

/-- Reading the old cursor with more fuel cannot change its selection
script once both reads succeed. Binder lookup may use different scopes. -/
theorem addresses_agree_on_reads [DecidableEq K] {key : Nat → Tag → K}
    (h : rawRead g key fuel env ctx e = some t)
    (other : rawRead g key more otherEnv ctx e = some u) :
    addresses g key j fuel ctx e = addresses g key j more ctx e := by
  induction fuel generalizing more env otherEnv ctx e t u with
  | zero => contradiction
  | succ k ih =>
    cases more with
    | zero => contradiction
    | succ l =>
      by_cases hit : Readback.mate g e = some (.port j 2)
      · simp [addresses,hit]
      · obtain ⟨v,next,move⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
        cases v <;> simp only [addresses,if_neg hit,move] <;>
          simp only [rawRead,NativeBalancedFanRead.decode.eq_2,move] at h other
        case neg.abstraction =>
          obtain ⟨_,left,_⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨_,right,_⟩ := Option.map_eq_some_iff.mp other
          rw [ih left right]
        case neg.application =>
          obtain ⟨_,lf,lr⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨_,la,_⟩ := Option.map_eq_some_iff.mp lr
          obtain ⟨_,rf,rr⟩ := Option.bind_eq_some_iff.mp other
          obtain ⟨_,ra,_⟩ := Option.map_eq_some_iff.mp rr
          rw [ih lf rf,ih la ra]
        case neg.follow => exact ih h other

/-- Stopping at the first selected cursor prevents overlap between the
emitted syntax subtrees, even when the same physical APP is shared. -/
theorem addresses_disjoint [DecidableEq K] {key : Nat → Tag → K} :
    (addresses g key j fuel ctx e).Pairwise (fun p q => ¬ p <+: q ∧ ¬ q <+: p) := by
  induction fuel generalizing ctx e with
  | zero => exact .nil
  | succ k ih =>
    by_cases atResult : Readback.mate g e = some (.port j 2)
    · simp [addresses,atResult]
    · obtain ⟨v,next,move⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v <;> simp only [addresses,if_neg atResult,move]
      case neg.abstraction n =>
        apply List.pairwise_map.mpr
        simpa [List.cons_prefix_cons] using ih (ctx := next) (e := .port n 2)
      case neg.application f a =>
        rw [List.pairwise_append]
        refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
        · simpa [List.cons_prefix_cons] using ih (ctx := next) (e := f)
        · simpa [List.cons_prefix_cons] using ih (ctx := next) (e := a)
        · intro p hp q hq
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
          simp [List.cons_prefix_cons]
      case neg.follow q => exact ih
      all_goals exact .nil

/-- Which physical old cursor and context a selected syntax address
denotes. Descending past another selected occurrence is forbidden. -/
inductive SelectedAt [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (j : Nat) :
    Nat → FanContext.Context K → Endpoint → List Branch → FanContext.Context K → Endpoint → Prop
  | here (hit : Readback.mate g e = some (.port j 2)) :
      SelectedAt g key j (k+1) st e [] st e
  | body (skip : Readback.mate g e ≠ some (.port j 2))
      (move : rawMove g key e st = (.abstraction i,next))
      (child : SelectedAt g key j k next (.port i 2) p out q) :
      SelectedAt g key j (k+1) st e (.body :: p) out q
  | fn (skip : Readback.mate g e ≠ some (.port j 2))
      (move : rawMove g key e st = (.application f a,next))
      (child : SelectedAt g key j k next f p out q) :
      SelectedAt g key j (k+1) st e (.fn :: p) out q
  | arg (skip : Readback.mate g e ≠ some (.port j 2))
      (move : rawMove g key e st = (.application f a,next))
      (child : SelectedAt g key j k next a p out q) :
      SelectedAt g key j (k+1) st e (.arg :: p) out q
  | follow (skip : Readback.mate g e ≠ some (.port j 2))
      (move : rawMove g key e st = (.follow x,next))
      (child : SelectedAt g key j k next x p out q) :
      SelectedAt g key j (k+1) st e p out q

theorem SelectedAt.mate [DecidableEq K] {key : Nat → Tag → K}
    (site : SelectedAt g key j fuel st e p out q) :
    Readback.mate g q = some (.port j 2) := by
  induction site <;> assumption

theorem SelectedAt.mem_addresses [DecidableEq K] {key : Nat → Tag → K}
    (site : SelectedAt g key j fuel st e p out q) : p ∈ addresses g key j fuel st e := by
  induction site with
  | here hit => simp [addresses,hit]
  | body skip move _ ih => simp [addresses,skip,move,ih]
  | fn skip move _ ih => simp [addresses,skip,move,ih]
  | arg skip move _ ih => simp [addresses,skip,move,ih]
  | follow skip move _ ih => simpa [addresses,skip,move] using ih

theorem mem_addresses_iff [DecidableEq K] {key : Nat → Tag → K} :
    p ∈ addresses g key j fuel st e ↔ ∃ out q, SelectedAt g key j fuel st e p out q := by
  refine ⟨?_,fun ⟨_,_,site⟩ => site.mem_addresses⟩
  induction fuel generalizing st e p with
  | zero => simp [addresses]
  | succ k ih =>
    intro observed
    by_cases selected : Readback.mate g e = some (.port j 2)
    · have eq : p = [] := by simpa [addresses,selected] using observed
      subst p
      exact ⟨_,_,.here selected⟩
    · obtain ⟨v,next,move⟩ : ∃ v next, rawMove g key e st = (v,next) := ⟨_,_,rfl⟩
      cases v <;> simp only [addresses,if_neg selected,move] at observed
      case neg.abstraction i =>
        obtain ⟨child,mem,rfl⟩ := List.mem_map.mp observed
        obtain ⟨out,q,site⟩ := ih mem
        exact ⟨out,q,.body selected move site⟩
      case neg.application f a =>
        rcases List.mem_append.mp observed with fn|arg
        · obtain ⟨child,mem,rfl⟩ := List.mem_map.mp fn
          obtain ⟨out,q,site⟩ := ih mem
          exact ⟨out,q,.fn selected move site⟩
        · obtain ⟨child,mem,rfl⟩ := List.mem_map.mp arg
          obtain ⟨out,q,site⟩ := ih mem
          exact ⟨out,q,.arg selected move site⟩
      case neg.follow x =>
        obtain ⟨out,q,site⟩ := ih observed
        exact ⟨out,q,.follow selected move site⟩
      all_goals exact (List.not_mem_nil observed).elim

/-- Finitely checked old frontier. Nonselected layers retain their head.
Selected occurrences carry exactly the old body conditions consumed by
firing_occurrence. No target term/read, owner freshness or global sharing
invariant is present. -/
def SupportedFrontier [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat) :
    Nat → List Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_,_ => True
  | k+1,env,ctx,e =>
    if Readback.mate g e = some (.port j 2) then
      match k with
      | 0 => False
      | l+1 => Supported g key i j env (l+1) ctx l [] ctx (.port i 2) ∧
          isCut g key i env [] ctx (.port i 2) = false
    else
      headKept g i j e = true ∧
      let (v,next) := rawMove g key e ctx
      match v with
      | .abstraction n => SupportedFrontier g key i j k (n :: env) next (.port n 2)
      | .application f a => SupportedFrontier g key i j k env next f ∧ SupportedFrontier g key i j k env next a
      | .follow q => SupportedFrontier g key i j k env next q
      | _ => True

instance frontierDecidable [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j fuel : Nat) (env) (ctx) (e) :
    Decidable (SupportedFrontier g key i j fuel env ctx e) := by
  induction fuel generalizing env ctx e with
  | zero => exact .isTrue trivial
  | succ k ih =>
    letI : ∀ env ctx e, Decidable (SupportedFrontier g key i j k env ctx e) := ih
    dsimp only [SupportedFrontier]
    split
    · cases k <;> dsimp only <;> infer_instance
    · cases (rawMove g key e ctx).1 <;> dsimp only <;> infer_instance

/-- Executable finite old-frontier check; no target term or net input. -/
def check [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j fuel : Nat)
    (env : List Nat) (ctx : FanContext.Context K) (e : Endpoint) : Bool :=
  decide (SupportedFrontier g key i j fuel env ctx e)

theorem check_iff [DecidableEq K] {key : Nat → Tag → K} :
    check g key i j fuel env ctx e = true ↔ SupportedFrontier g key i j fuel env ctx e := by
  simp [check]

/-- Actual retained-head transport under the original RefFire. -/
theorem keep_move (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (kept : headKept r.net f.positiveId f.negativeId e = true)
    (away : e.away f.positiveId f.negativeId) :
    rawMove s.net (NativeRetainedFanNames.labelKey s) e ctx =
      rawMove r.net (NativeRetainedFanNames.labelKey r) e ctx := by
  have keys := NativeRetainedFanNames.retained_labelKeys fire
  cases fire with
  | @fire i j p n rhs live rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    apply NativeKeyedBetaBody.retained_move wf live keys kept
    intro m slot wire
    have head := kept
    unfold headKept at head
    split at head <;> try contradiction
    rename_i id port mate
    split at head <;> try contradiction
    have na : id ≠ i ∧ id ≠ j := by simpa using head
    have same := ReadbackSockets.mate_of_wire (.of_wellFormed wf) wire
    rw [mate] at same
    obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj same)
    exact wire.elim (fun w => .inl (contract_retains_wire w away na))
      (fun w => .inr (contract_retains_wire w na away))

/-- General old selected-occurrence payload on the same finite frontier. -/
def FrontierBy [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (AtApp : Nat → List Nat → FanContext.Context K → Endpoint → Prop) :
    Nat → List Nat → FanContext.Context K → Endpoint → Prop
  | 0,_,_,_ => True
  | k+1,env,ctx,e =>
    if Readback.mate g e = some (.port j 2) then AtApp k env ctx e
    else
      headKept g i j e = true ∧
      let (v,next) := rawMove g key e ctx
      match v with
      | .abstraction n => FrontierBy g key i j AtApp k (n :: env) next (.port n 2)
      | .application f a => FrontierBy g key i j AtApp k env next f ∧ FrontierBy g key i j AtApp k env next a
      | .follow q => FrontierBy g key i j AtApp k env next q
      | _ => True

private def OldAtApp [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) (i j : Nat)
    (n : Nat) (env : List Nat) (ctx : FanContext.Context K) (_ : Endpoint) : Prop :=
  match n with
  | 0 => False
  | k+1 => Supported g key i j env (k+1) ctx k [] ctx (.port i 2) ∧
      isCut g key i env [] ctx (.port i 2) = false

private theorem frontier_of_old [DecidableEq K] {key : Nat → Tag → K}
    (old : SupportedFrontier g key i j fuel env ctx e) :
    FrontierBy g key i j (OldAtApp g key i j) fuel env ctx e := by
  induction fuel generalizing env ctx e with
  | zero => trivial
  | succ k ih =>
    by_cases selected : Readback.mate g e = some (.port j 2)
    · simpa only [SupportedFrontier,FrontierBy,if_pos selected,OldAtApp] using old
    · simp only [SupportedFrontier,FrontierBy,if_neg selected] at old ⊢
      refine ⟨old.1,?_⟩
      have rest := old.2
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove g key e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v <;> simp only [step] at rest ⊢
      all_goals first | exact ih rest | exact ⟨ih rest.1,ih rest.2⟩ | trivial

/-- Traverse the real retained exterior once. Clients can attach different
source witnesses without redoing the physical wire transport. -/
theorem develop_with
    (Evidence : List (List Branch) → Term → Term → Prop)
    (onVar : ∀ idx, Evidence [] (.var idx) (.var idx))
    (onLam : ∀ {ps b c}, Evidence ps b c → Evidence (ps.map (.body :: ·)) (.lam b) (.lam c))
    (onApp : ∀ {ps qs b c a d}, Evidence ps b c → Evidence qs a d →
      Evidence (ps.map (.fn :: ·) ++ qs.map (.arg :: ·)) (.app b a) (.app c d))
    (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx e = some t)
    (support : FrontierBy r.net (NativeRetainedFanNames.labelKey r)
      f.positiveId f.negativeId AtApp fuel env ctx e)
    (atApp : ∀ {k Γ st q v}, Readback.mate r.net q = some (.port f.negativeId 2) →
      q.away f.positiveId f.negativeId →
      rawRead r.net (NativeRetainedFanNames.labelKey r) (k+1) Γ st q = some v →
      AtApp k Γ st q →
      ∃ u l, rawRead s.net (NativeRetainedFanNames.labelKey s) l Γ st q = some u ∧ Evidence [[]] v u)
    (away : e.away f.positiveId f.negativeId) :
    ∃ u outFuel, Evidence (addresses r.net (NativeRetainedFanNames.labelKey r) f.negativeId fuel ctx e) t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel env ctx e = some u := by
  induction fuel generalizing env ctx e t with
  | zero => contradiction
  | succ k ih =>
    by_cases selected : Readback.mate r.net e = some (.port f.negativeId 2)
    · have ok := support
      simp only [FrontierBy,selected,if_true] at ok
      obtain ⟨u,l,post,edge⟩ := atApp selected away hit ok
      exact ⟨u,l,by simpa only [addresses,selected,if_true] using edge,post⟩
    · have ok := support
      simp only [FrontierBy,if_neg selected] at ok
      have moved := keep_move wf fire beta ok.1 away (ctx := ctx)
      have children := NativeKeyedBetaBody.children_away (key := NativeRetainedFanNames.labelKey r) (ctx := ctx) ok.1
      obtain ⟨v,next,step⟩ : ∃ v next, rawMove r.net (NativeRetainedFanNames.labelKey r) e ctx = (v,next) := ⟨_,_,rfl⟩
      cases v with
      | stuck =>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        contradiction
      | binder n =>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        simp only [step,NativeReadCorridorTransfer.Children] at children ok
        split at hit <;> try contradiction
        rename_i idx lookup
        cases Option.some.inj hit
        exact ⟨.var idx,1,by simpa only [addresses,if_neg selected,step] using onVar idx,
          by simp only [rawRead,NativeBalancedFanRead.decode.eq_2,moved,step,lookup]⟩
      | abstraction n =>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        simp only [step,NativeReadCorridorTransfer.Children] at children ok
        obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨u,l,steps,post⟩ := ih body ok.2 children
        exact ⟨.lam u,l+1,by simpa only [addresses,if_neg selected,step] using onLam steps,
          by simp only [rawRead,NativeBalancedFanRead.decode.eq_2,moved,step,post,Option.map_some]⟩
      | application a b =>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        simp only [step,NativeReadCorridorTransfer.Children] at children ok
        obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨u,l,sf,rf⟩ := ih left ok.2.1 children.1
        obtain ⟨w,m,sa,ra⟩ := ih right ok.2.2 children.2
        have rf' := NativeReadCorridorTransfer.mono rf (Nat.le_max_left l m)
        have ra' := NativeReadCorridorTransfer.mono ra (Nat.le_max_right l m)
        exact ⟨.app u w,max l m+1,by simpa only [addresses,if_neg selected,step] using onApp sf sa,
          by simp only [rawRead,NativeBalancedFanRead.decode.eq_2,moved,step,rf',ra',Option.bind_some,Option.map_some]⟩
      | follow q =>
        simp only [rawRead,NativeBalancedFanRead.decode.eq_2,step] at hit
        simp only [step,NativeReadCorridorTransfer.Children] at children ok
        obtain ⟨u,l,steps,post⟩ := ih hit ok.2 children
        exact ⟨u,l+1,by simpa only [addresses,if_neg selected,step] using steps,
          by simpa only [rawRead,NativeBalancedFanRead.decode.eq_2,moved,step] using post⟩

/-- Traverse the real retained exterior once, using any valid local
physical-beta derivation at the selected APP occurrences. -/
theorem develop_by (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx e = some t)
    (support : FrontierBy r.net (NativeRetainedFanNames.labelKey r)
      f.positiveId f.negativeId AtApp fuel env ctx e)
    (atApp : ∀ {k Γ st q v}, Readback.mate r.net q = some (.port f.negativeId 2) →
      q.away f.positiveId f.negativeId →
      rawRead r.net (NativeRetainedFanNames.labelKey r) (k+1) Γ st q = some v →
      AtApp k Γ st q →
      ∃ u l, rawRead s.net (NativeRetainedFanNames.labelKey s) l Γ st q = some u ∧ Term.Beta v u)
    (away : e.away f.positiveId f.negativeId) :
    ∃ u outFuel, Steps Term.Beta (count r.net (NativeRetainedFanNames.labelKey r) f.negativeId fuel ctx e) t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel env ctx e = some u := by
  let Evidence : List (List Branch) → Term → Term → Prop := fun ps t u => Steps Term.Beta ps.length t u
  have onVar (idx : Nat) : Evidence [] (.var idx) (.var idx) := .nil
  have onLam {ps b c} (h : Evidence ps b c) :
      Evidence (ps.map (.body :: ·)) (.lam b) (.lam c) := by
    simpa only [Evidence,List.length_map] using steps_map Term.lam Term.Beta.body h
  have onApp {ps qs b c a d} (p : Evidence ps b c) (q : Evidence qs a d) :
      Evidence (ps.map (.fn :: ·) ++ qs.map (.arg :: ·)) (.app b a) (.app c d) := by
    simpa only [Evidence,List.length_append,List.length_map] using
      steps_append (steps_map (Term.app · a) Term.Beta.fn p) (steps_map (Term.app c) Term.Beta.arg q)
  obtain ⟨u,l,logical,post⟩ := develop_with Evidence onVar onLam onApp wf fire beta hit support
    (fun selected outside read ok => by
      obtain ⟨v,k,seen,edge⟩ := atApp selected outside read ok
      exact ⟨v,k,seen,.cons edge .nil⟩) away
  exact ⟨u,l,by simpa only [Evidence,addresses_length] using logical,post⟩

/-- One real beta, any finite successful old keyed read and its checked
frontier: derive the new term, exact logical count and actual post-read. -/
theorem develop (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel env ctx e = some t)
    (support : SupportedFrontier r.net (NativeRetainedFanNames.labelKey r) f.positiveId f.negativeId fuel env ctx e)
    (away : e.away f.positiveId f.negativeId) :
    ∃ u outFuel, Steps Term.Beta (count r.net (NativeRetainedFanNames.labelKey r) f.negativeId fuel ctx e) t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel env ctx e = some u := by
  apply develop_by wf fire beta hit (frontier_of_old support) _ away
  intro k Γ st q v selected outside read ok
  cases k with
  | zero => exact False.elim ok
  | succ k =>
    exact NativeKeyedBetaBody.firing_occurrence wf fire beta
      (PassiveReadNormal.mate_wire selected) outside read ok.1 ok.2

/-- Native root adapter: its pin is automatically outside the consumed pair. -/
theorem root_develop (wf : r.net.WellFormed nativeSignature [.neg]) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩)
    (hit : rawRead r.net (NativeRetainedFanNames.labelKey r) fuel [] ctx (.pin 0) = some t)
    (support : SupportedFrontier r.net (NativeRetainedFanNames.labelKey r) f.positiveId f.negativeId fuel [] ctx (.pin 0)) :
    ∃ u outFuel, Steps Term.Beta (count r.net (NativeRetainedFanNames.labelKey r) f.negativeId fuel ctx (.pin 0)) t u ∧
      rawRead s.net (NativeRetainedFanNames.labelKey s) outFuel [] ctx (.pin 0) = some u :=
  develop wf fire beta hit support trivial

end S8S10.PortOrigin.NativeKeyedBetaFrontier
