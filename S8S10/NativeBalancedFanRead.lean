import S8S10.NativeOrdinaryComponentRead
import S8S10.NativePrefixPublicRead

namespace S8S10.PortOrigin.NativeBalancedFanRead

open Lamping Lamping.AG Lamping.AG.Readback
open LampingReadbackConstruction (Component ForkKey)
open NativeOrdinaryComponentRead (classify socket Instruction)
open FanContext (push)

variable [DecidableEq K]
variable {c : Component K} {key k l : K} {base : K → Level}

private def keys (c : Component K) := c.rows.map (fun r => r.label.map Prod.snd)

/-- Dense level selected by a producer key in the unmodified component. -/
def level (c : Component K) (k : K) := (keys c).idxOf (some k)

private theorem at_index {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α} (mem : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y; simp
    · have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq] using ih tail

private theorem same_level {c : Component K} (left : some k ∈ keys c) (right : some l ∈ keys c)
    (eq : level c k = level c l) : k = l := by
  have one := at_index left
  have two := at_index right
  change (keys c)[level c k]? = _ at one
  change (keys c)[level c l]? = _ at two
  rw [eq] at one
  exact Option.some.inj (Option.some.inj (one.symm.trans two))

/-- The keyed path test uses the same bit constructors as a physical AG fan. -/
def word (base : Level) : List Bool → Level
  | [] => base
  | false :: xs => .o (word base xs)
  | true :: xs => .star (word base xs)

def Coherent (c : Component K) (base : K → Level) (st : FanContext.Context K) (data : ContextData) : Prop :=
  ∀ k, some k ∈ keys c → data.get (level c k) = word (base k) (st k)

private def Outside (c : Component K) (a b : ContextData) : Prop :=
  ∀ j, (∀ k, some k ∈ keys c → level c k ≠ j) → b.get j = a.get j

private theorem put_at (a : ContextData) (i j : Nat) (x : Level) :
    (a.put i x).get j = if j = i then x else a.get j := by
  rw [←ContextData.denote_get,ContextData.denote_put]
  by_cases low : j < i
  · simp [Context.replace_low _ _ low,Nat.ne_of_lt low]
  · by_cases eq : j = i
    · subst j; simp [Context.replace]
    · have diff : j-i = (j-i-1)+1 := by omega
      rw [Context.replace_high _ _ (by omega),diff,Context.cons_succ]
      simp only [Context.tail,if_neg eq,show i+1+(j-i-1) = j by omega,ContextData.denote_get]

private theorem put_outside (a : ContextData) (active : some key ∈ keys c) (val : Level) :
    Outside c a (a.put (level c key) val) := by
  intro j h
  rw [put_at,if_neg (Ne.symm (h key active))]

private def setStack (st : FanContext.Context K) (key : K) (s : List Bool) : FanContext.Context K :=
  fun k => if k = key then s else st k

private theorem update (h : Coherent c base st data) (present : some k ∈ keys c) (s : List Bool) :
    Coherent c base (setStack st k s) (data.put (level c k) (word (base k) s)) := by
  intro l active
  rw [put_at]
  by_cases eq : l = k
  · simp [setStack,eq]
  · have diff : level c l ≠ level c k := fun same => eq (same_level active present same)
    rw [if_neg diff,h l active]
    simp only [setStack,if_neg eq]

private theorem bit_push (h : Coherent c base st data) (present : some key ∈ keys c) (b : Bool) :
    Coherent c base (push key b st) (data.put (level c key) (word (base key) (b :: st key))) := by
  have eq : push key b st = setStack st key (b :: st key) := by
    funext x
    by_cases same : x = key <;> simp [setStack,push,same]
  rw [eq]
  exact update h present _

def action (entry : Option (Tag × K)) (n slot : Nat) (st : FanContext.Context K) :
    S8S10.Readback.View × FanContext.Context K :=
  match entry,slot with
  | some (.dupNeg,key),1 => (.follow (.port n 0),push key false st)
  | some (.dupNeg,key),2 => (.follow (.port n 0),push key true st)
  | some (.dupPos,key),0 => match st key with
    | [] => (.stuck,st)
    | b :: tail => (.follow (.port n (if b then 2 else 1)),setStack st key tail)
  | lab,s => (classify (lab.map Prod.fst) n s,st)

/-- Both polarities inspect the producer name of the node reached on the
    actual wire. Syntax and demand use the ordinary physical port convention. -/
def move (c : Component K) (e : S8S10.Endpoint) (st : FanContext.Context K) :=
  match c.neighbor e with
  | some (.port n s) => action (c.rows[n]?.bind (·.label)) n s st
  | _ => (.stuck,st)

/-- Tests only those physical lambda frames which are reached by a variable. -/
def positions (env : List Nat) (n : Nat) : List Nat :=
  env.zipIdx.filterMap fun (x,i) => if x = n then some i else none

theorem mem_positions : j ∈ positions env n ↔ env[j]? = some n := by
  constructor
  · intro member
    obtain ⟨⟨x,i⟩,inside,chosen⟩ := List.mem_filterMap.mp member
    change (if x = n then some i else none) = some j at chosen
    split at chosen <;> try contradiction
    cases Option.some.inj chosen
    exact (by assumption : x = n) ▸ List.mk_mem_zipIdx_iff_getElem?.mp inside
  · intro inside
    exact List.mem_filterMap.mpr ⟨(n,j),List.mk_mem_zipIdx_iff_getElem?.mpr inside,by simp⟩

/-- The lexical traversal is shared by raw native identifiers and their
    root-discovery numbering. A variable identifies a single physical frame. -/
def decode (step : S8S10.Endpoint → FanContext.Context K → S8S10.Readback.View × FanContext.Context K) :
    Nat → List Nat → FanContext.Context K → S8S10.Endpoint → Option Term
  | 0,_,_,_ => none
  | fuel+1,env,st,e =>
    let (v,next) := step e st
    match v with
    | .stuck => none
    | .binder n => match positions env n with | [i] => some (.var i) | _ => none
    | .abstraction n => (decode step fuel (n :: env) next (.port n 2)).map .lam
    | .application f a => (decode step fuel env next f).bind fun fn => (decode step fuel env next a).map (.app fn)
    | .follow p => decode step fuel env next p

abbrev readAt (c : Component K) := decode (move c)

private inductive Effect (c : Component K) (base : K → Level) (ok : c.checked = true) (e : c.End) (a : ContextData)
    (st : FanContext.Context K) : S8S10.Readback.View × FanContext.Context K → Prop where
  | stuck : Effect c base ok e a st (.stuck,st)
  | syntaxCell {v} (old : Instruction c ok e a v) (syntaxOnly : ∀ p, v ≠ .follow p) :
      Effect c base ok e a st (v,st)
  | hop (next : c.End) (out : ContextData) (state : FanContext.Context K)
      (run : scanOne (c.asNet ok) e a = .next next out) (valid : Coherent c base state out)
      (rest : Outside c a out) :
      Effect c base ok e a st (.follow (c.physical next),state)

private theorem label_at (c : Component K) (ok : c.checked = true) (i : Fin c.rows.length) :
    ∃ key, c.rows[i].label = some (Component.tag c.rows[i],key) := by
  obtain ⟨⟨tag,key⟩,lab⟩ := Option.isSome_iff_exists.mp
    ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1) _ (List.getElem_mem i.isLt))
  change c.rows[i].label = some (tag,key) at lab
  exact ⟨key,by simp only [Component.tag,lab,Option.map_some,Option.getD_some]⟩

private theorem node_effect (c : Component K) (ok : c.checked = true) (e : c.End) (a : ContextData)
    (st : FanContext.Context K) (valid : Coherent c base st a) (n : c.Node) (tag : Tag) (key : K)
    (h : ((c.asNet ok).label n).sort = Component.kind tag)
    (regular : Component.demand tag = false) (active : some key ∈ keys c)
    (zero : tag = .lam → ((c.asNet ok).label n).index = 0)
    (idx : SoleFanAncestry.Fan tag → ((c.asNet ok).label n).index = level c key)
    (coords : ∀ q : Port (Component.kind tag), c.physical (socket c ok n h q) = .port n.val.val (Component.slot tag q))
    (p : Port (Component.kind tag)) (wire : (c.asNet ok).wire e = socket c ok n h p) :
    Effect c base ok e a st (action (some (tag,key)) n.val.val (Component.slot tag p) st) := by
  have native := NativeOrdinaryComponentRead.node_instruction c ok e a n tag h regular zero coords p wire
  have crossed := NativeOrdinaryComponentRead.scan_node c ok e a n _ h p wire
  cases tag with
  | frc | nfrcPos | nfrcNeg => cases regular
  | eraPos | eraNeg => exact .stuck
  | lam | app | lapp =>
    apply Effect.syntaxCell native
    rcases p with ⟨⟩ | b
    · intro q no; cases no
    · cases b <;> intro q no <;> cases no
  | dupNeg =>
    rw [idx (.inr rfl)] at crossed
    rcases p with ⟨⟩ | b
    · exact .stuck
    · have step : scanOne (c.asNet ok) e a =
          .next (socket c ok n h (.inl ())) (a.put (level c key) (word (base key) (b :: st key))) := by
        rw [crossed]
        cases b <;> simp only [Component.kind,portKind,executeControl,valid key active,word]
      have hop := Effect.hop (st := st) (socket c ok n h (.inl ())) _ (push key b st) step
        (bit_push valid active b) (put_outside a active _)
      rw [coords] at hop
      cases b <;> exact hop
  | dupPos =>
    rw [idx (.inl rfl)] at crossed
    rcases p with ⟨⟩ | b
    · cases stack : st key with
      | nil => simpa [action,Component.slot,Component.kind,portNumber,stack] using (Effect.stuck (c := c) (base := base) (ok := ok) (e := e) (a := a) (st := st))
      | cons b tail =>
        have step : scanOne (c.asNet ok) e a =
            .next (socket c ok n h (.inr b)) (a.put (level c key) (word (base key) tail)) := by
          rw [crossed]
          cases b <;> simp only [Component.kind,portKind,executeControl,valid key active,stack,word,fanO,fanStar]
        have hop := Effect.hop (st := st) (socket c ok n h (.inr b)) _ (setStack st key tail) step
          (update valid active tail) (put_outside a active _)
        rw [coords] at hop
        cases b <;> simpa only [action,Component.slot,Component.kind,portNumber,stack] using hop
    · cases b <;> exact .stuck

private theorem unary_action (tag : Tag) (unary : Component.demand tag = true) (key : K) (n : Nat) (b : Bool)
    (st : FanContext.Context K) : action (some (tag,key)) n (if b then 1 else 0) st =
      (.follow (.port n (if !b then 1 else 0)),st) := by
  cases tag <;> cases b <;> first | rfl | cases unary

private theorem effect (c : Component K) (ok : c.checked = true) (e : c.End)
    (a : ContextData) (st : FanContext.Context K) (valid : Coherent c base st a) :
    Effect c base ok e a st (move c (c.physical e) st) := by
  unfold move
  rw [c.physical_wire ok e]
  cases arrived : (c.asNet ok).wire e with
  | inr target => cases target with
    | inl b => cases b; exact .stuck
    | inr z =>
      obtain ⟨v,b⟩ := z
      obtain ⟨key,lab⟩ := label_at c ok v.val
      change Effect c base ok e a st (action (c.rows[v.val.val]?.bind (·.label)) v.val.val (if b then 1 else 0) st)
      rw [List.getElem?_eq_getElem v.val.isLt,Option.bind_some]
      change Effect c base ok e a st (action c.rows[v.val].label _ _ st)
      rw [lab,unary_action _ v.property]
      exact .hop (.inr (.inr (v,!b))) a st (by simp only [scanOne,arrived]) valid (fun _ _ => rfl)
  | inl endpoint =>
    obtain ⟨n,p⟩ := endpoint
    let t := Component.tag c.rows[n.val]
    obtain ⟨key,lab⟩ := label_at c ok n.val
    change Effect c base ok e a st (action (c.rows[n.val.val]?.bind (·.label)) n.val.val (Component.slot t p) st)
    rw [List.getElem?_eq_getElem n.val.isLt,Option.bind_some]
    change Effect c base ok e a st (action c.rows[n.val].label _ _ st)
    rw [lab]
    have active : some key ∈ keys c := List.mem_map.mpr
      ⟨c.rows[n.val],List.getElem_mem n.val.isLt,by simp only [lab,Option.map_some]⟩
    apply node_effect c ok e a st valid n t key rfl n.property active
      (fun lam => by change (if Component.kind t = .op .fan then _ else 0) = 0; simp [lam,Component.kind])
      _ (fun _ => rfl) p arrived
    intro fan
    have sort : Component.kind t = .op .fan := by rcases fan with he | he <;> simp [he,Component.kind]
    change (if Component.kind t = .op .fan then (keys c).idxOf (c.rows[n.val].label.map Prod.snd) else 0) = _
    simp only [sort,if_true,lab,Option.map_some,level]

open NativeOrdinaryComponentRead (FrameData extend_frames candidates_at)

private theorem simulation (c : Component K) (ok : c.checked = true) (fuel : Nat)
    (env : List Nat) (st : FanContext.Context K) (e : c.End) (t : Term)
    (read : readAt c fuel env st (c.physical e) = some t)
    (context : ContextData) (valid : Coherent c base st context)
    (stem : List c.End) (frames : List (BinderFrame (c.asNet ok)))
    (names : frames.map (fun f => f.node.val.val) = env)
    (known : FrameData c ok frames (stem ++ [e]))
    (rest : List (ReadbackTask (c.asNet ok))) (values : List Lambda.Term) :
    ∃ k, MachineSteps (c.asNet ok) k ⟨.read e context stem frames :: rest,values⟩
      ⟨rest,LampingProjection.encode t :: values⟩ := by
  induction fuel generalizing env st e t context stem frames rest values with
  | zero => contradiction
  | succ fuel ih =>
    let g := c.asNet ok
    let path := stem ++ [e]
    simp only [readAt,decode] at read
    generalize layer : move c (c.physical e) st = description at read
    have actual := effect c ok e context st valid
    rw [layer] at actual
    cases actual with
    | stuck => contradiction
    | hop next out nextSt run after _ =>
      obtain ⟨_,tail⟩ := ih env nextSt next _ read out after path frames names (extend_frames known _) rest values
      exact ⟨_,.cons (by simp only [machineStep,run]; rfl) tail⟩
    | syntaxCell native noHop =>
      cases native with
      | stuck => contradiction
      | follow => exact (noHop _ rfl).elim
      | binder n p reached =>
        change (match positions env n.val.val with | [i] => some (.var i) | _ => none) = some t at read
        split at read <;> try contradiction
        rename_i i taken
        cases Option.some.inj read
        have lookup : env[i]? = some n.val.val := mem_positions.mp (by simp [taken])
        have single (j : Nat) (hit : env[j]? = some n.val.val) : j = i := by
          have mem := mem_positions.mpr hit
          simpa only [taken,List.mem_singleton] using mem
        have only := candidates_at n i lookup single names known context
        exact ⟨1,.cons (by simp only [machineStep,reached,only]; rfl) (.refl _)⟩
      | lam n p h reached zero bodyEq =>
        obtain ⟨body,inside,rfl⟩ := Option.map_eq_some_iff.mp read
        let dep := socket c ok n h lamBody
        let frame : BinderFrame g := ⟨n,(g.label n).index,path,dep,context⟩
        have nextFrames : FrameData c ok (frame :: frames) (path ++ [dep]) := by
          intro f atF
          rcases List.mem_cons.mp atF with rfl | mem
          · exact ⟨zero,[],rfl⟩
          · exact extend_frames known dep f mem
        obtain ⟨_,child⟩ := ih _ st dep body (by simpa only [dep,bodyEq] using inside)
          context valid path (frame :: frames) (by simp [frame,names]) nextFrames (.buildLam :: rest) values
        exact ⟨_,.cons (by simp only [machineStep,reached,dif_pos h]; rfl)
          (child.append (.cons rfl (.refl _)))⟩
      | app n p h reached =>
        obtain ⟨fn,found,part⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨arg,seen,rfl⟩ := Option.map_eq_some_iff.mp part
        let left := socket c ok n h (.inl ())
        let right := socket c ok n h appArg
        obtain ⟨_,fnRun⟩ := ih _ st left _ found context valid path frames names (extend_frames known _)
          (.read right context path frames :: .buildApp :: rest) values
        obtain ⟨_,argRun⟩ := ih _ st right _ seen context valid path frames names (extend_frames known _)
          (.buildApp :: rest) (LampingProjection.encode fn :: values)
        exact ⟨_,.cons (by simp only [machineStep,reached,dif_pos h]; rfl)
          (fnRun.append (argRun.append (.cons rfl (.refl _))))⟩

/-- A keyed native root read supplies a run of the actual Flatency machine.
    Its fan levels are the retained producer levels and its lambda widths are zero. -/
theorem component (c : Component K) (ok : c.checked = true) {fuel : Nat}
    (seen : readAt c fuel [] (fun _ => []) (.pin 0) = some t) :
    ∃ j, (ExecutableNet.ofNet (c.asNet ok)).runFuel () j = .done (LampingProjection.encode t) := by
  obtain ⟨n,program⟩ := simulation (base := fun _ => .empty) c ok fuel [] (fun _ => []) (.inr (.inl ())) t seen [] (by intro _ _; rfl)
    [] [] rfl (by intro _ absent; cases absent) [] []
  exact ⟨n+1,(program.fuel_more 1).trans rfl⟩

/-- The physical read supplies all AG root inputs, transparency and full
    address matching, including the suffix binding each observed variable. -/
theorem semantics (c : Component K) (ok : c.checked = true) {fuel : Nat}
    (seen : readAt c fuel [] (fun _ => []) (.pin 0) = some t) :
    RootInputs (c.asNet ok) () ∧ Transparency (c.asNet ok) () ∧ Matches (c.asNet ok) () (LampingProjection.encode t) := by
  obtain ⟨k,run⟩ := component c ok seen
  apply NativeTerminalSemanticCorrespondence.run_semantics (g := c.asNet ok) (k := k) _ run
  intro n
  change Component.kind (Component.tag c.rows[n.val]) ≠ .op .cro ∧ Component.kind (Component.tag c.rows[n.val]) ≠ .op .bra
  cases Component.tag c.rows[n.val] <;> decide

/-- The public reader on a retained graph gives the same lexical term. -/
theorem public_read (graph : LampingPublicCriterion.TerminalGraph)
    (accepted : (LampingReadbackConstruction.translate graph).isSome) {fuel : Nat}
    (seen : readAt (LampingReadbackConstruction.componentOf graph) fuel [] (fun _ => []) (.pin 0) = some t) :
    ScopedReferenceReading.reading.denotes graph t :=
  NativeOrdinaryComponentRead.public_of_component_run graph accepted (fun ok => component _ ok seen)

/-- Every reachable native prefix supplies its own wire check and producer
    keys, including prefixes starting from nonlinear closed source terms. -/
theorem reachable (closed : t.Closed) (pre : Schedule.Steps (RefStep o) steps (refInit A t) r)
    (seen : readAt (RootComponentProjection.part r.net (NativeRetainedFanNames.labelKey r))
      fuel [] (fun _ => []) (.pin 0) = some v) :
    ScopedReferenceReading.reading.denotes (LampingPublicCriterion.retained r) v := by
  apply public_read _ (NativePrefixPublicRead.accepts closed pre)
  simpa only [NativePrefixPublicRead.component_eq] using seen

/-- Physical scanner departures with their producer-keyed bit stacks. -/
inductive Hops (c : Component K) : Nat → S8S10.Endpoint → FanContext.Context K →
    S8S10.Endpoint → FanContext.Context K → Prop where
  | refl (e st) : Hops c 0 e st e st
  | cons (step : move c e st = (.follow middle,next))
      (tail : Hops c count middle next last out) : Hops c (count+1) e st last out

theorem Hops.append (first : Hops c k₁ e st f mid) (last : Hops c k₂ f mid g out) :
    Hops c (k₁+k₂) e st g out := by
  induction first with
  | refl => simpa only [Nat.zero_add] using last
  | cons step _ ih => simpa only [Nat.succ_add] using Hops.cons step (ih last)

theorem Hops.read (h : Hops c count e st f out) (fuel : Nat) (env : List Nat) :
    readAt c (count+fuel) env st e = readAt c fuel env out f := by
  induction h with
  | refl => simp only [Nat.zero_add]
  | cons step _ ih => simpa only [Nat.succ_add,readAt,decode,step] using ih

private theorem scan_hop (c : Component K) (ok : c.checked = true) (e : c.End) (a : ContextData)
    (valid : Coherent c base st a) (step : move c (c.physical e) st = (.follow f,next)) :
    ∃ (target : c.End) (out : ContextData), c.physical target = f ∧
      Coherent c base next out ∧ Outside c a out ∧ scanOne (c.asNet ok) e a = .next target out := by
  generalize act : move c (c.physical e) st = desc at step
  have run := effect c ok e a st valid
  rw [act] at run
  cases run with
  | stuck => cases step
  | syntaxCell _ no => exact (no f (congrArg Prod.fst step)).elim
  | hop target out state one good others =>
    obtain ⟨ep,rfl⟩ := Prod.mk.inj step
    exact ⟨target,out,S8S10.Readback.View.follow.inj ep,good,others,one⟩

private theorem Hops.lift {start finish : S8S10.Endpoint} (hops : Hops c count start st finish out) (ok : c.checked = true)
    (e : c.End) (ep : c.physical e = start) (a : ContextData) (valid : Coherent c base st a) :
    ∃ (f : c.End) (b : ContextData), c.physical f = finish ∧ Coherent c base out b ∧ Outside c a b ∧
      Nonempty (ScanSteps (c.asNet ok) count e a f b) := by
  induction hops generalizing e a with
  | refl => exact ⟨e,a,ep,valid,fun _ _ => rfl,⟨.refl _ _⟩⟩
  | cons step tail ih =>
    obtain ⟨next,b,pos,mid,first,one⟩ := scan_hop c ok e a valid (ep ▸ step)
    obtain ⟨f,d,dest,good,last,⟨later⟩⟩ := ih next pos b mid
    exact ⟨f,d,dest,good,fun j away => (last j away).trans (first j away),⟨.cons one later⟩⟩

def branch (b : Bool) : Nat := if b then 2 else 1

/-- A physical path may contain any finite concatenation and nesting of
    matching negative and positive fans, interspersed with two-port demands.
    Both ends of each matched pair carry the indicated retained producer key. -/
inductive Tunnel (c : Component K) : Nat → S8S10.Endpoint → S8S10.Endpoint → Prop where
  | refl (e) : Tunnel c 0 e e
  | append (first : Tunnel c p e middle) (last : Tunnel c q middle f) : Tunnel c (p+q) e f
  | demand {key : K} (b : Bool) (edge : c.neighbor e = some (.port n (if b then 1 else 0)))
      (cell : c.rows[n]?.bind (·.label) = some (t,key)) (unary : Component.demand t = true) :
      Tunnel c 1 e (.port n (if !b then 1 else 0))
  | pair {key : K} (b : Bool) (edge : c.neighbor e = some (.port neg (branch b)))
      (openCell : c.rows[neg]?.bind (·.label) = some (.dupNeg,key))
      (inside : Tunnel c p (.port neg 0) middle)
      (closeEdge : c.neighbor middle = some (.port pos 0))
      (closeCell : c.rows[pos]?.bind (·.label) = some (.dupPos,key)) :
      Tunnel c (p+2) e (.port pos (branch b))

private theorem restore (st : FanContext.Context K) (key : K) (b : Bool) :
    setStack (push key b st) key (st key) = st := by
  funext l
  by_cases eq : l = key <;> simp [setStack,push,eq]

theorem Tunnel.hops (route : Tunnel c count e f) (st : FanContext.Context K) :
    Hops c count e st f st := by
  induction route generalizing st with
  | refl => exact .refl _ _
  | append _ _ first last => exact (first st).append (last st)
  | demand b edge cell unary =>
    exact .cons (by simp only [move,edge,cell,unary_action _ unary]) (.refl _ _)
  | @pair e neg p middle pos key b edge openCell inside closeEdge closeCell ih =>
    have opening : move c e st = (.follow (.port neg 0),push key b st) := by
      cases b <;> simp only [move,edge,openCell] <;> rfl
    have closing : move c middle (push key b st) = (.follow (.port pos (branch b)),st) := by
      simp only [move,closeEdge,closeCell,action,show push key b st key = b :: st key by simp [push],restore,branch]
    exact .cons opening ((ih (push key b st)).append (.cons closing (.refl _ _)))

/-- A matched corridor leaves lexical scope and every fan stack available to
    the continuation, and consumes exactly its physical length. -/
theorem Tunnel.read (route : Tunnel c count e f) (fuel : Nat) (env : List Nat) (st : FanContext.Context K) :
    readAt c (count+fuel) env st e = readAt c fuel env st f :=
  (route.hops st).read fuel env

/-- The actual AG scanner follows the whole corridor, including every
    positive principal port, and returns its entire classical context. -/
theorem Tunnel.scan {start finish : S8S10.Endpoint} (route : Tunnel c count start finish) (ok : c.checked = true) (e : c.End)
    (ep : c.physical e = start) (a : ContextData) :
    ∃ (f : c.End) (b : ContextData), c.physical f = finish ∧ Context.ofList b = Context.ofList a ∧
      Nonempty (ScanSteps (c.asNet ok) count e a f b) := by
  let initial : FanContext.Context K := fun _ => []
  let bottom := fun key => a.get (level c key)
  have valid : Coherent c bottom initial a := fun _ _ => rfl
  obtain ⟨f,b,dest,endSt,others,trace⟩ := (route.hops initial).lift ok e ep a valid
  refine ⟨f,b,dest,Context.ext fun j => ?_,trace⟩
  simp only [ContextData.denote_get]
  by_cases used : ∃ key, some key ∈ keys c ∧ level c key = j
  · obtain ⟨key,active,rfl⟩ := used
    exact (endSt key active).trans (valid key active).symm
  · exact others j fun key active eq => used ⟨key,active,eq⟩

/-- A physical λ-tree in a retained component. Matched fan corridors may
    occur at the root, under lambdas, and independently in both subterms of
    an application. Each leaf uses the specified physical binder test. -/
inductive PhysicalTree (c : Component K) (binds : List Nat → Nat → Nat → Prop) :
    List Nat → S8S10.Endpoint → Term → Prop where
  | var {key : K} (wire : c.neighbor e = some (.port n 1))
      (cell : c.rows[n]?.bind (·.label) = some (.lam,key)) (bound : binds env n i) :
      PhysicalTree c binds env e (.var i)
  | lam {key : K} (wire : c.neighbor e = some (.port n 0))
      (cell : c.rows[n]?.bind (·.label) = some (.lam,key))
      (inside : PhysicalTree c binds (n :: env) (.port n 2) b) : PhysicalTree c binds env e (.lam b)
  | app {key : K} (strict : Bool) (wire : c.neighbor e = some (.port n (if strict then 2 else 0)))
      (cell : c.rows[n]?.bind (·.label) = some (if strict then .app else .lapp,key))
      (left : PhysicalTree c binds env (.port n (if strict then 0 else 2)) f)
      (right : PhysicalTree c binds env (.port n 1) a) : PhysicalTree c binds env e (.app f a)
  | corridor (route : Tunnel c count e f) (body : PhysicalTree c binds env f t) : PhysicalTree c binds env e t

abbrev PhysicalSyntax (c : Component K) := PhysicalTree c fun env n i => positions env n = [i]

/-- A physical tree constructs a uniform finite read for every initial
    keyed context. No traversal result is an input of the construction. -/
theorem PhysicalSyntax.read (tree : PhysicalSyntax c env e t) :
    ∃ fuel, ∀ extra st, readAt c (fuel+extra) env st e = some t := by
  induction tree with
  | var wire cell bound =>
    exact ⟨1,by intro extra st; simp [Nat.succ_add,readAt,decode,move,wire,cell,action,classify,bound]⟩
  | lam wire cell _ ih =>
    obtain ⟨k,child⟩ := ih
    exact ⟨k+1,by intro extra st; simp [Nat.succ_add,readAt,decode,move,wire,cell,action,classify,child extra st]⟩
  | app strict wire cell _ _ ihL ihR =>
    obtain ⟨k,left⟩ := ihL
    obtain ⟨j,right⟩ := ihR
    refine ⟨k+j+1,fun extra st => ?_⟩
    have l := left (j+extra) st
    have r := right (k+extra) st
    rw [← Nat.add_assoc] at l
    rw [← Nat.add_assoc,Nat.add_comm j k] at r
    cases strict <;> simp [Nat.succ_add,readAt,decode,move,wire,cell,action,classify] at l r ⊢ <;> simp [l,r]
  | corridor route _ ih =>
    obtain ⟨k,child⟩ := ih
    exact ⟨_+k,fun extra st => by rw [Nat.add_assoc,route.read]; exact child extra st⟩

/-- Only raw corridor wires, retained labels and lexical ancestors are
    required to obtain the public de Bruijn reading on a reachable graph. -/
theorem PhysicalSyntax.reachable (closed : t.Closed) (pre : Schedule.Steps (RefStep o) steps (refInit A t) r)
    (tree : PhysicalSyntax (RootComponentProjection.part r.net (NativeRetainedFanNames.labelKey r))
      [] (.pin 0) v) : ScopedReferenceReading.reading.denotes (LampingPublicCriterion.retained r) v := by
  obtain ⟨k,all⟩ := tree.read
  exact NativeBalancedFanRead.reachable closed pre (all 0 (fun _ => []))

end S8S10.PortOrigin.NativeBalancedFanRead
