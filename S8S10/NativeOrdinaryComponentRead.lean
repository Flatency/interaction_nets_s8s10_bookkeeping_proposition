import S8S10.ScopedReferenceReading
import S8S10.DemandTransparentRead
import Lamping.Lamping.ReadbackMachineExecution

namespace S8S10.PortOrigin.NativeOrdinaryComponentRead

open LampingReadbackConstruction (Component)

/-- The native tag at a row of the retained root component. -/
def nodeTag (c : Component K) (n : Nat) : Option Tag :=
  c.rows[n]?.bind fun row => row.label.map Prod.fst

/-- Interpret one physical native socket, with the two demand ports transparent. -/
def classify (tag : Option Tag) (n slot : Nat) : Readback.View :=
  match tag,slot with
  | some .lam,0 => .abstraction n
  | some .lam,1 => .binder n
  | some .app,2 => .application (.port n 0) (.port n 1)
  | some .lapp,0 => .application (.port n 2) (.port n 1)
  | some .dupNeg,1 | some .dupNeg,2 => .follow (.port n 0)
  | some .frc,0 | some .nfrcPos,0 | some .nfrcNeg,0 => .follow (.port n 1)
  | some .frc,1 | some .nfrcPos,1 | some .nfrcNeg,1 => .follow (.port n 0)
  | _,_ => .stuck

def view (c : Component K) (sink : Endpoint) : Readback.View :=
  match c.neighbor sink with
  | some (.port n slot) => classify (nodeTag c n) n slot
  | _ => .stuck

/-- The native demand-transparent observer uses precisely the same native sockets. -/
theorem native_view (g : Net Tag) (e : Endpoint) :
    DemandTransparentRead.view g e = match Readback.mate g e with
      | some (.port n s) => classify (Readback.label g n) n s | _ => .stuck := by
  unfold DemandTransparentRead.view Readback.view
  cases mate : Readback.mate g e with
  | none => rfl
  | some ep => cases ep with
    | pin => rfl
    | port n s =>
      cases h : Readback.label g n with
      | none => cases s with
        | zero => simp only [h] <;> rfl
        | succ s => cases s <;> simp only [h] <;> rfl
      | some tag =>
        cases s with
        | zero => cases tag <;> simp only [h] <;> rfl
        | succ s => cases s with
          | zero => cases tag <;> simp only [h] <;> rfl
          | succ s => cases s <;> cases tag <;> simp only [h] <;> rfl

def readAt (c : Component K) : Nat → List Nat → Endpoint → Option Term
  | 0,_,_ => none
  | k+1,env,e =>
    match view c e with
    | .stuck => none
    | .binder n => (env.finIdxOf? n).map fun i => .var i.val
    | .abstraction n => (readAt c k (n :: env) (.port n 2)).map .lam
    | .application f a => (readAt c k env f).bind fun fn => (readAt c k env a).map (.app fn)
    | .follow next => readAt c k env next

private def size : Term → Nat
  | .var _ => 1
  | .lam b => size b + 1
  | .app f a => size f + size a + 1

/-- Changing the lexical stack changes only the indices of bound variables
    in a successful read of the same socket. -/
private theorem equal_size (left : readAt c k env e = some t) (right : readAt c j other e = some s) :
    size t = size s := by
  induction k generalizing j env other e t s with
  | zero => contradiction
  | succ k ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      cases layer : view c e <;> simp only [readAt,layer] at left right
      case stuck => contradiction
      case binder =>
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp right
        rfl
      case abstraction =>
        obtain ⟨_,first,rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨_,last,rfl⟩ := Option.map_eq_some_iff.mp right
        exact congrArg (· + 1) (ih first last)
      case application =>
        obtain ⟨_,f,part⟩ := Option.bind_eq_some_iff.mp left
        obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp part
        obtain ⟨_,otherF,part⟩ := Option.bind_eq_some_iff.mp right
        obtain ⟨_,otherA,rfl⟩ := Option.map_eq_some_iff.mp part
        simp only [size,ih f otherF,ih a otherA]
      case follow => exact ih left right

section Geometry
open Lamping Lamping.AG Lamping.AG.Readback
open LampingReadbackConstruction.Component (demand kind slot)
variable [DecidableEq K]

omit [DecidableEq K] in
private theorem classify_row (c : Component K) (row : Fin c.rows.length) (s : Nat) :
    classify (nodeTag c row) row s = classify (some (Component.tag c.rows[row])) row s := by
  simp only [nodeTag,List.getElem?_eq_getElem row.isLt,Option.bind_some,Component.tag]
  cases c.rows[row].label.map Prod.fst <;> rfl

def socket (c : Component K) (ok : c.checked = true) (n : c.Node) {k : Kind}
    (h : ((c.asNet ok).label n).sort = k) (p : Port k) : c.End := .inl ⟨n,h.symm ▸ p⟩

/-- One transparent native move or observable socket of the actual AG machine,
    with the original native coordinate of every syntax child. -/
inductive Instruction (c : Component K) (ok : c.checked = true) (e : c.End) (a : ContextData) :
    S8S10.Readback.View → Prop where
  | stuck : Instruction c ok e a .stuck
  | binder (n : c.Node) (p) (reached : scanOne (c.asNet ok) e a = .terminal ⟨n,p⟩ .var a) :
      Instruction c ok e a (.binder n.val.val)
  | lam (n : c.Node) (p) (h : ((c.asNet ok).label n).sort = .op .lam)
      (reached : scanOne (c.asNet ok) e a = .terminal ⟨n,p⟩ .lam a)
      (zero : ((c.asNet ok).label n).index = 0)
      (physical : c.physical (socket c ok n h lamBody) = .port n.val.val 2) :
      Instruction c ok e a (.abstraction n.val.val)
  | app (n : c.Node) (p) (h : ((c.asNet ok).label n).sort = .op .app)
      (reached : scanOne (c.asNet ok) e a = .terminal ⟨n,p⟩ .app a) :
      Instruction c ok e a (.application (c.physical (socket c ok n h (.inl ()))) (c.physical (socket c ok n h appArg)))
  | follow (next : c.End) (out : ContextData) (reached : scanOne (c.asNet ok) e a = .next next out) :
      Instruction c ok e a (.follow (c.physical next))

theorem scan_node (c : Component K) (ok : c.checked = true) (e : c.End) (a : ContextData)
    (n : c.Node) (k : Kind) (h : ((c.asNet ok).label n).sort = k) (p : Port k)
    (wire : (c.asNet ok).wire e = socket c ok n h p) :
    scanOne (c.asNet ok) e a =
      match portKind k p with
      | some role => .terminal ⟨n,h.symm ▸ p⟩ role a
      | none => match executeControl ((c.asNet ok).label n).index k p a with
        | some (out,b) => .next (socket c ok n h out) b
        | none => .failed .noControlRule := by
  subst k
  simp only [scanOne,wire,socket]
  cases portKind ((c.asNet ok).label n).sort p with
  | some => rfl
  | none => cases executeControl ((c.asNet ok).label n).index ((c.asNet ok).label n).sort p a with
    | none => rfl
    | some pair => cases pair; rfl

theorem node_instruction (c : Component K) (ok : c.checked = true) (e : c.End) (a : ContextData)
    (n : c.Node) (t : Tag) (h : ((c.asNet ok).label n).sort = kind t)
    (ordinary : demand t = false)
    (level : t = .lam → ((c.asNet ok).label n).index = 0)
    (coords : ∀ q : Port (kind t), c.physical (socket c ok n h q) = .port n.val.val (slot t q))
    (p : Port (kind t)) (wire : (c.asNet ok).wire e = socket c ok n h p) :
    Instruction c ok e a (classify (some t) n.val.val (slot t p)) := by
  have actual := scan_node c ok e a n (kind t) h p wire
  cases t with
  | frc | nfrcNeg | nfrcPos => cases ordinary
  | eraNeg | eraPos => exact .stuck
  | lam =>
    cases p with
    | inl u => cases u; exact .lam n _ h actual (level rfl) (coords lamBody)
    | inr b => cases b
               · exact .binder n _ actual
               · exact .stuck
  | app | lapp =>
    cases p with
    | inl u => cases u; exact .stuck
    | inr b => cases b
               · have cell := Instruction.app n _ h actual
                 rw [coords (.inl ()),coords appArg] at cell
                 exact cell
               · exact .stuck
  | dupPos => cases p with
    | inl u => cases u; exact .stuck
    | inr b => cases b <;> exact .stuck
  | dupNeg =>
    cases p with
    | inl u => cases u; exact .stuck
    | inr b =>
      cases b <;>
        (have hop := Instruction.follow (socket c ok n h (.inl ())) _ actual
         rw [coords (.inl ())] at hop
         exact hop)

private theorem transparent_slot (t : Tag) (hd : demand t = true) (n : Nat) (d : Bool) :
    classify (some t) n (if d then 1 else 0) = .follow (.port n (if !d then 1 else 0)) := by
  cases t <;> cases d <;> first | rfl | cases hd

private theorem instruction (c : Component K) (ok : c.checked = true) (e : c.End) (a : ContextData) :
    Instruction c ok e a (view c (c.physical e)) := by
  unfold view
  rw [c.physical_wire ok e]
  cases arrived : (c.asNet ok).wire e with
  | inr target => cases target with
    | inl b => cases b; exact .stuck
    | inr z =>
      obtain ⟨w,d⟩ := z
      change Instruction c ok e a (classify (nodeTag c w.val) w.val (if d then 1 else 0))
      have unary : demand (Component.tag c.rows[w.val]) = true := w.property
      rw [classify_row,transparent_slot _ unary]
      exact .follow (.inr (.inr (w,!d))) a (by simp only [scanOne,arrived])
  | inl p =>
    obtain ⟨n,p⟩ := p
    let t := Component.tag c.rows[n.val]
    change Instruction c ok e a (classify (nodeTag c n.val) n.val (slot t p))
    rw [classify_row]
    exact node_instruction c ok e a n t rfl n.property
      (fun lam => by change (if kind t = .op .fan then _ else 0) = 0; simp [lam,kind])
      (fun _ => rfl) p arrived

end Geometry

section Machine
open Lamping Lamping.AG Lamping.AG.Readback
variable [DecidableEq K] {c : Component K} {ok : c.checked = true}

def FrameData (c : Component K) (ok : c.checked = true) (frames : List (BinderFrame (c.asNet ok)))
    (path : List c.End) : Prop :=
  ∀ f ∈ frames, f.index = 0 ∧ ∃ xs, path = f.stem ++ f.bodyDeparture :: xs

theorem extend_frames (known : FrameData c ok frames path) (e : c.End) :
    FrameData c ok frames (path ++ [e]) := by
  intro f atF
  obtain ⟨zero,xs,same⟩ := known f atF
  refine ⟨zero,@List.append (AG.Endpoint (c.asNet ok)) xs [e],?_⟩
  simp only [same,List.append_eq,List.append_assoc,List.cons_append]

private def Older (c : Component K) (env : List Nat) (t : Term) : Prop :=
  ∀ n ∈ env, ∃ fuel parents body, readAt c fuel parents (.port n 2) = some body ∧ size t ≤ size body

omit [DecidableEq K] in
private theorem older_child (old : Older c env t) (smaller : size s ≤ size t) : Older c env s := by
  intro n atN
  obtain ⟨k,env,body,hit,le⟩ := old n atN
  exact ⟨k,env,body,hit,Nat.le_trans smaller le⟩

theorem candidates_at (n : c.Node) (idx : Nat)
    (found : env[idx]? = some n.val.val) (unique : ∀ j, env[j]? = some n.val.val → j = idx)
    (names : frames.map (fun f : BinderFrame (c.asNet ok) => f.node.val.val) = env)
    (known : FrameData c ok frames path) (out : ContextData) :
    binderCandidates (c.asNet ok) frames n path out = [idx] := by
  let g := c.asNet ok
  have runs (j : Nat) : j ∈ binderCandidates g frames n path out ↔ env[j]? = some n.val.val := by
    rw [mem_binderCandidates,← names,List.getElem?_map]
    constructor
    · rintro ⟨f,look,equal,_,_⟩
      exact Option.map_eq_some_iff.mpr ⟨f,List.mk_mem_zipIdx_iff_getElem?.mp look,congrArg (fun i : c.Node => i.val.val) equal⟩
    · intro found
      obtain ⟨f,look,equal⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨zero,range⟩ := known f (List.mem_of_getElem? look)
      exact ⟨f,List.mk_mem_zipIdx_iff_getElem?.mpr look,Subtype.ext (Fin.ext equal),
        by rw [zero]; exact fun _ h => False.elim (Nat.not_lt_zero _ h),range⟩
  have existsAt := (runs idx).mpr found
  have only (j : Nat) (inside : j ∈ binderCandidates g frames n path out) : j = idx := unique j ((runs j).mp inside)
  have distinct := FramedPath.binderCandidates_nodup g frames n path out
  change binderCandidates g frames n path out = _
  cases actual : binderCandidates g frames n path out with
  | nil => simp [actual] at existsAt
  | cons x xs =>
    obtain rfl : x = idx := only _ (by simp [actual])
    cases xs with
    | nil => rfl
    | cons y ys =>
      have same := only y (by simp [actual])
      exact False.elim ((List.nodup_cons.mp (actual ▸ distinct)).1 (by simp [same]))

private theorem simulation (c : Component K) (ok : c.checked = true) (fuel : Nat)
    (env : List Nat) (e : c.End) (t : Term)
    (read : readAt c fuel env (c.physical e) = some t)
    (unique : env.Nodup) (older : Older c env t) (context : ContextData)
    (stem : List c.End) (frames : List (BinderFrame (c.asNet ok)))
    (names : frames.map (fun f => f.node.val.val) = env)
    (known : FrameData c ok frames (stem ++ [e]))
    (rest : List (ReadbackTask (c.asNet ok))) (values : List Lambda.Term) :
    ∃ k, MachineSteps (c.asNet ok) k ⟨.read e context stem frames :: rest,values⟩
      ⟨rest,LampingProjection.encode t :: values⟩ := by
  induction fuel generalizing env e t context stem frames rest values with
  | zero => contradiction
  | succ fuel ih =>
    let g := c.asNet ok
    let path := stem ++ [e]
    simp only [readAt] at read
    generalize layer : view c (c.physical e) = description at read
    have action := instruction c ok e context
    rw [layer] at action
    cases action with
    | stuck => contradiction
    | binder n p reached =>
      obtain ⟨idx,found,rfl⟩ := Option.map_eq_some_iff.mp read
      have atIdx : env[idx.val]? = some n.val.val :=
        (List.getElem?_eq_getElem idx.isLt).trans (congrArg some (List.finIdxOf?_eq_some_iff.mp found).1)
      have only := candidates_at n idx.val atIdx (fun _ hit =>
        (List.getElem?_inj idx.isLt unique (atIdx.trans hit.symm)).symm) names known context
      exact ⟨1,.cons (by simp only [machineStep,reached,only]; rfl) (.refl _)⟩
    | follow next out reached =>
      obtain ⟨k,tail⟩ := ih env next _ read unique older out path frames names (extend_frames known _) rest values
      exact ⟨_,.cons (by simp only [machineStep,reached]; rfl) tail⟩
    | lam n p h reached zero bodyEq =>
      obtain ⟨body,inside,rfl⟩ := Option.map_eq_some_iff.mp read
      have fresh : n.val.val ∉ env := by
        intro mem
        obtain ⟨j,other,old,prev,le⟩ := older n.val.val mem
        have eq := equal_size inside prev
        change size body + 1 ≤ size old at le
        omega
      have past : Older c (n.val.val :: env) body := by
        intro i atI
        rcases List.mem_cons.mp atI with rfl | mem
        · exact ⟨fuel,_,body,inside,Nat.le_refl _⟩
        · exact older_child older (by change size body ≤ size body+1; omega) i mem
      let dep := socket c ok n h lamBody
      let frame : BinderFrame g := ⟨n,(g.label n).index,path,dep,context⟩
      have nextFrames : FrameData c ok (frame :: frames) (path ++ [dep]) := by
        intro f atF
        rcases List.mem_cons.mp atF with rfl | mem
        · exact ⟨zero,[],rfl⟩
        · exact extend_frames known dep f mem
      obtain ⟨k,child⟩ := ih _ dep body (by simpa only [dep,bodyEq] using inside) (List.nodup_cons.mpr ⟨fresh,unique⟩)
        past context path (frame :: frames) (by simp [frame,names]) nextFrames (.buildLam :: rest) values
      exact ⟨_,.cons (by simp only [machineStep,reached,dif_pos h]; rfl)
        (child.append (.cons rfl (.refl _)))⟩
    | app n p h reached =>
      obtain ⟨fn,found,part⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨arg,seen,rfl⟩ := Option.map_eq_some_iff.mp part
      let left := socket c ok n h (.inl ())
      let right := socket c ok n h appArg
      have lf := older_child older (s := fn) (by simp only [size]; omega)
      have rt := older_child older (s := arg) (by simp only [size]; omega)
      obtain ⟨s,fnRun⟩ := ih _ left _ found unique lf context path frames names (extend_frames known _)
        (.read right context path frames :: .buildApp :: rest) values
      obtain ⟨u,argRun⟩ := ih _ right _ seen unique rt context path frames names (extend_frames known _)
        (.buildApp :: rest) (LampingProjection.encode fn :: values)
      exact ⟨_,.cons (by simp only [machineStep,reached,dif_pos h]; rfl)
        (fnRun.append (argRun.append (.cons rfl (.refl _))))⟩

/-- Every finite ordinary physical read of a checked native component runs to
    the same de Bruijn term in Flatency's actual machine at zero lambda width. -/
theorem component (c : Component K) (ok : c.checked = true)
    (seen : readAt c k [] (.pin 0) = some t) :
    ∃ j, (ExecutableNet.ofNet (c.asNet ok)).runFuel () j = .done (LampingProjection.encode t) := by
  obtain ⟨n,program⟩ := simulation c ok k [] (.inr (.inl ())) t seen (by simp)
    (by intro _ absent; cases absent) [] [] [] rfl (by intro _ absent; cases absent) [] []
  exact ⟨n+1,(program.fuel_more 1).trans rfl⟩

end Machine

/-- The public width search includes any result run on the original component. -/
theorem public_of_component_run (graph : LampingPublicCriterion.TerminalGraph)
    (accepted : (LampingReadbackConstruction.translate graph).isSome)
    (runOriginal : ∀ ok : (LampingReadbackConstruction.componentOf graph).checked = true,
      ∃ j, (Lamping.AG.Readback.ExecutableNet.ofNet
        ((LampingReadbackConstruction.componentOf graph).asNet ok)).runFuel () j =
          .done (LampingProjection.encode t)) :
    ScopedReferenceReading.reading.denotes graph t := by
  let c := LampingReadbackConstruction.componentOf graph
  obtain ⟨net,converted⟩ := Option.isSome_iff_exists.mp accepted
  have chosen := converted
  unfold LampingReadbackConstruction.translate at chosen
  dsimp only at chosen
  split at chosen <;> try contradiction
  unfold LampingReadbackConstruction.Component.translate at chosen
  split at chosen <;> try contradiction
  obtain rfl := Option.some.inj chosen
  have ok : c.checked = true := by assumption
  let target := Lamping.AG.Readback.ExecutableNet.ofNet (c.asNet ok)
  obtain ⟨j,run⟩ := runOriginal ok
  apply (NativeTerminalScopeBound.read_iff graph).mpr
  apply NativeTerminalScopeSearch.of_original (k := j)
  simp only [LampingReadbackConstruction.retainedRead,converted]
  change (match target.runFuel () j with | .done v => some v | _ => none) = some (LampingProjection.encode t)
  change target.runFuel () j = .done _ at run
  rw [run]

/-- The existing public scope reader includes all ordinary, demand-transparent
    reads of its physical component, with their original lexical indices. -/
theorem public_read (graph : LampingPublicCriterion.TerminalGraph)
    (accepted : (LampingReadbackConstruction.translate graph).isSome)
    (seen : readAt (LampingReadbackConstruction.componentOf graph) k [] (.pin 0) = some t) :
    ScopedReferenceReading.reading.denotes graph t :=
  public_of_component_run graph accepted (fun ok => component _ ok seen)

end S8S10.PortOrigin.NativeOrdinaryComponentRead
