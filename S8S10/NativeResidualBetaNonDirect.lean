import S8S10.IdentityBetaContext
import S8S10.DemandWirePaths

/-!
Local residual beta correspondence, independent of the first-beta compiler map.
The source fragment is `(λx. x x) a`, with an arbitrary open operand `a`.
Binder uses may cross any finite negative-fan tree. `ReadSafe` inspects only
pre-net sockets and bounds the operand's read support; it assumes no post-read.
This is not a theorem that every compiled residual has this shape/support.
-/
namespace S8S10.PortOrigin.NativeResidualBetaNonDirect

open DemandTransparentRead (readAt view ReadsAt)
open FanNativeWires (Regular)
open IdentityBetaContext (after patch)
open ContractWire ContractWire.Connectivity ContractWirePath

private theorem old_outer (h : e.away i j) : oldEnd i j 2 e = some (.outer e) := by
  cases e with
  | pin => rfl
  | port n k => obtain ⟨hi,hj⟩ := h; simp [oldEnd,hi,hj]

private theorem frame_walk (w : g.HasWire x y) (hx : oldEnd i j 2 x = some u)
    (hy : oldEnd i j 2 y = some v) :
    Walk (staged nativeSignature g i j .lam patch) u v := by
  have insert {s t z z'} (mem : (s,t) ∈ g.wires)
      (hs : oldEnd i j 2 s = some z) (ht : oldEnd i j 2 t = some z') :
      Walk (staged nativeSignature g i j .lam patch) z z' :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(s,t),mem,by
      change both (oldEnd i j 2) (s,t) = some (z,z')
      simp [both,hs,ht]⟩))
  exact w.elim (fun m => insert m hx hy) (fun m => (insert m hy hx).symm)

/-- Both actual beta seams, proved from staged installation, not stipulated. -/
theorem seam (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app) (k : Nat) (slot : k = 1 ∨ k = 2)
    (left : g.HasWire (.port i k) x) (right : g.HasWire (.port j k) y)
    (hx : x.away i j) (hy : y.away i j) : (after g i j).HasWire x y := by
  have ne : x ≠ y := by
    rintro rfl
    have eq := unique_mate (ends_unique wf) left.symm right.symm
    exact live.1 (Endpoint.port.inj eq).1
  have ji := Ne.symm live.1
  have typed := nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)
  apply (hasWire_iff wf live typed x y).mpr
  refine ⟨ne,?_⟩
  rcases slot with rfl | rfl
  · have l := frame_walk left.symm (old_outer hx) (v := .socket 0) (by simp [oldEnd])
    have r := frame_walk right (u := .socket 2) (by simp [oldEnd,ji]) (old_outer hy)
    exact l.trans ((Walk.edge (List.mem_append_right _ (.head _))).trans r)
  · have l := frame_walk left.symm (old_outer hx) (v := .socket 1) (by simp [oldEnd])
    have r := frame_walk right (u := .socket 3) (by simp [oldEnd,ji]) (old_outer hy)
    exact l.trans ((Walk.edge (List.mem_append_right _ (.tail _ (.head _)))).trans r)

private theorem retain (w : g.HasWire e f) (he : e.away i j) (hf : f.away i j) :
    (after g i j).HasWire e f :=
  w.elim (fun m => .inl (contract_retains_wire m he hf))
    (fun m => .inr (contract_retains_wire m hf he))

private theorem same_view (rg : Regular g) (rh : Regular h)
    (w : g.HasWire e (.port n k)) (w' : h.HasWire e' (.port n k))
    (node : (n,t) ∈ g.nodes) (node' : (n,t) ∈ h.nodes) : view h e' = view g e := by
  cases t <;> rcases k with _|_|_|k <;>
    simp only [view,Readback.view,ReadbackSockets.mate_of_wire rg w,
      ReadbackSockets.mate_of_wire rh w',ReadbackSockets.label_of_mem rg node,
      ReadbackSockets.label_of_mem rh node'] <;> rfl

/-- Finite dependency check on the *old* operand reader. Its first sink may
be the soon-deleted APP argument; all recursive sinks and consulted nodes
must survive. It does not constrain the operand's de Bruijn variables. -/
def ReadSafe (g : Net Tag) (i j : Nat) : Nat → Endpoint → Prop
  | 0,_ => True
  | k+1,e =>
    (∀ n s, Readback.mate g e = some (.port n s) → n ≠ i ∧ n ≠ j) ∧
    match view g e with
    | .abstraction n => (Endpoint.port n 2).away i j ∧ ReadSafe g i j k (.port n 2)
    | .application f a => (f.away i j ∧ ReadSafe g i j k f) ∧ (a.away i j ∧ ReadSafe g i j k a)
    | .follow next => next.away i j ∧ ReadSafe g i j k next
    | _ => True

private theorem seen (hit : readAt g (k+1) env e = some v) :
    ∃ n s t, g.HasWire e (.port n s) ∧ (n,t) ∈ g.nodes := by
  have used : view g e ≠ .stuck := by intro eq; simp [readAt,eq] at hit
  cases mate : Readback.mate g e with
  | none => exact (used (by simp [view,Readback.view,mate])).elim
  | some ep => cases ep with
    | pin => exact (used (by simp [view,Readback.view,mate])).elim
    | port n s =>
      cases tag : Readback.label g n with
      | none =>
        exact (used (by rcases s with _|_|_|s <;> simp only [view,Readback.view,mate,tag] <;> rfl)).elim
      | some t => exact ⟨n,s,t,PassiveReadNormal.mate_wire mate,PassiveReadNormal.label_live tag⟩

/-- Transfer an old read through a changed first wire and retained recursive
support. The output value is derived from the old successful read. -/
theorem read_transfer (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (safe : ReadSafe g i j fuel e) (hit : readAt g fuel env e = some v)
    (head : ∀ n k, g.HasWire e (.port n k) → (after g i j).HasWire e' (.port n k)) :
    readAt (after g i j) fuel env e' = some v := by
  have rg := Regular.of_wellFormed wf
  have rh := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  induction fuel generalizing env e e' v with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨n,s,t,w,node⟩ := seen hit
    have away := safe.1 n s (ReadbackSockets.mate_of_wire rg w)
    have eq := same_view rg rh w (head n s w) node (contract_retains_node node away.1 away.2)
    have child {q : Endpoint} {ctx : List Nat} {value : Term} (ok : q.away i j ∧ ReadSafe g i j k q)
        (read : readAt g k ctx q = some value) : readAt (after g i j) k ctx q = some value := by
      apply ih ok.2 read
      intro m slot wire
      cases k with
      | zero => contradiction
      | succ k => exact retain wire ok.1 (ok.2.1 m slot (ReadbackSockets.mate_of_wire rg wire))
    cases layer : view g e <;> simp only [readAt,layer,eq] at hit ⊢
    case stuck => contradiction
    case binder => exact hit
    case abstraction name =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact Option.map_eq_some_iff.mpr ⟨b,child (by simpa only [ReadSafe,layer] using safe.2) read,rfl⟩
    case application f a =>
      obtain ⟨fn,read,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,read',rfl⟩ := Option.map_eq_some_iff.mp rest
      have ok := safe.2
      simp only [layer] at ok
      exact Option.bind_eq_some_iff.mpr ⟨fn,child ok.1 read,
        Option.map_eq_some_iff.mpr ⟨arg,child ok.2 read',rfl⟩⟩
    case follow next => exact child (by simpa only [layer] using safe.2) hit

private theorem fan_away (rg : Regular g) (live : ActiveAt nativeSignature g i j .lam .app)
    (fan : (n,Tag.dupNeg) ∈ g.nodes) : n ≠ i ∧ n ≠ j := by
  constructor
  · rintro rfl; cases rg.tag_eq fan live.2.1
  · rintro rfl; cases rg.tag_eq fan live.2.2.1

/-- The actual binder seam substitutes the old open operand at any readable
negative-fan use path, on an arbitrary well-formed residual. -/
theorem argument_at_use (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (path : Compiler.BinderReadPath g use (.port i 1)) (away : use.away i j)
    (safe : ReadSafe g i j fuel (.port j 1))
    (hit : readAt g fuel env (.port j 1) = some a) : ReadsAt (after g i j) env use a := by
  have rg := Regular.of_wellFormed wf
  have rh := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  generalize endAt : Endpoint.port i 1 = endpoint at path
  induction path with
  | direct w =>
    cases endAt
    refine ⟨fuel,read_transfer wf live safe hit ?_⟩
    intro n k wire
    have apart : n ≠ i ∧ n ≠ j := by
      cases fuel with
      | zero => contradiction
      | succ k => exact safe.1 n _ (ReadbackSockets.mate_of_wire rg wire)
    exact seam wf live 1 (.inl rfl) w.symm wire away apart
  | @via sink source n slot wire aux fan rest ih =>
    have apart := fan_away rg live fan
    have wire' := retain wire away (show (Endpoint.port n slot).away i j from apart)
    have fan' : (n,Tag.dupNeg) ∈ (after g i j).nodes := contract_retains_node fan apart.1 apart.2
    have next : view (after g i j) sink = .follow (.port n 0) := by
      rcases aux with rfl | rfl <;>
        simp only [view,Readback.view,ReadbackSockets.mate_of_wire rh wire',ReadbackSockets.label_of_mem rh fan'] <;> rfl
    obtain ⟨k,read⟩ := ih apart endAt
    exact ⟨k+1,by simpa only [readAt,next] using read⟩

private theorem app_read (rg : Regular g) (wire : g.HasWire e (.port n 2))
    (node : (n,Tag.app) ∈ g.nodes) (fn : ReadsAt g env (.port n 0) f)
    (arg : ReadsAt g env (.port n 1) a) : ReadsAt g env e (.app f a) := by
  have layer : view g e = .application (.port n 0) (.port n 1) := by
    simp only [view,Readback.view,ReadbackSockets.mate_of_wire rg wire,ReadbackSockets.label_of_mem rg node]; rfl
  obtain ⟨k,hf⟩ := fn
  obtain ⟨l,ha⟩ := arg
  exact ⟨max k l+1,by simp only [readAt,layer,
    DemandTransparentRead.readAt_mono hf (Nat.le_max_left k l),
    DemandTransparentRead.readAt_mono ha (Nat.le_max_right k l),Option.bind_some,Option.map_some]⟩

private theorem lam_read (rg : Regular g) (wire : g.HasWire e (.port n 0))
    (node : (n,Tag.lam) ∈ g.nodes) (body : ReadsAt g (n :: env) (.port n 2) b) :
    ReadsAt g env e (.lam b) := by
  have layer : view g e = .abstraction n := by
    simp only [view,Readback.view,ReadbackSockets.mate_of_wire rg wire,ReadbackSockets.label_of_mem rg node]; rfl
  obtain ⟨k,h⟩ := body
  exact ⟨k+1,by simp only [readAt,layer,h,Option.map_some]⟩

private theorem path_var (rg : Regular g) (node : (i,Tag.lam) ∈ g.nodes)
    (path : Compiler.BinderReadPath g e (.port i 1)) : ReadsAt g (i :: env) e (.var 0) := by
  generalize endAt : Endpoint.port i 1 = endpoint at path
  induction path with
  | @direct sink source wire =>
    cases endAt
    have layer : view g sink = .binder i := by
      simp only [view,Readback.view,ReadbackSockets.mate_of_wire rg wire,ReadbackSockets.label_of_mem rg node]; rfl
    refine ⟨1,?_⟩
    simp only [readAt,layer]
    have index : (i :: env).finIdxOf? i = some ⟨0,by simp⟩ :=
      List.finIdxOf?_eq_some_iff.mpr ⟨rfl,by simp⟩
    simp [index]
  | @via sink source n slot wire aux fan rest ih =>
    have layer : view g sink = .follow (.port n 0) := by
      rcases aux with rfl | rfl <;>
        simp only [view,Readback.view,ReadbackSockets.mate_of_wire rg wire,ReadbackSockets.label_of_mem rg fan] <;> rfl
    obtain ⟨k,h⟩ := ih endAt
    exact ⟨k+1,by simpa only [readAt,layer] using h⟩

/-- An actual surviving APP body and its two readable binder paths. Paths
may have different lengths, share negative fans, and need not be direct. -/
structure Diagonal (g : Net Tag) (i j c : Nat) : Prop where
  node : (c,Tag.app) ∈ g.nodes
  away : c ≠ i ∧ c ≠ j
  body : g.HasWire (.port i 2) (.port c 2)
  fn : Compiler.BinderReadPath g (.port c 0) (.port i 1)
  arg : Compiler.BinderReadPath g (.port c 1) (.port i 1)

/-- The elementary shared-use instance has a real negative fan on both
binder paths; this is not an assumed target readback. -/
theorem diagonal_of_fan (node : (c,Tag.app) ∈ g.nodes) (away : c ≠ i ∧ c ≠ j)
    (body : g.HasWire (.port i 2) (.port c 2)) (fan : (d,Tag.dupNeg) ∈ g.nodes)
    (fn : g.HasWire (.port c 0) (.port d 1)) (arg : g.HasWire (.port c 1) (.port d 2))
    (binder : g.HasWire (.port d 0) (.port i 1)) : Diagonal g i j c :=
  ⟨node,away,body,.via fn (.inl rfl) fan (.direct binder),
    .via arg (.inr rfl) fan (.direct binder)⟩

/-- An open source substitution established on the physical residual.
The source is read from the old net; both copies in the contractum are
obtained through the installed binder seam. No target read is an input. -/
theorem diagonal_contract (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app) (shape : Diagonal g i j c)
    (result : g.HasWire (.port j 2) out) (outside : out.away i j)
    (safe : ReadSafe g i j fuel (.port j 1))
    (operand : readAt g fuel env (.port j 1) = some a) :
    ReadsAt g env out (.app (.lam (.app (.var 0) (.var 0))) a) ∧
    Term.Beta (.app (.lam (.app (.var 0) (.var 0))) a) (.app a a) ∧
    ReadsAt (after g i j) env out (.app a a) ∧
    ¬ g.HasWire (.port i 1) (.port i 2) := by
  have rg := Regular.of_wellFormed wf
  have rh := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have body := app_read (env := i :: env) rg shape.body shape.node (path_var rg live.2.1 shape.fn) (path_var rg live.2.1 shape.arg)
  have fn := lam_read rg live.2.2.2.2.2.symm live.2.1 body
  have source := app_read rg result.symm live.2.2.1 fn ⟨fuel,operand⟩
  have left := argument_at_use wf live shape.fn shape.away safe operand
  have right := argument_at_use wf live shape.arg shape.away safe operand
  have link := seam wf live 2 (.inr rfl) shape.body result shape.away outside
  refine ⟨source,Term.Beta.contract (.app (.var 0) (.var 0)) a,
    app_read rh link.symm (contract_retains_node shape.node shape.away.1 shape.away.2) left right,?_⟩
  intro direct
  have eq := unique_mate rg.unique direct.symm shape.body
  exact shape.away.1 (Endpoint.port.inj eq).1.symm

/-- Specialization to an actual native firing, with no restriction on its
history. In particular, it applies to the second physical beta whenever
the local pre-net shape and operand support have been established. -/
theorem firing (wf : r.net.WellFormed nativeSignature bd) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩) (shape : Diagonal r.net f.positiveId f.negativeId c)
    (result : r.net.HasWire (.port f.negativeId 2) out)
    (outside : out.away f.positiveId f.negativeId)
    (safe : ReadSafe r.net f.positiveId f.negativeId fuel (.port f.negativeId 1))
    (operand : readAt r.net fuel env (.port f.negativeId 1) = some a) :
    ReadsAt r.net env out (.app (.lam (.app (.var 0) (.var 0))) a) ∧
    Term.Beta (.app (.lam (.app (.var 0) (.var 0))) a) (.app a a) ∧
    ReadsAt s.net env out (.app a a) ∧
    ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) := by
  cases fire with
  | @fire i j p n rhs live rule =>
    obtain rfl := congrArg Action.positive beta
    obtain rfl := congrArg Action.negative beta
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    exact diagonal_contract wf live shape result outside safe operand

/-- Compilation supplies well-formedness for any reachable residual, not
only before the first beta. Shape and read-support remain explicit local
obligations; no general reachability completeness is claimed. -/
theorem reachable_firing (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r) (fire : RefFire o r f s)
    (beta : f.action = ⟨.lam,.app,none⟩) (shape : Diagonal r.net f.positiveId f.negativeId c)
    (result : r.net.HasWire (.port f.negativeId 2) out)
    (outside : out.away f.positiveId f.negativeId)
    (safe : ReadSafe r.net f.positiveId f.negativeId fuel (.port f.negativeId 1))
    (operand : readAt r.net fuel env (.port f.negativeId 1) = some a) :
    ReadsAt r.net env out (.app (.lam (.app (.var 0) (.var 0))) a) ∧
    Term.Beta (.app (.lam (.app (.var 0) (.var 0))) a) (.app a a) ∧
    ReadsAt s.net env out (.app a a) ∧
    ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) :=
  firing (reference_compiled_wellFormed closed pre) fire beta shape result outside safe operand

end S8S10.PortOrigin.NativeResidualBetaNonDirect
