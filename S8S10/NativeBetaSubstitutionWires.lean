import S8S10.NativeStandardSemanticCorrespondence

namespace S8S10.PortOrigin.NativeBetaSubstitution

open AffineAdminPatch (unary syntaxTag syntaxSlot)
open DemandSkeletonRead (socket)
open DemandTransparentRead (ReadsAt readAt)
open NativeFirstBetaProgress (spliceColors)

/-- A particular physical first beta, including all the demand moves that led to it. -/
structure Firing where
  term : Term
  placement : Placement
  before : RefState
  event : Frame
  after : RefState
  oracle : Oracle
  frames : List Frame
  closed : term.Closed
  history : Schedule.Trace (RefFire oracle) frames (refInit placement term) before
  first : ∀ f ∈ frames, f.action ≠ ⟨.lam,.app,none⟩
  fire : RefFire oracle before event after
  beta : event.action = ⟨.lam,.app,none⟩

namespace Firing

abbrev input (w : Firing) := compileRoot w.placement w.term
abbrev output (w : Firing) := w.after.net
abbrev name (w : Firing) := DemandSkeletonCuts.names w.before.past
abbrev fn (w : Firing) := w.name w.event.positiveId
abbrev ap (w : Firing) := w.name w.event.negativeId
noncomputable abbrev resid (w : Firing) := DemandSkeletonTransport.byName w.output w.name

theorem wf (w : Firing) : w.input.WellFormed nativeSignature [.neg] := compileRoot_wellFormed _ _ w.closed
theorem wf' (w : Firing) : w.output.WellFormed nativeSignature [.neg] :=
  w.fire.wellFormed (reference_compiled_wellFormed w.closed w.history.steps)

theorem parents (w : Firing) : (w.fn,Tag.lam) ∈ w.input.nodes ∧ ∃ s, (w.ap,s) ∈ w.input.nodes ∧ (s = .app ∨ s = .lapp) := by
  have inv := DemandSkeletonInventory.trace w.history w.wf (fun f mem =>
    NormalInputReadback.preserves _ ((NativeFirstBetaProgress.before_beta w.closed w.history w.first).1 f mem)) (DemandSkeletonInventory.named_initial _)
  obtain ⟨t,A,r,f,u,o,fs,ct,pre,free,edge,kind⟩ := w
  cases edge with
  | @fire i j a k rhs cut _ =>
    obtain rfl : a = .lam := congrArg Action.positive kind
    obtain rfl : k = .app := congrArg Action.negative kind
    obtain ⟨n,⟨l,live,_,same⟩,eq,_⟩ := inv.backward (t := .lam) ⟨.lam,cut.2.1,rfl,rfl⟩
    obtain ⟨m,⟨v,node,_,vs⟩,eq',_⟩ := inv.backward (t := .app) ⟨.app,cut.2.2.1,rfl,rfl⟩
    obtain rfl : l = .lam := by cases l <;> first | rfl | contradiction
    change n = DemandSkeletonCuts.names r.past i at eq
    change m = DemandSkeletonCuts.names r.past j at eq'
    rw [eq] at live
    rw [eq'] at node
    exact ⟨live,v,node,by cases v <;> first | exact .inl rfl | exact .inr rfl | contradiction⟩

abbrev Away (w : Firing) (n : Nat) := n ≠ w.fn ∧ n ≠ w.ap

theorem fan_away (w : Firing) (old : (n,Tag.dupNeg) ∈ w.input.nodes) : w.Away n := by
  obtain ⟨lam,s,app,tag⟩ := w.parents
  let reg := FanNativeWires.Regular.of_wellFormed w.wf
  constructor
  · rintro rfl; cases reg.tag_eq old lam
  · rintro rfl; rcases tag with rfl|rfl <;> cases reg.tag_eq old app

private theorem former (w : Firing) (here : (n,a) ∈ w.output.nodes) : (n,a) ∈ w.before.net.nodes := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,edge,beta⟩ := w
  cases edge with
  | @fire i j pos neg rhs _ rule =>
    obtain rfl : pos = .lam := congrArg Action.positive beta
    obtain rfl : neg = .app := congrArg Action.negative beta
    obtain rfl := Option.some.inj (rule.symm.trans (IdentityBetaContext.native_patch _))
    simp only [output,contract,IdentityBetaContext.patch,List.map_nil,List.append_nil] at here
    exact (List.mem_filter.mp here).1

theorem survives (w : Firing) (old : (n,t) ∈ w.input.nodes) (ord : unary t = false) (away : w.Away n) :
    ∃ s, (w.resid n,s) ∈ w.output.nodes ∧ syntaxTag s = syntaxTag t ∧ unary s = false ∧ w.name (w.resid n) = n := by
  have inv := DemandSkeletonInventory.trace w.history w.wf (fun f mem =>
    NormalInputReadback.preserves _ ((NativeFirstBetaProgress.before_beta w.closed w.history w.first).1 f mem)) (DemandSkeletonInventory.named_initial _)
  obtain ⟨m,⟨s,live,keep,kind⟩,key,_⟩ := inv.forward (t := syntaxTag t) ⟨t,old,ord,rfl⟩
  have eq : w.name m = n := key
  have present : (m,s) ∈ w.output.nodes := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,edge,_⟩ := w
    cases edge with
    | fire _ _ =>
      exact contract_retains_node live (fun e => away.1 (e ▸ eq.symm)) (fun e => away.2 (e ▸ eq.symm))
  have exists_ : ∃ i, (∃ a, DemandSkeletonInventory.Visible w.output i a) ∧ w.name i = n :=
    ⟨m,⟨_,s,present,keep,kind⟩,eq⟩
  have chosen : (w.resid n,s) ∈ w.output.nodes ∧ w.name (w.resid n) = n := by
    rw [resid,DemandSkeletonTransport.byName,dif_pos exists_]
    obtain ⟨tag,other⟩ := exists_.choose_spec.1
    obtain ⟨a,here,ordinary,same⟩ := other
    have previous := w.former here
    have unique := inv.right (s := tag) (t := syntaxTag t) ⟨a,previous,ordinary,same⟩ ⟨s,live,keep,kind⟩ (exists_.choose_spec.2.trans eq.symm)
    exact ⟨unique ▸ present,exists_.choose_spec.2⟩
  exact ⟨s,chosen.1,kind,keep,chosen.2⟩

theorem lam (w : Firing) (old : (n,Tag.lam) ∈ w.input.nodes) (away : w.Away n) :
    (w.resid n,Tag.lam) ∈ w.output.nodes ∧ w.name (w.resid n) = n := by
  obtain ⟨s,live,k,_,eq⟩ := w.survives old rfl away
  obtain rfl : s = .lam := by cases s <;> first | rfl | contradiction
  exact ⟨live,eq⟩

/-- A consuming port, or the external root. -/
def Sink (g : Net Tag) (e : Endpoint) : Prop := e = .pin 0 ∨
  ∃ n s k, e = .port n k ∧ (n,s) ∈ g.nodes ∧ unary s = false ∧ s.ports[k]? = some .neg

def Located (w : Firing) (e old : Endpoint) : Prop := ∀ vis a b hidden,
  ContractColorExtension.Mono (DemandSkeletonCuts.paint w.input id (spliceColors w.fn w.ap a b vis) hidden) w.input.wires →
  vis (DemandSkeletonPaths.socketOf w.output w.name e) =
    DemandSkeletonCuts.paint w.input id (spliceColors w.fn w.ap a b vis) hidden old

theorem Located.along {w : Firing} (loc : w.Located e old) (wire : w.input.HasWire old v) : w.Located e v :=
  fun vis a b hid mono => (loc vis a b hid mono).trans (WireObservation.Monochrome.across mono wire)

theorem color_socket (wf : g.WellFormed nativeSignature boundary) (node : (n,t) ∈ g.nodes)
    (ord : unary t = false) (vis hid k) :
    DemandSkeletonCuts.paint g id vis hid (socket t n k) = vis (.port n k) := by
  simp only [socket,DemandSkeletonCuts.paint,DemandSkeletonCuts.tag_live wf node,ord,Bool.false_eq_true,if_false,id_eq,
    DemandSkeletonRead.syntaxSlot_involutive]

theorem named (wf : g.WellFormed nativeSignature boundary) (live : (n,t) ∈ g.nodes) (name k) :
    DemandSkeletonPaths.socketOf g name (socket t n k) = .port (name n) k := by
  simp only [DemandSkeletonPaths.socketOf,socket,DemandSkeletonCuts.tag_live wf live,DemandSkeletonRead.syntaxSlot_involutive]

theorem self (w : Firing) (old : (n,t) ∈ w.input.nodes) (ord : unary t = false) (away : w.Away n)
    (live : (m,s) ∈ w.output.nodes) (eq : w.name m = n) (k) : w.Located (socket s m k) (socket t n k) := by
  intro vis a b hid _
  rw [named w.wf' live,color_socket w.wf old ord,eq]
  simp only [spliceColors,if_neg (not_or.mpr away)]

theorem root (w : Firing) : w.Located (.pin 0) (.port 0 0) := by
  let s : Compiler.Builder := ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩
  have ext := Compiler.CompiledForks.emit_extends w.placement [] (.port 0 0) s w.term
  have live : (0,Tag.nfrcNeg) ∈ w.input.nodes := List.mem_reverse.mpr (ext.nodes List.mem_cons_self)
  have wire : w.input.HasWire (.pin 0) (.port 0 1) := .inl (List.mem_reverse.mpr (ext.wires List.mem_cons_self))
  intro vis a b hid mono
  simpa only [DemandSkeletonCuts.paint,DemandSkeletonCuts.tag_live w.wf live,unary,if_true,DemandSkeletonPaths.socketOf,spliceColors]
    using WireObservation.Monochrome.across mono wire

theorem seam (w : Firing) (app : (w.ap,t) ∈ w.input.nodes) (tag : t = .app ∨ t = .lapp)
    (k : Nat) : w.Located e (socket t w.ap k) ↔ w.Located e (.port w.fn k) := by
  have l := w.parents.1
  rcases tag with rfl|rfl <;> unfold Located <;>
    (apply forall_congr'; intro vis; apply forall_congr'; intro a; apply forall_congr'; intro b
     apply forall_congr'; intro hid; apply forall_congr'; intro _
     rw [color_socket w.wf app rfl,show (.port w.fn k) = socket .lam w.fn k from rfl,color_socket w.wf l rfl]
     simp [spliceColors])

theorem join (w : Firing) (src : Sink w.output e) (loc : w.Located e (socket t n k))
    (old : (n,t) ∈ w.input.nodes) (ord : unary t = false) (away : w.Away n)
    (node : (m,s) ∈ w.output.nodes) (ordinary : unary s = false) (eq : w.name m = n)
    (positive : s.ports[syntaxSlot s k]? = some .pos) :
    DemandWirePaths.Path w.output e (socket s m k) := by
  have left : DemandSkeletonPaths.OrdinaryEnd w.output e := by
    rcases src with rfl|⟨i,q,j,rfl,alive,keep,_⟩
    · exact .pin _
    · exact .port alive keep _
  have ne : e ≠ socket s m k := by
    rintro rfl
    rcases src with impossible|⟨i,q,j,ports,alive,_,negative⟩
    · cases impossible
    · obtain ⟨rfl,rfl⟩ := Endpoint.port.inj ports
      cases (FanNativeWires.Regular.of_wellFormed w.wf').tag_eq node alive
      rw [positive] at negative
      contradiction
  apply (NativeFirstBetaProgress.first_beta_paths w.closed w.history w.first w.fire w.beta left (.port node ordinary _) ne).mpr
  rintro vis a b ⟨hid,mono⟩
  change vis (DemandSkeletonPaths.socketOf w.output w.name e) = vis (DemandSkeletonPaths.socketOf w.output w.name (socket s m k))
  rw [loc vis a b hid mono,color_socket w.wf old ord,named w.wf' node,eq]
  simp only [spliceColors,if_neg (not_or.mpr away)]

theorem binder (w : Firing) (src : Sink w.output e) (loc : w.Located e (.port n 1))
    (old : (n,Tag.lam) ∈ w.input.nodes) (away : w.Away n) (i : Fin env.length) (index : env.finIdxOf? (w.resid n) = some i) :
    ReadsAt w.output env e (.var i.val) := by
  obtain ⟨live,eq⟩ := w.lam old away
  have walk := w.join (t := .lam) (k := 1) src loc old rfl away live rfl eq rfl
  let reg := FanNativeWires.Regular.of_wellFormed w.wf'
  obtain ⟨last,wire,rest⟩ := walk.last_wire reg
  have view : DemandTransparentRead.view w.output last = .binder (w.resid n) := by
    simp only [DemandTransparentRead.view,Readback.view,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg live,socket,syntaxSlot]; rfl
  exact (rest _ _).mpr ⟨1,by simp [readAt,view,index]⟩

theorem uses (w : Firing) (route : Compiler.BinderReadPath w.input old owner) (src : Sink w.output e) (loc : w.Located e old)
    (read : ∀ q, Sink w.output q → w.Located q owner → ReadsAt w.output env q v) : ReadsAt w.output env e v := by
  induction route generalizing e with
  | direct wire => exact read _ src (loc.along wire)
  | @via _ _ n k wire branch fan _ ih =>
    have away := w.fan_away fan
    obtain ⟨s,live,kind,_,eq⟩ := w.survives fan rfl away
    obtain rfl : s = .dupNeg := by cases s <;> first | rfl | contradiction
    have pos : Tag.dupNeg.ports[syntaxSlot .dupNeg k]? = some .pos := by rcases branch with rfl|rfl <;> rfl
    have walk := w.join (t := .dupNeg) (k := k) src (loc.along wire) fan rfl away live rfl eq pos
    let reg := FanNativeWires.Regular.of_wellFormed w.wf'
    obtain ⟨last,ink,rest⟩ := walk.last_wire reg
    have view : DemandTransparentRead.view w.output last = .follow (.port (w.resid n) 0) := by
      rcases branch with rfl|rfl <;>
        (simp only [DemandTransparentRead.view,Readback.view,ReadbackSockets.mate_of_wire reg ink,ReadbackSockets.label_of_mem reg live,socket,syntaxSlot] <;> rfl)
    obtain ⟨fuel,ok⟩ := ih (e := .port (w.resid n) 0) (.inr ⟨_,_,_,rfl,live,rfl,rfl⟩) (w.self fan rfl away live eq 0) read
    exact (rest _ _).mpr ⟨fuel+1,by simpa only [readAt,view] using ok⟩

theorem abstraction (w : Firing) (src : Sink w.output e) (loc : w.Located e (.port n 0))
    (node : (n,Tag.lam) ∈ w.input.nodes) (away : w.Away n)
    (body : ∀ q, Sink w.output q → w.Located q (.port n 2) → ReadsAt w.output (w.resid n :: env) q b) :
    ReadsAt w.output env e (.lam b) := by
  obtain ⟨live,eq⟩ := w.lam node away
  have walk := w.join (t := .lam) (k := 0) src loc node rfl away live rfl eq rfl
  let reg := FanNativeWires.Regular.of_wellFormed w.wf'
  obtain ⟨last,wire,rest⟩ := walk.last_wire reg
  have view : DemandTransparentRead.view w.output last = .abstraction (w.resid n) := by
    simp only [DemandTransparentRead.view,Readback.view,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg live,socket,syntaxSlot]; rfl
  obtain ⟨d,ok⟩ := body _ (.inr ⟨_,_,_,rfl,live,rfl,rfl⟩) (w.self node rfl away live eq 2)
  change readAt w.output d (w.resid n :: env) (.port (w.resid n) 2) = some b at ok
  exact (rest _ _).mpr ⟨d+1,by simp only [readAt,view,ok,Option.map_some]⟩

theorem application (w : Firing) (src : Sink w.output e) (loc : w.Located e (socket t n 2))
    (node : (n,t) ∈ w.input.nodes) (tag : t = .app ∨ t = .lapp) (away : w.Away n)
    (left : ∀ q, Sink w.output q → w.Located q (socket t n 0) → ReadsAt w.output env q b)
    (right : ∀ q, Sink w.output q → w.Located q (socket t n 1) → ReadsAt w.output env q x) :
    ReadsAt w.output env e (.app b x) := by
  have oldOrd : unary t = false := by rcases tag with rfl|rfl <;> rfl
  obtain ⟨u,live,kind,keep,eq⟩ := w.survives node oldOrd away
  have next : u = .app ∨ u = .lapp := by rcases tag with rfl|rfl <;> cases u <;> first | exact .inl rfl | exact .inr rfl | contradiction
  have sign (k : Nat) (which : k = 0 ∨ k = 1) : u.ports[syntaxSlot u k]? = some .neg := by
    rcases which with rfl|rfl <;> rcases next with rfl|rfl <;> rfl
  have walk := w.join (k := 2) src loc node oldOrd away live keep eq (by rcases next with rfl|rfl <;> rfl)
  obtain ⟨d,hf⟩ := left _ (.inr ⟨_,_,_,rfl,live,keep,sign 0 (.inl rfl)⟩) (w.self node oldOrd away live eq 0)
  obtain ⟨bnd,hx⟩ := right _ (.inr ⟨_,_,_,rfl,live,keep,sign 1 (.inr rfl)⟩) (w.self node oldOrd away live eq 1)
  change readAt w.output d env (socket u (w.resid n) 0) = some b at hf
  change readAt w.output bnd env (socket u (w.resid n) 1) = some x at hx
  let reg := FanNativeWires.Regular.of_wellFormed w.wf'
  obtain ⟨last,wire,rest⟩ := walk.last_wire reg
  have view : DemandTransparentRead.view w.output last = .application (socket u (w.resid n) 0) (socket u (w.resid n) 1) := by
    rcases next with rfl|rfl <;>
      (simp only [DemandTransparentRead.view,Readback.view,ReadbackSockets.mate_of_wire reg wire,ReadbackSockets.label_of_mem reg live,socket,syntaxSlot] <;> rfl)
  exact (rest _ _).mpr ⟨max d bnd+1,by simp only [readAt,view,DemandTransparentRead.readAt_mono hf (Nat.le_max_left d bnd),
    DemandTransparentRead.readAt_mono hx (Nat.le_max_right d bnd),Option.bind_some,Option.map_some]⟩

end Firing
end S8S10.PortOrigin.NativeBetaSubstitution
