import S8S10.DemandSkeletonRead
import S8S10.NativeReadCorridorTransfer
import S8S10.NativeKeyedCursorInverse

/-! Keyed extension of the actual syntax-skeleton wire simulation.
One read-tree induction serves every administrative geometry below. -/
namespace S8S10.PortOrigin.NativeKeyedSkeletonTransport
open AffineAdminPatch (syntaxTag syntaxSlot unary)
open DemandSkeletonRead (Simulation Paired socket)
open DemandWirePaths (Path Across)
open NativeBalancedFanRead (rawMove rawRead decode positions setStack)
open NativeReadCorridorTransfer (Skip)
open FanNativeWires (Regular)

def FanKeys (g : Net Tag) (f : Nat → Nat) (oldKey key : Nat → Tag → K) : Prop :=
  ∀ n tag, (n,tag) ∈ g.nodes → (tag = .dupPos ∨ tag = .dupNeg) → oldKey n tag = key (f n) tag

def Binders (g : Net Tag) (env : List Nat) : Prop := ∀ n ∈ env, (n,Tag.lam) ∈ g.nodes

private theorem filterMap_congr_on {xs : List α} {F G : α → Option β}
    (same : ∀ x ∈ xs, F x = G x) : xs.filterMap F = xs.filterMap G := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,same x (.head _),ih (fun y h => same y (.tail _ h))]

/-- Singleton indexed lookup, including repeated physical IDs, is preserved
by an injective map on resident binders. No global owner freshness. -/
theorem positions_map (sim : Simulation g h f) (ok : Binders g env) (live : (n,.lam) ∈ g.nodes) :
    positions (env.map f) (f n) = positions env n := by
  simp only [positions,List.zipIdx_map,List.filterMap_map]
  apply filterMap_congr_on
  intro row member
  obtain ⟨x,i⟩ := row
  have hx : x ∈ env := List.fst_mem_of_mem_zipIdx member
  have same : f x = f n ↔ x = n := ⟨fun eq => sim.binders (ok x hx) live eq,congrArg f⟩
  change (if f x = f n then some i else none) = (if x = n then some i else none)
  simp only [same]

/-- Each actual unary crossing preserves every key stack. -/
theorem cross_move [DecidableEq K] (key : Nat → Tag → K) (reg : Regular g)
    (wire : g.HasWire x p) (cross : Across g p q) :
    rawMove g key x ctx = (.follow q,ctx) := by
  cases cross with
  | out live tag | back live tag =>
    rcases tag with rfl|rfl|rfl <;>
      simp only [rawMove,ReadbackSockets.mate_of_wire reg wire,
        ReadbackSockets.label_of_mem reg live,Option.map_some] <;> rfl

/-- Turn the real skeleton path into the existing keyed Skip relation. -/
theorem path_skip [DecidableEq K] (key : Nat → Tag → K) (reg : Regular g)
    (path : Path g x y) (ctx : FanContext.Context K) :
    ∃ n p, Skip (rawMove g key) n (x,ctx) (p,ctx) ∧ g.HasWire p y := by
  induction path with
  | wire w => exact ⟨0,_,.nil,w⟩
  | @hop x q r y w cross tail ih =>
    obtain ⟨n,p,skip,last⟩ := ih
    exact ⟨n+1,p,.next (q := (r,ctx)) (cross_move key reg w cross) skip,last⟩

private inductive Head where
  | stuck | binder | abstraction | application | negative (bit : Bool) | positive
private def head : Tag → Nat → Head
  | .lam,1 => .binder
  | .lam,0 => .abstraction
  | .app,2 => .application
  | .dupNeg,1 => .negative false
  | .dupNeg,2 => .negative true
  | .dupPos,0 => .positive
  | _,_ => .stuck
private def physical [DecidableEq K] (key : K) (t : Tag) (n : Nat) (ctx : FanContext.Context K) :
    Head → Readback.View × FanContext.Context K
  | .stuck => (.stuck,ctx)
  | .binder => (.binder n,ctx)
  | .abstraction => (.abstraction n,ctx)
  | .application => (.application (socket t n 0) (socket t n 1),ctx)
  | .negative b => (.follow (socket t n 0),FanContext.push key b ctx)
  | .positive => match ctx key with
    | [] => (.stuck,ctx)
    | b :: rest => (.follow (socket t n (if b then 2 else 1)),setStack ctx key rest)

private theorem layer [DecidableEq K] (key : Nat → Tag → K) (reg : Regular g)
    (live : (n,t) ∈ g.nodes) (keep : unary t = false) (wire : g.HasWire e (socket t n k)) :
    rawMove g key e ctx = physical (key n t) t n ctx (head (syntaxTag t) k) := by
  have mate := ReadbackSockets.mate_of_wire reg wire
  have label := ReadbackSockets.label_of_mem reg live
  cases t <;> try contradiction
  all_goals rcases k with _|_|_|k <;>
    simp only [rawMove,mate,label,Option.map_some,socket,syntaxSlot,syntaxTag,head,physical,
      NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify] <;> rfl

private def Carries (g h : Net Tag) (f : Nat → Nat) (x x' : Endpoint) : Prop :=
  ∀ {y y'}, DemandSkeletonRead.Paired g h f y y' → Path g x y → Path h x' y'

private theorem keep_kind (keep : unary t = false) (kind : syntaxTag t = syntaxTag u) : unary u = false := by
  cases t <;> cases u <;> first | rfl | contradiction
private theorem lam_head (eq : head (syntaxTag t) k = .binder ∨ head (syntaxTag t) k = .abstraction) : t = .lam := by
  rcases k with _|_|_|k <;> cases t <;> first | rfl | rcases eq with h|h <;> contradiction
private theorem neg_head (eq : head (syntaxTag t) k = .negative bit) : t = .dupNeg := by
  rcases k with _|_|_|k <;> cases t <;> first | rfl | contradiction
private theorem pos_head (eq : head (syntaxTag t) k = .positive) : t = .dupPos := by
  rcases k with _|_|_|k <;> cases t <;> first | rfl | contradiction

private theorem read_layer [DecidableEq K] {oldKey key : Nat → Tag → K}
    (rg : Regular g) (rh : Regular h) (sim : Simulation g h f) (keys : FanKeys g f oldKey key)
    (recurs : ∀ {env x x' ctx v}, Binders g env → DemandSkeletonRead.Paired g h f x x' →
      rawRead g oldKey fuel env ctx x = some v → ∃ k, rawRead h key k (env.map f) ctx x' = some v)
    (envOK : Binders g env) (carry : Carries g h f x x') (live : (n,t) ∈ g.nodes)
    (keep : unary t = false) (wire : g.HasWire x (socket t n k))
    (hit : rawRead g oldKey (fuel+1) env ctx x = some v) :
    ∃ k, rawRead h key k (env.map f) ctx x' = some v := by
  obtain ⟨u,new,kind⟩ := sim.node live keep
  have pair (k) := Paired.port (f := f) live new keep kind k
  obtain ⟨steps,e,corridor,last⟩ := path_skip key rh (carry (pair k) (.wire wire)) ctx
  have target := layer (ctx := ctx) key rh new (keep_kind keep kind) last
  rw [← kind] at target
  have source := layer (ctx := ctx) oldKey rg live keep wire
  suffices result : ∃ k, rawRead h key k (env.map f) ctx e = some v by
    obtain ⟨k,read⟩ := result
    exact ⟨k+steps,(corridor.add k (env.map f)).trans read⟩
  cases shape : head (syntaxTag t) k <;>
    simp only [rawRead,NativeBalancedFanRead.decode.eq_2,source,shape,physical] at hit <;>
    simp only [shape,physical] at target
  case stuck => contradiction
  case binder =>
    obtain rfl := lam_head (.inl shape)
    obtain rfl : u = .lam := by cases u <;> first | rfl | contradiction
    exact ⟨1,by simpa only [rawRead,NativeBalancedFanRead.decode.eq_2,target,positions_map sim envOK live] using hit⟩
  case abstraction =>
    obtain rfl := lam_head (.inr shape)
    obtain rfl : u = .lam := by cases u <;> first | rfl | contradiction
    obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp hit
    have under : Binders g (n :: env) := by
      intro i member
      rcases List.mem_cons.mp member with rfl|member
      · exact live
      · exact envOK i member
    obtain ⟨k,read⟩ := recurs under (pair 2) body
    exact ⟨k+1,by simpa only [rawRead,NativeBalancedFanRead.decode.eq_2,target,List.map_cons] using
      Option.map_eq_some_iff.mpr ⟨b,read,rfl⟩⟩
  case application =>
    obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨a,lf⟩ := recurs envOK (pair 0) left
    obtain ⟨b,rt⟩ := recurs envOK (pair 1) right
    exact ⟨max a b+1,by simp only [rawRead,NativeBalancedFanRead.decode.eq_2,target,
      NativeReadCorridorTransfer.mono lf (Nat.le_max_left a b),
      NativeReadCorridorTransfer.mono rt (Nat.le_max_right a b),Option.bind_some,Option.map_some]⟩
  case negative bit =>
    obtain rfl := neg_head shape
    obtain rfl : u = .dupNeg := by cases u <;> first | rfl | contradiction
    have same := keys n .dupNeg live (.inr rfl)
    rw [← same] at target
    obtain ⟨k,read⟩ := recurs envOK (pair 0) hit
    exact ⟨k+1,by simpa only [rawRead,NativeBalancedFanRead.decode.eq_2,target] using read⟩
  case positive =>
    obtain rfl := pos_head shape
    obtain rfl : u = .dupPos := by cases u <;> first | rfl | contradiction
    have same := keys n .dupPos live (.inl rfl)
    rw [← same] at target
    cases stack : ctx (oldKey n .dupPos) with
    | nil => simp [stack] at hit
    | cons bit rest =>
      simp only [stack] at hit target
      obtain ⟨k,read⟩ := recurs envOK (pair (if bit then 2 else 1)) hit
      exact ⟨k+1,by simpa only [rawRead,NativeBalancedFanRead.decode.eq_2,target] using read⟩

private theorem transport [DecidableEq K] {oldKey key : Nat → Tag → K}
    (rg : Regular g) (rh : Regular h) (sim : Simulation g h f) (keys : FanKeys g f oldKey key)
    (envOK : Binders g env) (carry : Carries g h f x x')
    (hit : rawRead g oldKey fuel env ctx x = some v) :
    ∃ k, rawRead h key k (env.map f) ctx x' = some v := by
  induction fuel generalizing env ctx x x' v with
  | zero => contradiction
  | succ fuel ih =>
    have stuck (layer : rawMove g oldKey x ctx = (.stuck,ctx)) : False := by
      simp only [rawRead,NativeBalancedFanRead.decode.eq_2,layer] at hit
      contradiction
    cases mate : Readback.mate g x with
    | none => exact (stuck (by simp [rawMove,mate])).elim
    | some p => cases p with
      | pin => exact (stuck (by simp [rawMove,mate])).elim
      | port n j =>
        have wire := PassiveReadNormal.mate_wire mate
        cases label : Readback.label g n with
        | none => exact (stuck (by simp [rawMove,mate,label,NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify])).elim
        | some t =>
          have live := PassiveReadNormal.label_live label
          cases keep : unary t with
          | false =>
            have w : g.HasWire x (socket t n (syntaxSlot t j)) := by
              simpa only [socket,DemandSkeletonRead.syntaxSlot_involutive] using wire
            exact read_layer rg rh sim keys (fun env pair => ih env (sim.paths pair)) envOK carry live keep w hit
          | true =>
            have tag : DemandWirePaths.Unary t := by cases t <;> simp_all [unary,DemandWirePaths.Unary]
            have cross {q} (a : Across g (.port n j) q) : ∃ k, rawRead h key k (env.map f) ctx x' = some v := by
              apply ih envOK (fun pair path => carry pair (.hop wire a path))
              simpa only [rawRead,NativeBalancedFanRead.decode.eq_2,cross_move (ctx := ctx) oldKey rg wire a] using hit
            rcases j with _|_|j
            · exact cross (.out live tag)
            · exact cross (.back live tag)
            · have bound := FanNativeWires.slot_of_wire rg live wire.symm
              rcases tag with rfl|rfl|rfl <;> simp [Tag.aux] at bound

/-- Real syntax-skeleton simulation plus actual fan-key agreement transports
finite keyed reads, including changed binder IDs and APP/LAPP slots. -/
theorem readsAt_transport [DecidableEq K] {oldKey key : Nat → Tag → K}
    (rg : Regular g) (rh : Regular h) (sim : Simulation g h f) (keys : FanKeys g f oldKey key)
    (envOK : Binders g env) (pair : DemandSkeletonRead.Paired g h f x x')
    (hit : rawRead g oldKey fuel env ctx x = some v) :
    ∃ k, rawRead h key k (env.map f) ctx x' = some v :=
  transport rg rh sim keys envOK (sim.paths pair) hit

theorem root_transport [DecidableEq K] {oldKey key : Nat → Tag → K}
    (rg : Regular g) (rh : Regular h) (sim : Simulation g h f) (keys : FanKeys g f oldKey key)
    (hit : rawRead g oldKey fuel [] ctx (.pin 0) = some v) :
    ∃ k, rawRead h key k [] ctx (.pin 0) = some v :=
  readsAt_transport rg rh sim keys (by simp [Binders]) (.pin 0) hit

open NativeKeyedCursorInverse (Child Cursor)

/-- A finite actual reader route ending just before inspection of a
non-unary physical socket. This does not require a successful full read,
nor that an application at the cut is already eager. -/
inductive SocketVisit [DecidableEq K] (g : Net Tag) (key : Nat → Tag → K) :
    Cursor K → List Branch → List Nat → Endpoint → FanContext.Context K → Prop
  | here (live : (n,t) ∈ g.nodes) (keep : unary t = false) (wire : g.HasWire e (socket t n k)) :
      SocketVisit g key (e,ctx) [] [] (socket t n k) ctx
  | step (mv : rawMove g key cur.1 cur.2 = (v,next)) (child : Child v e p frames)
      (tail : SocketVisit g key (e,next) q later target out) :
      SocketVisit g key cur (p++q) (frames++later) target out

theorem SocketVisit.paired_self [DecidableEq K] {key : Nat → Tag → K}
    (visit : SocketVisit g key cur p frames dest out) :
    DemandSkeletonRead.Paired g g id dest dest := by
  induction visit with
  | here live keep wire => exact .port live live keep rfl _
  | step _ _ _ ih => exact ih

private theorem SocketVisit.prepend [DecidableEq K] {key : Nat → Tag → K}
    (skip : Skip (rawMove g key) n cur mid)
    (last : SocketVisit g key mid p frames target out) :
    SocketVisit g key cur p frames target out := by
  induction skip with
  | nil => exact last
  | next mv _ ih =>
    simpa only [Prod.eta] using (SocketVisit.step mv Child.follow (ih last))

private theorem visit_layer [DecidableEq K] {oldKey key : Nat → Tag → K}
    (rg : Regular g) (rh : Regular h) (sim : Simulation g h f) (keys : FanKeys g f oldKey key)
    (rec : ∀ {y}, DemandSkeletonRead.Paired g h f c y →
      ∃ dest, DemandSkeletonRead.Paired g h f target dest ∧ SocketVisit h key (y,next) q (later.map f) dest out)
    (carry : Carries g h f e e') (live : (n,t) ∈ g.nodes)
    (keep : unary t = false) (wire : g.HasWire e (socket t n k))
    (mv : rawMove g oldKey e ctx = (v,next)) (child : Child v c p frames) :
    ∃ dest, DemandSkeletonRead.Paired g h f target dest ∧
      SocketVisit h key (e',ctx) (p++q) ((frames++later).map f) dest out := by
  obtain ⟨u,new,kind⟩ := sim.node live keep
  have pair (k) := Paired.port (f := f) live new keep kind k
  obtain ⟨_,entry,corridor,last⟩ := path_skip key rh (carry (pair k) (.wire wire)) ctx
  have newMove := layer (ctx := ctx) key rh new (keep_kind keep kind) last
  rw [← kind] at newMove
  have oldMove := layer (ctx := ctx) oldKey rg live keep wire
  rw [oldMove] at mv
  cases shape : head (syntaxTag t) k <;>
    simp only [shape,physical] at mv newMove
  case stuck =>
    cases mv
    cases child
  case binder =>
    cases mv
    cases child
  case abstraction =>
    obtain rfl := lam_head (.inr shape)
    obtain rfl : u = .lam := by cases u <;> first | rfl | contradiction
    cases mv
    cases child
    obtain ⟨dest,observed,tail⟩ := rec (pair 2)
    exact ⟨dest,observed,(SocketVisit.step newMove Child.body tail).prepend corridor⟩
  case application =>
    cases mv
    cases child with
    | fn =>
      obtain ⟨dest,observed,tail⟩ := rec (pair 0)
      exact ⟨dest,observed,(SocketVisit.step newMove Child.fn tail).prepend corridor⟩
    | arg =>
      obtain ⟨dest,observed,tail⟩ := rec (pair 1)
      exact ⟨dest,observed,(SocketVisit.step newMove Child.arg tail).prepend corridor⟩
  case negative bit =>
    obtain rfl := neg_head shape
    obtain rfl : u = .dupNeg := by cases u <;> first | rfl | contradiction
    rw [← keys n .dupNeg live (.inr rfl)] at newMove
    cases mv
    cases child
    obtain ⟨dest,observed,tail⟩ := rec (pair 0)
    exact ⟨dest,observed,(SocketVisit.step newMove Child.follow tail).prepend corridor⟩
  case positive =>
    obtain rfl := pos_head shape
    obtain rfl : u = .dupPos := by cases u <;> first | rfl | contradiction
    rw [← keys n .dupPos live (.inl rfl)] at newMove
    cases stack : ctx (oldKey n .dupPos) with
    | nil =>
      rw [stack] at mv
      cases mv
      cases child
    | cons bit rest =>
      rw [stack] at mv newMove
      cases mv
      cases child
      obtain ⟨dest,observed,tail⟩ := rec (pair (if bit then 2 else 1))
      exact ⟨dest,observed,(SocketVisit.step newMove Child.follow tail).prepend corridor⟩

private theorem visit_transport_aux [DecidableEq K] {oldKey key : Nat → Tag → K}
    (rg : Regular g) (rh : Regular h) (sim : Simulation g h f) (keys : FanKeys g f oldKey key)
    (visit : SocketVisit g oldKey cur p frames target out) (carry : Carries g h f cur.1 e') :
    ∃ dest, DemandSkeletonRead.Paired g h f target dest ∧ SocketVisit h key (e',cur.2) p (frames.map f) dest out := by
  induction visit generalizing e' with
  | @here n t e k ctx live keep wire =>
    obtain ⟨u,new,kind⟩ := sim.node live keep
    have pair := Paired.port (f := f) live new keep kind k
    obtain ⟨_,entry,corridor,last⟩ := path_skip key rh (carry pair (.wire wire)) _
    exact ⟨_,pair,(SocketVisit.here new (keep_kind keep kind) last).prepend corridor⟩
  | @step cur v next c p frames q later target out mv child rest ih =>
    have noChild (stuck : rawMove g oldKey cur.1 cur.2 = (.stuck,cur.2)) : False := by
      rw [stuck] at mv
      cases mv
      cases child
    cases mate : Readback.mate g cur.1 with
    | none => exact (noChild (by simp [rawMove,mate])).elim
    | some dest => cases dest with
      | pin => exact (noChild (by simp [rawMove,mate])).elim
      | port n k =>
        have wire := PassiveReadNormal.mate_wire mate
        cases label : Readback.label g n with
        | none => exact (noChild (by simp [rawMove,mate,label,NativeBalancedFanRead.action,NativeOrdinaryComponentRead.classify])).elim
        | some t =>
          have live := PassiveReadNormal.label_live label
          cases keep : unary t with
          | false =>
            have w : g.HasWire cur.1 (socket t n (syntaxSlot t k)) := by
              simpa only [socket,DemandSkeletonRead.syntaxSlot_involutive] using wire
            exact visit_layer rg rh sim keys (fun pair => ih (sim.paths pair)) carry live keep w mv child
          | true =>
            have tag : DemandWirePaths.Unary t := by cases t <;> simp_all [unary,DemandWirePaths.Unary]
            have cross {d} (a : Across g (.port n k) d) :
                ∃ dest, DemandSkeletonRead.Paired g h f target dest ∧
                  SocketVisit h key (e',cur.2) (p++q) ((frames++later).map f) dest out := by
              rw [cross_move (ctx := cur.2) oldKey rg wire a] at mv
              cases mv
              cases child
              exact ih (fun pair path => carry pair (.hop wire a path))
            rcases k with _|_|k
            · exact cross (.out live tag)
            · exact cross (.back live tag)
            · have bound := FanNativeWires.slot_of_wire rg live wire.symm
              rcases tag with rfl|rfl|rfl <;> simp [Tag.aux] at bound

/-- Transport a specific physical cut through its logical socket, keeping
the syntax address and full keyed context, and renaming only opened
physical lambda owners. -/
theorem socketVisit_transport [DecidableEq K] {oldKey key : Nat → Tag → K}
    (rg : Regular g) (rh : Regular h) (sim : Simulation g h f) (keys : FanKeys g f oldKey key)
    (pair : DemandSkeletonRead.Paired g h f e e') (visit : SocketVisit g oldKey (e,ctx) p frames target out) :
    ∃ dest, DemandSkeletonRead.Paired g h f target dest ∧ SocketVisit h key (e',ctx) p (frames.map f) dest out :=
  visit_transport_aux rg rh sim keys visit (sim.paths pair)

end S8S10.PortOrigin.NativeKeyedSkeletonTransport
