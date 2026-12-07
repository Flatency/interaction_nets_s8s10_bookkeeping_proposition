import S8S10.DemandWirePaths
import S8S10.AffineAdminPatch

namespace S8S10.DemandSkeletonRead

open AffineAdminPatch (syntaxTag syntaxSlot unary)
open DemandWirePaths (Path Across)
open DemandTransparentRead (readAt ReadsAt)
open FanNativeWires (Regular)

/-- Physical port realizing the indicated canonical syntax slot. -/
def socket (t : Tag) (n logical : Nat) : Endpoint := .port n (syntaxSlot t logical)

theorem syntaxSlot_involutive (t : Tag) (k : Nat) : syntaxSlot t (syntaxSlot t k) = k := by
  rcases k with _|_|_|k <;> cases t <;> rfl

/-- Corresponding endpoints have the same logical slot, including when
    a suspended application is replaced by an ordinary application. -/
inductive Paired (g h : Net Tag) (f : Nat → Nat) : Endpoint → Endpoint → Prop where
  | pin (k) : Paired g h f (.pin k) (.pin k)
  | port {n t u} (old : (n,t) ∈ g.nodes) (new : (f n,u) ∈ h.nodes)
      (keep : unary t = false) (kind : syntaxTag t = syntaxTag u) (k : Nat) :
      Paired g h f (socket t n k) (socket u (f n) k)

/-- Recover the logical slot at a known resident socket. Regularity rules
out assigning two different retained tags to its physical owner. -/
theorem Paired.from_socket (reg : Regular g) (live : (n,t) ∈ g.nodes)
    (pair : Paired g h f (socket t n k) d) :
    ∃ u, (f n,u) ∈ h.nodes ∧ syntaxTag t = syntaxTag u ∧ d = socket u (f n) k := by
  generalize given : socket t n k = start at pair
  cases pair with
  | pin p => cases given
  | @port m a u old next keep kind slot =>
    obtain ⟨owner,physical⟩ := Endpoint.port.inj given
    subst m
    have tags := Option.some.inj ((ReadbackSockets.label_of_mem reg live).symm.trans
      (ReadbackSockets.label_of_mem reg old))
    subst a
    have logical := congrArg (syntaxSlot t) physical
    rw [syntaxSlot_involutive,syntaxSlot_involutive] at logical
    subst slot
    exact ⟨u,next,kind,rfl⟩

/-- A sequence of relative owner maps composes on actual paired
sockets; no global injection or source ID inventory is required. -/
theorem Paired.compose (reg : Regular h) (first : Paired g h f a b) (last : Paired h j m b c) :
    Paired g j (m ∘ f) a c := by
  cases first with
  | pin p =>
    cases last with
    | pin => exact .pin p
  | @port n t u old mid keep kind slot =>
    obtain ⟨v,new,kind',rfl⟩ := last.from_socket reg mid
    exact .port old new keep (kind.trans kind') slot

structure Simulation (g h : Net Tag) (f : Nat → Nat) : Prop where
  node : ∀ {n t}, (n,t) ∈ g.nodes → unary t = false →
    ∃ u, (f n,u) ∈ h.nodes ∧ syntaxTag t = syntaxTag u
  binders : ∀ {i j}, (i,.lam) ∈ g.nodes → (j,.lam) ∈ g.nodes → f i = f j → i = j
  paths : ∀ {x x' y y'}, Paired g h f x x' → Paired g h f y y' → Path g x y → Path h x' y'

private inductive Head where
  | stuck | binder | abstraction | application | fan

private def head (canonical : Tag) (logical : Nat) : Head :=
  match canonical, logical with
  | .lam, 1 => .binder
  | .lam, 0 => .abstraction
  | .app, 2 => .application
  | .dupNeg, 1 | .dupNeg, 2 => .fan
  | _, _ => .stuck

private def physical (t : Tag) (n : Nat) : Head → Readback.View
  | .stuck => .stuck
  | .binder => .binder n
  | .abstraction => .abstraction n
  | .application => .application (socket t n 0) (socket t n 1)
  | .fan => .follow (socket t n 0)

private theorem ordinary_view (reg : Regular g) (live : (n,t) ∈ g.nodes) (keep : unary t = false)
    (w : g.HasWire s (socket t n k)) :
    DemandTransparentRead.view g s = physical t n (head (syntaxTag t) k) := by
  have mate := ReadbackSockets.mate_of_wire reg w
  have label := ReadbackSockets.label_of_mem reg live
  cases t <;> try contradiction
  all_goals rcases k with _|_|_|k <;>
    simp only [DemandTransparentRead.view,Readback.view,mate,socket,syntaxSlot,label] <;> rfl

private def Binders (g : Net Tag) (env : List Nat) := ∀ i ∈ env, (i,Tag.lam) ∈ g.nodes

private theorem idx_map (sim : Simulation g h f) (ok : Binders g env) (live : (n,.lam) ∈ g.nodes) :
    (env.map f).idxOf? (f n) = env.idxOf? n := by
  induction env with
  | nil => rfl
  | cons x xs ih =>
    have rest : Binders g xs := fun i m => ok i (.tail _ m)
    by_cases eq : x = n
    · simp [eq,List.idxOf?_cons]
    · have ne : f x ≠ f n := fun same => eq (sim.binders (ok _ (.head _)) live same)
      simp [List.idxOf?_cons,eq,ne,ih rest]

private def Carries (g h : Net Tag) (f : Nat → Nat) (x x' : Endpoint) :=
  ∀ {y y'}, Paired g h f y y' → Path g x y → Path h x' y'

private theorem unary_cases {t : Tag} (d : unary t = true) : DemandWirePaths.Unary t := by
  cases t <;> simp_all [unary,DemandWirePaths.Unary]

private theorem keep_of_kind {t u : Tag} (keep : unary t = false) (kind : syntaxTag t = syntaxTag u) :
    unary u = false := by
  cases t <;> cases u <;> first | rfl | contradiction

private theorem head_lam {t : Tag} (k : Nat)
    (isLam : head (syntaxTag t) k = .binder ∨ head (syntaxTag t) k = .abstraction) : t = .lam := by
  rcases k with _|_|_|k <;> cases t <;> first | rfl | rcases isLam with h|h <;> contradiction

private theorem joined (reg : Regular h) (live : (j,u) ∈ h.nodes) (ku : unary u = false)
    (path : Path h x' (socket u j k)) :
    ∃ s, DemandTransparentRead.view h s = physical u j (head (syntaxTag u) k) ∧
      ∀ env v, ReadsAt h env x' v ↔ ReadsAt h env s v := by
  obtain ⟨s,w,transport⟩ := path.last_wire reg
  exact ⟨s,ordinary_view reg live ku w,transport⟩

private theorem read_ordinary (rg : Regular g) (rh : Regular h) (sim : Simulation g h f)
    (recurs : ∀ {env x x' v}, Binders g env → Paired g h f x x' →
      readAt g fuel env x = some v → ReadsAt h (env.map f) x' v)
    (envOK : Binders g env) (carry : Carries g h f x x') (live : (n,t) ∈ g.nodes)
    (keep : unary t = false) (wire : g.HasWire x (socket t n k))
    (hit : readAt g (fuel+1) env x = some v) : ReadsAt h (env.map f) x' v := by
  obtain ⟨u,new,kind⟩ := sim.node live keep
  have pair (j) := Paired.port (f := f) live new keep kind j
  obtain ⟨s,target,rest⟩ := joined rh new (keep_of_kind keep kind) (carry (pair k) (.wire wire))
  rw [← kind] at target
  have source := ordinary_view rg live keep wire
  apply (rest _ _).mpr
  cases shape : head (syntaxTag t) k <;>
    simp only [readAt,source,shape,physical] at hit <;>
    simp only [shape,physical] at target
  case stuck => contradiction
  case binder =>
    have lam : t = .lam := head_lam k (.inl shape)
    have eq := congrArg (Option.map Term.var) (idx_map sim envOK (lam ▸ live))
    simp only [List.idxOf?_eq_map_finIdxOf?_val,Option.map_map,Function.comp_def] at eq
    exact ⟨1,by simpa only [readAt,target] using eq.trans hit⟩
  case abstraction =>
    obtain rfl : t = .lam := head_lam k (.inr shape)
    have targetLam : u = .lam := by cases u <;> first | rfl | contradiction
    subst u
    obtain ⟨b,body,rfl⟩ := Option.map_eq_some_iff.mp hit
    have under : Binders g (n::env) := by
      intro i m
      rcases List.mem_cons.mp m with rfl|m
      · exact live
      · exact envOK _ m
    obtain ⟨d,body'⟩ := recurs under (pair 2) body
    exact ⟨d+1,by simpa only [readAt,target] using Option.map_eq_some_iff.mpr ⟨b,body',rfl⟩⟩
  case application =>
    obtain ⟨fn,funHit,args⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨arg,argHit,rfl⟩ := Option.map_eq_some_iff.mp args
    obtain ⟨a,fn'⟩ := recurs envOK (pair 0) funHit
    obtain ⟨b,arg'⟩ := recurs envOK (pair 1) argHit
    exact ⟨max a b + 1,by simp [readAt,target,
      DemandTransparentRead.readAt_mono fn' (Nat.le_max_left a b),
      DemandTransparentRead.readAt_mono arg' (Nat.le_max_right a b)]⟩
  case fan =>
    obtain ⟨d,tail⟩ := recurs envOK (pair 0) hit
    exact ⟨d+1,by simpa only [readAt,target] using tail⟩

private theorem transport (rg : Regular g) (rh : Regular h) (sim : Simulation g h f)
    (envOK : Binders g env) (carry : Carries g h f x x')
    (hit : readAt g fuel env x = some v) : ReadsAt h (env.map f) x' v := by
  induction fuel generalizing env x x' v with
  | zero => contradiction
  | succ fuel ih =>
    have stuck (hv : DemandTransparentRead.view g x = .stuck) : False := by
      simp [readAt,hv] at hit
    cases w : Readback.mate g x with
    | none => exact False.elim (stuck (by simp [DemandTransparentRead.view,Readback.view,w]))
    | some p =>
      have wire := PassiveReadNormal.mate_wire w
      cases p with
      | pin => exact False.elim (stuck (by simp [DemandTransparentRead.view,Readback.view,w]))
      | port n j =>
        cases l : Readback.label g n with
        | none =>
          exact False.elim (stuck (by rcases j with _|_|j <;>
            simp only [DemandTransparentRead.view,Readback.view,w,l] <;> rfl))
        | some t =>
          have live := PassiveReadNormal.label_live l
          cases d : unary t with
          | false =>
            have physicalWire : g.HasWire x (socket t n (syntaxSlot t j)) := by
              simpa only [socket,syntaxSlot_involutive] using wire
            exact read_ordinary rg rh sim (fun env pair => ih env (sim.paths pair)) envOK carry live d physicalWire hit
          | true =>
            have cross {q} (a : Across g (.port n j) q) : ReadsAt h (env.map f) x' v := by
              apply ih envOK (fun pair path => carry pair (.hop wire a path))
              simpa only [readAt,DemandWirePaths.view_of_hop rg wire a] using hit
            rcases j with _|_|j
            · exact cross (.out live (unary_cases d))
            · exact cross (.back live (unary_cases d))
            · have bound := FanNativeWires.slot_of_wire rg live wire.symm
              rcases unary_cases d with rfl|rfl|rfl <;> simp [Tag.aux] at bound

/-- Transfer a successful local read and its entire lexical environment. -/
theorem readsAt_transport (rg : Regular g) (rh : Regular h) (sim : Simulation g h f)
    (envOK : ∀ n ∈ env, (n,.lam) ∈ g.nodes) (pair : Paired g h f x x')
    (read : ReadsAt g env x v) : ReadsAt h (env.map f) x' v := by
  obtain ⟨fuel,hit⟩ := read
  exact transport rg rh sim envOK (sim.paths pair) hit

/-- A simulation of live syntax cells and their projected wires preserves
    every successful root read, allowing the two traversals different fuel. -/
theorem root_transport (rg : Regular g) (rh : Regular h) (sim : Simulation g h f)
    (input : DemandTransparentRead.ReadsRoot g v) : DemandTransparentRead.ReadsRoot h v := by
  exact readsAt_transport rg rh sim (env := []) (by simp) (.pin 0) input

theorem root_iff (rg : Regular g) (rh : Regular h)
    (forward : Simulation g h f) (backward : Simulation h g inv) :
    DemandTransparentRead.ReadsRoot g v ↔ DemandTransparentRead.ReadsRoot h v :=
  ⟨root_transport rg rh forward, root_transport rh rg backward⟩

end S8S10.DemandSkeletonRead
