import S8S10.Translation
import S8S10.Isomorphism

namespace S8S10
namespace Readback

private def unique? : List α → Option α
  | [a] => some a
  | _ => none

/-- Follow the wire at a sink independently of its stored orientation. Ambiguous
incidence and absent wires fail; the observer never chooses among multiple mates. -/
def mate (g : Net Tag) (sink : Endpoint) : Option Endpoint :=
  unique? (g.wires.filterMap fun (a,b) =>
    if a = sink then some b else if b = sink then some a else none)

def label (g : Net Tag) (node : Nat) : Option Tag :=
  unique? (g.nodes.filterMap fun (id,tag) => if id = node then some tag else none)

inductive View where
  | stuck
  | binder (node : Nat)
  | abstraction (node : Nat)
  | application (fn arg : Endpoint)
  | follow (source : Endpoint)

private def classify (tag : Option Tag) (n slot : Nat) : View :=
    match tag, slot with
    | some .lam, 1 => .binder n
    | some .lam, 0 => .abstraction n
    | some .app, 2 => .application (.port n 0) (.port n 1)
    | some .lapp, 0 => .application (.port n 2) (.port n 1)
    | some .dupNeg, 1 | some .dupNeg, 2 => .follow (.port n 0)
    | _, _ => .stuck

def view (g : Net Tag) (sink : Endpoint) : View :=
  match mate g sink with
  | some (.port n slot) => classify (label g n) n slot
  | _ => .stuck

/-- Syntax-directed root readback, with fuel bounding traversal depth, including
negative-fan hops. The environment contains actual lambda node IDs, nearest first.
A binder outside this stack, an unfinished demand, or exhausted fuel yields none. -/
def readAt (g : Net Tag) : Nat → List Nat → Endpoint → Option Term
  | 0, _, _ => none
  | k+1, env, sink =>
    match view g sink with
    | .stuck => none
    | .binder n => (env.finIdxOf? n).map (fun i => .var i.val)
    | .abstraction n => (readAt g k (n :: env) (.port n 2)).map .lam
    | .application fn arg =>
      (readAt g k env fn).bind fun f => (readAt g k env arg).map (.app f)
    | .follow source => readAt g k env source

theorem readAt_mono {g : Net Tag} (h : readAt g n env sink = some t) (le : n ≤ m) :
    readAt g m env sink = some t := by
  induction n generalizing m env sink t with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have smaller := Nat.le_of_succ_le_succ le
    cases hv : view g sink <;> simp only [readAt, hv] at h ⊢
    case stuck => contradiction
    case binder => exact h
    case abstraction =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨_, ih hb smaller, rfl⟩
    case application =>
      obtain ⟨f, hf, harg⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp harg
      exact Option.bind_eq_some_iff.mpr
        ⟨_, ih hf smaller, Option.map_eq_some_iff.mpr ⟨_, ih ha smaller, rfl⟩⟩
    case follow => exact ih h smaller

theorem readAt_scoped {g : Net Tag} (h : readAt g n env sink = some t) :
    t.Scoped env.length := by
  induction n generalizing env sink t with
  | zero => contradiction
  | succ n ih =>
    cases hv : view g sink <;> simp only [readAt, hv] at h
    case stuck => contradiction
    case binder =>
      obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact i.isLt
    case abstraction nId =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih (env := nId :: env) hb
    case application =>
      obtain ⟨f, hf, harg⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp harg
      exact ⟨ih hf, ih ha⟩
    case follow => exact ih h

end Readback

/-- Observation at the sole external output pin. Disconnected components are
unobserved. Global terminality and source β-normality are separate predicates. -/
def ReadsRoot (g : Net Tag) (t : Term) : Prop :=
  ∃ fuel, Readback.readAt g fuel [] (.pin 0) = some t

theorem ReadsRoot.unique (a : ReadsRoot g t) (b : ReadsRoot g u) : t = u := by
  obtain ⟨n, hn⟩ := a
  obtain ⟨m, hm⟩ := b
  have h₁ := Readback.readAt_mono hn (Nat.le_max_left n m)
  have h₂ := Readback.readAt_mono hm (Nat.le_max_right n m)
  exact Option.some.inj (h₁.symm.trans h₂)

theorem ReadsRoot.closed (h : ReadsRoot g t) : t.Closed := by
  obtain ⟨_, hd⟩ := h
  exact Readback.readAt_scoped hd

namespace Readback

private theorem unique_single (xs : List α) (a : α) : unique? xs = some a ↔ xs = [a] := by
  cases xs with
  | nil => simp [unique?]
  | cons b bs => cases bs <;> simp [unique?]

theorem unique_perm {xs ys : List α} (h : xs.Perm ys) : unique? xs = unique? ys := by
  apply Option.ext
  intro a
  rw [unique_single, unique_single]
  exact ⟨fun e => (e ▸ h).symm.eq_singleton, fun e => (e ▸ h).eq_singleton⟩

private theorem unique_map (f : α → β) (xs : List α) :
    unique? (xs.map f) = (unique? xs).map f := by
  cases xs with
  | nil => rfl
  | cons b bs => cases bs <;> rfl

def View.rename (f : Nat → Nat) : View → View
  | .stuck => .stuck
  | .binder n => .binder (f n)
  | .abstraction n => .abstraction (f n)
  | .application a b => .application (renameEndpoint f a) (renameEndpoint f b)
  | .follow a => .follow (renameEndpoint f a)

private theorem classify_rename (f : Nat → Nat) (tag : Option Tag) (n slot : Nat) :
    classify tag (f n) slot = (classify tag n slot).rename f := by
  cases tag with
  | none => rfl
  | some tag =>
    cases slot with
    | zero => cases tag <;> rfl
    | succ s => cases s with
      | zero => cases tag <;> rfl
      | succ s => cases s <;> cases tag <;> rfl

theorem view_transport {g h : Net Tag} {f : Nat → Nat}
    (wire : ∀ e, mate h (renameEndpoint f e) = (mate g e).map (renameEndpoint f))
    (tag : ∀ i, label h (f i) = label g i) (e : Endpoint) :
    view h (renameEndpoint f e) = (view g e).rename f := by
  unfold view
  rw [wire]
  cases mate g e with
  | none => rfl
  | some p => cases p with
    | pin i => rfl
    | port i slot =>
      exact (congrArg (fun x => classify x (f i) slot) (tag i)).trans (classify_rename ..)

theorem idx_rename {f : Nat → Nat} (inj : ∀ {x y}, f x = f y → x = y)
    (env : List Nat) (n : Nat) : (env.map f).idxOf? (f n) = env.idxOf? n := by
  induction env with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x = n
    · simp [eq, List.idxOf?_cons]
    · have ne : f x ≠ f n := fun h => eq (inj h)
      simp [List.idxOf?_cons, eq, ne, ih]

private theorem transport {g h : Net Tag} {f : Nat → Nat} (inj : ∀ {x y}, f x = f y → x = y)
    (wire : ∀ e, mate h (renameEndpoint f e) = (mate g e).map (renameEndpoint f))
    (tag : ∀ i, label h (f i) = label g i) (k : Nat) (env : List Nat) (e : Endpoint) :
    readAt h k (env.map f) (renameEndpoint f e) = readAt g k env e := by
  induction k generalizing env e with
  | zero => rfl
  | succ k ih =>
    simp only [readAt, view_transport wire tag]
    cases view g e with
    | stuck => rfl
    | binder n =>
      have eq := congrArg (Option.map Term.var) (idx_rename inj env n)
      simpa only [List.idxOf?_eq_map_finIdxOf?_val, Option.map_map, Function.comp_def] using eq
    | abstraction n => exact congrArg (Option.map Term.lam) (ih (n :: env) (.port n 2))
    | application a b => simp only [View.rename, ih]
    | follow a => exact ih env a

private theorem rename_inj {f : Nat → Nat} (inj : ∀ {x y}, f x = f y → x = y)
    {x y : Endpoint} (eq : renameEndpoint f x = renameEndpoint f y) : x = y := by
  cases x <;> cases y <;> simp_all [renameEndpoint]
  exact inj eq.1

theorem mate_rename (g : Net Tag) {f : Nat → Nat} (inj : ∀ {x y}, f x = f y → x = y)
    (e : Endpoint) : mate (g.renameNodes f) (renameEndpoint f e) =
      (mate g e).map (renameEndpoint f) := by
  simp only [mate, Net.renameNodes, ← unique_map, List.filterMap_map, List.map_filterMap]
  apply congrArg unique?
  apply congrArg (fun p => g.wires.filterMap p)
  funext w
  rcases w with ⟨a,b⟩
  have eqv (x : Endpoint) : renameEndpoint f x = renameEndpoint f e ↔ x = e :=
    ⟨rename_inj inj, congrArg _⟩
  by_cases ha : a = e <;> by_cases hb : b = e <;> simp [eqv, ha, hb]

theorem label_rename (g : Net Tag) {f : Nat → Nat} (inj : ∀ {x y}, f x = f y → x = y)
    (i : Nat) : label (g.renameNodes f) (f i) = label g i := by
  simp only [label, Net.renameNodes, List.filterMap_map]
  apply congrArg unique?
  apply congrArg (fun p => g.nodes.filterMap p)
  funext ⟨j,t⟩
  have eqv : f j = f i ↔ j = i := ⟨inj, congrArg f⟩
  simp [eqv]

private theorem id_transport {g h : Net Tag} (wire : ∀ e, mate h e = mate g e)
    (tag : ∀ i, label h i = label g i) (k : Nat) :
    readAt h k [] (.pin 0) = readAt g k [] (.pin 0) := by
  have hid (e : Endpoint) : renameEndpoint id e = e := by cases e <;> rfl
  apply transport (f := id) (fun h => h) (tag := tag) (env := []) (e := .pin 0)
  intro e
  simpa [show renameEndpoint id = id from funext hid] using wire e

theorem readAt_presentation {g h : Net Tag} (p : Presentation g h) (k : Nat) :
    readAt g k [] (.pin 0) = readAt h k [] (.pin 0) := by
  symm
  cases p with
  | rename f inv l _ =>
    have inj {x y} (e : f x = f y) : x = y := by simpa [l] using congrArg inv e
    exact transport inj (mate_rename g inj) (label_rename g inj) k [] (.pin 0)
  | order nodes wires =>
    exact id_transport (fun _ => unique_perm (wires.symm.filterMap _))
      (fun _ => unique_perm (nodes.symm.filterMap _)) k
  | flip x y rest eq =>
    apply id_transport (g := g) (h := ⟨g.nodes,(y,x)::rest⟩) _ (fun _ => rfl) k
    intro e
    by_cases hx : x = e <;> by_cases hy : y = e <;> simp_all [mate]

/-- Before evaluation, pin 0 is joined to the auxiliary port of the
    initial demand. Read its argument from that demand's principal. -/
def readInput (g : Net Tag) (fuel : Nat) : Option Term := do
  let some (.port id 1) := mate g (.pin 0) | none
  guard (label g id == some .nfrcNeg)
  readAt g fuel [] (.port id 0)

private theorem readInput_transport {g h : Net Tag} {f : Nat → Nat}
    (inj : ∀ {x y}, f x = f y → x = y)
    (wire : ∀ e, mate h (renameEndpoint f e) = (mate g e).map (renameEndpoint f))
    (tag : ∀ i, label h (f i) = label g i) (k : Nat) : readInput h k = readInput g k := by
  have root := wire (.pin 0)
  change mate h (.pin 0) = _ at root
  unfold readInput
  rw [root]
  cases mate g (.pin 0) with
  | none => rfl
  | some e =>
    cases e with
    | pin => rfl
    | port n slot =>
      cases slot with
      | zero => rfl
      | succ j =>
        cases j with
        | succ => rfl
        | zero =>
          have body := transport inj wire tag k [] (.port n 0)
          simpa [renameEndpoint,tag] using congrArg
            (fun r => (guard (label g n == some .nfrcNeg) : Option Unit) >>= fun _ => r) body

theorem readInput_presentation {g h : Net Tag} (p : Presentation g h) (k : Nat) :
    readInput g k = readInput h k := by
  symm
  cases p with
  | rename f inv left _ =>
    have inj {x y} (eq : f x = f y) : x = y := by simpa [left] using congrArg inv eq
    exact readInput_transport inj (mate_rename g inj) (label_rename g inj) k
  | order ns ws =>
    apply readInput_transport (f := id) (fun h => h) _ (fun _ => unique_perm (ns.symm.filterMap _))
    intro e
    have hid : renameEndpoint id = id := funext fun x => by cases x <;> rfl
    simpa only [hid,id_eq,Option.map_id] using unique_perm (ws.symm.filterMap _)
  | flip x y rest hw =>
    apply readInput_transport (g := g) (h := ⟨g.nodes,(y,x)::rest⟩) (f := id)
      (fun h => h) _ (fun _ => rfl)
    intro e
    have hid : renameEndpoint id = id := funext fun z => by cases z <;> rfl
    simp only [hid,id_eq,Option.map_id]
    by_cases hx : x = e <;> by_cases hy : y = e <;> simp_all [mate]

theorem mate_of_single (g : Net Tag) (sink v : Endpoint)
    (one : (g.wires.filterMap fun (a,b) =>
      if a = sink then some b else if b = sink then some a else none) = [v]) :
    mate g sink = some v := by rw [mate,one]; rfl

theorem label_of_single (g : Net Tag) (node : Nat) (tag : Tag)
    (one : (g.nodes.filterMap fun (n,t) => if n = node then some t else none) = [tag]) :
    label g node = some tag := by rw [label,one]; rfl

theorem readAt_lam_port (w : mate g sink = some (.port n 0)) (l : label g n = some .lam) :
    readAt g (k+1) env sink = (readAt g k (n::env) (.port n 2)).map .lam := by
  simp [readAt,view,w,l,classify]

theorem readAt_app_port (w : mate g sink = some (.port n 2)) (l : label g n = some .app) :
    readAt g (k+1) env sink = ((readAt g k env (.port n 0)).bind fun f =>
      (readAt g k env (.port n 1)).map (.app f)) := by simp [readAt,view,w,l,classify]

theorem readAt_lapp_port (w : mate g sink = some (.port n 0)) (l : label g n = some .lapp) :
    readAt g (k+1) env sink = ((readAt g k env (.port n 2)).bind fun f =>
      (readAt g k env (.port n 1)).map (.app f)) := by simp [readAt,view,w,l,classify]

theorem readAt_binder_port (w : mate g sink = some (.port n 1)) (l : label g n = some .lam) :
    readAt g (k+1) env sink = (env.finIdxOf? n).map (fun i => .var i.val) := by
  simp [readAt,view,w,l,classify]

theorem readAt_fan_port (w : mate g sink = some (.port n j)) (l : label g n = some .dupNeg)
    (aux : j = 1 ∨ j = 2) : readAt g (k+1) env sink = readAt g k env (.port n 0) := by
  rcases aux with rfl | rfl <;> simp [readAt,view,w,l,classify]

end Readback

/-- The fixed binding-sensitive observer descends to the full graph quotient. -/
def GraphReadsRoot (g : Graph Tag) (t : Term) : Prop :=
  Quot.lift (fun h => ReadsRoot h t) (fun a b h => by
    apply propext
    simp only [ReadsRoot, Readback.readAt_presentation h]) g

theorem GraphReadsRoot.unique (a : GraphReadsRoot g t) (b : GraphReadsRoot g u) : t = u := by
  induction g using Quot.ind with
  | _ g => exact ReadsRoot.unique a b

theorem GraphReadsRoot.closed (a : GraphReadsRoot g t) : t.Closed := by
  induction g using Quot.ind with
  | _ g => exact ReadsRoot.closed a

end S8S10
