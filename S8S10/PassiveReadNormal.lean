import S8S10.Machine
import S8S10.Readback

namespace S8S10.PassiveReadNormal

open Readback (label mate View view readAt)

theorem label_live (found : label g i = some tag) : (i,tag) ∈ g.nodes := by
  unfold label at found
  generalize rows : g.nodes.filterMap _ = xs at found
  have single : xs = [tag] := by
    cases xs with
    | nil => contradiction
    | cons t rest => cases rest <;> cases found <;> rfl
  have mem : tag ∈ g.nodes.filterMap (fun (id,t) => if id = i then some t else none) := by
    rw [rows,single]; simp
  obtain ⟨⟨n,t⟩,inside,hit⟩ := List.mem_filterMap.mp mem
  split at hit <;> simp_all

theorem mate_wire (found : mate g e = some other) : g.HasWire e other := by
  unfold mate at found
  generalize rows : g.wires.filterMap _ = xs at found
  have single : xs = [other] := by
    cases xs with
    | nil => contradiction
    | cons t rest => cases rest <;> cases found <;> rfl
  have mem : other ∈ g.wires.filterMap
      (fun (a,b) => if a = e then some b else if b = e then some a else none) := by
    rw [rows,single]; simp
  obtain ⟨⟨a,b⟩,inside,hit⟩ := List.mem_filterMap.mp mem
  change (if a = e then some b else if b = e then some a else none) = some other at hit
  split at hit
  · exact .inl (by simp_all)
  · split at hit
    · exact .inr (by simp_all)
    · contradiction

/-- Enough inverse geometry to locate the function of an APP and every
    negative-fan hop taken on the way to the function's head. -/
inductive Geometry (g : Net Tag) (sink : Endpoint) : View → Prop where
  | stuck : Geometry g sink .stuck
  | binder (n : Nat) : Geometry g sink (.binder n)
  | lam (atLam : label g n = some .lam) (wire : g.HasWire sink (.port n 0)) :
      Geometry g sink (.abstraction n)
  | app (atApp : label g n = some .app) (wire : g.HasWire sink (.port n 2)) :
      Geometry g sink (.application (.port n 0) (.port n 1))
  | lapp (atLapp : label g n = some .lapp) (wire : g.HasWire sink (.port n 0)) :
      Geometry g sink (.application (.port n 2) (.port n 1))
  | follow (atFan : label g n = some .dupNeg) (wire : g.HasWire sink (.port n slot)) :
      Geometry g sink (.follow (.port n 0))

theorem geometry (g : Net Tag) (sink : Endpoint) : Geometry g sink (view g sink) := by
  unfold view
  cases found : mate g sink with
  | none => exact .stuck
  | some ep =>
    cases ep with
    | pin => exact .stuck
    | port n slot =>
      have wire := mate_wire found
      dsimp only
      cases tag : label g n with
      | none => exact .stuck
      | some tagName =>
        have slots : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ ∃ k, slot = k+3 := by
          cases slot with
          | zero => simp
          | succ k => cases k with
            | zero => simp
            | succ k => cases k with
              | zero => simp
              | succ k => exact .inr (.inr (.inr ⟨k,rfl⟩))
        rcases slots with rfl | rfl | rfl | ⟨_,rfl⟩ <;> cases tagName <;>
          first | exact .stuck | exact .binder n | exact .lam tag wire | exact .app tag wire |
            exact .lapp tag wire | exact .follow tag wire

/-- Starting at a negative principal, a successful read of a λ would
    encounter an active λ pair, even if the read passes through fan auxiliaries. -/
theorem principal_neutral (stop : NoActivePair nativeSignature g)
    (negative : nativeSignature.principal tag = .neg) (atNode : label g n = some tag)
    (seen : readAt g k env (.port n 0) = some t) : t.isLam = false := by
  induction k generalizing env n tag t with
  | zero => contradiction
  | succ k ih =>
    have geom := geometry g (.port n 0)
    cases how : view g (.port n 0) <;> simp only [how] at geom <;> simp only [readAt,how] at seen
    case stuck => contradiction
    case binder =>
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp seen
      exact eq ▸ rfl
    case abstraction head =>
      cases geom with
      | lam atLam link =>
        have ne : head ≠ n := by
          rintro rfl
          cases Option.some.inj (atLam.symm.trans atNode)
          contradiction
        exact False.elim (stop head n .lam tag ⟨ne,label_live atLam,label_live atNode,rfl,negative,link.symm⟩)
    case application =>
      obtain ⟨_,_,app⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp app
      exact eq ▸ rfl
    case follow =>
      cases geom with
      | follow atFan => exact ih rfl atFan seen

/-- On the finite read traversal, each application exposes its function at
    slot zero. No condition is imposed on nodes outside this traversal. -/
def EagerRegion (g : Net Tag) : Nat → Endpoint → Prop
  | 0,_ => True
  | k+1,sink =>
    match view g sink with
    | .stuck | .binder _ => True
    | .abstraction n => EagerRegion g k (.port n 2)
    | .follow e => EagerRegion g k e
    | .application fn arg => (∃ n, fn = .port n 0) ∧ EagerRegion g k fn ∧ EagerRegion g k arg

theorem eager_region (eager : ∀ i, (i,.lapp) ∉ g.nodes) (k : Nat) (sink : Endpoint) :
    EagerRegion g k sink := by
  induction k generalizing sink with
  | zero => trivial
  | succ k ih =>
    have geom := geometry g sink
    cases how : view g sink <;> simp only [how] at geom <;> simp only [EagerRegion,how]
    case abstraction => exact ih _
    case follow => exact ih _
    case application =>
      cases geom with
      | app atApp => exact ⟨⟨_,rfl⟩,ih _,ih _⟩
      | lapp atLapp => exact False.elim (eager _ (label_live atLapp))

theorem region_normal (stop : NoActivePair nativeSignature g) (eager : EagerRegion g k sink)
    (seen : readAt g k env sink = some t) : t.normal = true := by
  induction k generalizing env sink t with
  | zero => contradiction
  | succ k ih =>
    have geom := geometry g sink
    cases how : view g sink <;> simp only [how] at geom <;> simp only [readAt,how] at seen <;>
      simp only [EagerRegion,how] at eager
    case stuck => contradiction
    case binder =>
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp seen
      exact eq ▸ rfl
    case abstraction =>
      obtain ⟨_,body,rfl⟩ := Option.map_eq_some_iff.mp seen
      simpa only [Term.normal] using ih eager body
    case application =>
      obtain ⟨f,fn,app⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨a,arg,rfl⟩ := Option.map_eq_some_iff.mp app
      cases geom with
      | app atApp => simp [Term.normal,principal_neutral stop rfl atApp fn,ih eager.2.1 fn,ih eager.2.2 arg]
      | lapp atLapp => obtain ⟨_,eq⟩ := eager.1; cases eq
    case follow => exact ih eager seen

theorem read_normal (stop : NoActivePair nativeSignature g) (eager : ∀ i, (i,.lapp) ∉ g.nodes)
    (seen : readAt g k env sink = some t) : t.normal = true :=
  region_normal stop (eager_region eager k sink) seen

theorem root_normal (stop : NoActivePair nativeSignature g) (eager : ∀ i, (i,.lapp) ∉ g.nodes)
    (seen : ReadsRoot g t) : t.normal = true := by
  obtain ⟨_,read⟩ := seen
  exact read_normal stop eager read

theorem terminal_normal (halt : Schedule.Terminal (RefStep o) r) (eager : ∀ i, (i,.lapp) ∉ r.net.nodes)
    (seen : ReadsRoot r.net t) : t.normal = true :=
  root_normal ((ref_terminal_iff o r).mp halt) eager seen

end S8S10.PassiveReadNormal
