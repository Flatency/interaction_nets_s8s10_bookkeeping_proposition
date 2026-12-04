import S8S10.DemandSkeletonCuts
import S8S10.DemandWirePaths

namespace S8S10.DemandSkeletonPaths

open AffineAdminPatch (unary syntaxSlot)
open DemandSkeletonCuts (Admits tagAt tag_live paint)
open DemandWirePaths (Cut Path Visible)

/-- Translate a physical syntax socket to its stable name and logical slot. -/
def socketOf (g : Net Tag) (name : Nat → Nat) : Endpoint → Endpoint
  | .pin k => .pin k
  | .port n k => .port (name n) (syntaxSlot (tagAt g n) k)

inductive OrdinaryEnd (g : Net Tag) : Endpoint → Prop where
  | pin (k : Nat) : OrdinaryEnd g (.pin k)
  | port (live : (i,t) ∈ g.nodes) (tag : unary t = false) (k : Nat) : OrdinaryEnd g (.port i k)

def NamesInjective (g : Net Tag) (name : Nat → Nat) : Prop :=
  ∀ {i j a b}, (i,a) ∈ g.nodes → (j,b) ∈ g.nodes → unary a = false → unary b = false →
    name i = name j → i = j

private theorem unary_iff (a : Tag) : unary a = true ↔ DemandWirePaths.Unary a := by
  cases a <;> simp [unary,DemandWirePaths.Unary]

theorem OrdinaryEnd.visible (h : OrdinaryEnd g x) (reg : FanNativeWires.Regular g) : Visible g x := by
  cases h with
  | pin k => exact DemandWirePaths.visible_pin g k
  | port live tag k =>
    exact DemandWirePaths.visible_port reg live (by simp [← unary_iff,tag]) k

private theorem slot_twice (t : Tag) (k : Nat) : syntaxSlot t (syntaxSlot t k) = k := by
  cases t <;> try rfl
  rcases k with _|_|_|k <;> rfl

theorem socketOf_injective (inj : NamesInjective g name) (hx : OrdinaryEnd g x) (hy : OrdinaryEnd g y)
    (eq : socketOf g name x = socketOf g name y) : x = y := by
  cases hx <;> cases hy <;> try contradiction
  case pin.pin => exact eq
  case port.port i a live ord k j b mem other l =>
    obtain ⟨ids,slots⟩ := Endpoint.port.inj eq
    obtain rfl := inj live mem ord other ids
    have same := congrArg (syntaxSlot (tagAt g i)) slots
    rw [slot_twice,slot_twice] at same
    exact congrArg (Endpoint.port i) same

private theorem paint_at (wf : g.WellFormed nativeSignature boundary) (h : OrdinaryEnd g x)
    (name vis hidden) : paint g name vis hidden x = vis (socketOf g name x) := by
  cases h with
  | pin => rfl
  | port live tag => simp [paint,socketOf,tag_live wf live,tag]

/-- A physical cut factors through the stable naming on every visible socket.
    On the wires the hidden value is the color at the unary's principal port. -/
private theorem factor (wf : g.WellFormed nativeSignature boundary) (inj : NamesInjective g name)
    (cut : Cut g c) : ∃ vis, Admits g name vis ∧ ∀ e, OrdinaryEnd g e → vis (socketOf g name e) = c e := by
  classical
  let vis s := decide (∃ e, OrdinaryEnd g e ∧ socketOf g name e = s ∧ c e = true)
  have value (e) (h : OrdinaryEnd g e) : vis (socketOf g name e) = c e := by
    apply Bool.eq_iff_iff.mpr
    simp only [vis,decide_eq_true_eq]
    exact ⟨fun ⟨p,hp,eq,on⟩ => socketOf_injective inj hp h eq ▸ on,fun on => ⟨e,h,rfl,on⟩⟩
  let hidden n := c (.port n 0)
  have agreement (e : Endpoint) (incident : e ∈ FanNativeWires.ends g.wires) :
      paint g name vis hidden e = c e := by
    cases e with
    | pin k => exact value _ (.pin k)
    | port n k =>
      obtain ⟨t,live,bound⟩ := ReachableSlots.of_wf wf incident
      cases tag : unary t with
      | false => exact (paint_at wf (.port live tag k) ..).trans (value _ (.port live tag k))
      | true =>
        have two := (unary_iff t).mp tag
        have small : k ≤ 1 := by rcases two with rfl|rfl|rfl <;> exact bound
        simp only [paint,tag_live wf live,tag,if_true,hidden]
        rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
        · rfl
        · exact cut.2 _ _ live two
  refine ⟨vis,⟨hidden,?_⟩,value⟩
  intro x y edge
  rw [agreement x (FanNativeWires.end_of_wire (.inl edge)),agreement y (FanNativeWires.end_of_wire (.inr edge))]
  exact cut.1 _ _ edge

/-- Distinct visible sockets are joined through demand nodes precisely when
    every admissible coloring gives their logical names the same color. -/
theorem path_iff_admits (wf : g.WellFormed nativeSignature boundary) (inj : NamesInjective g name)
    (hx : OrdinaryEnd g x) (hy : OrdinaryEnd g y) (ne : x ≠ y) :
    Path g x y ↔ ∀ vis, Admits g name vis → vis (socketOf g name x) = vis (socketOf g name y) := by
  let reg := FanNativeWires.Regular.of_wellFormed wf
  rw [DemandWirePaths.path_iff_cuts reg (hx.visible reg) (hy.visible reg) ne]
  constructor
  · rintro connected vis ⟨hidden,mono⟩
    rw [← paint_at wf hx name vis hidden,← paint_at wf hy name vis hidden]
    apply connected _ ⟨mono,?_⟩
    intro n t live uni
    simp [paint,tag_live wf live,(unary_iff t).mpr uni]
  · intro connected c cut
    obtain ⟨vis,admits,value⟩ := factor wf inj cut
    rw [← value x hx,← value y hy]
    exact connected vis admits

end S8S10.DemandSkeletonPaths
