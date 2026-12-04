import S8S10.NativeReadCorridorTransfer
import S8S10.NativeAnnLastWitness
import S8S10.NativeAnnCorridor

/-! Instantiate the whole-reader transfer theorem on the real ANN-last
contractum. The theorem is parameterized by all key assignments agreeing
on the two contacting fans and by every incoming context. The other
residents of this specific pre/post-ANN fixture are not fans. -/
namespace S8S10.PortOrigin.NativeAnnLastTransfer

open NativeAnnLastWitness
open NativeAnnCorridor (slot enter exit)
open NativeBalancedFanRead (rawMove rawRead)
open NativeReadCorridorTransfer (Layers Children Skip)
open FanContext (Context push)

def sinks : List Endpoint :=
  [.pin 0,.port 0 0,.port 1 2,.port 2 2,.port 3 2,
   .port 6 0,.port 6 1,.port 7 0,.port 7 1]

private def entry (b : Bool) : Endpoint := if b then .port 6 1 else .port 7 1

private theorem cut_layer [DecidableEq K] {oldKey newKey : Nat → Tag → K}
    (same : oldKey 14 .dupPos = oldKey 15 .dupNeg) (b : Bool) (ctx : Context K) :
    ∃ n p, n ≤ 2 ∧ Skip (rawMove s4.net oldKey) n (entry b,ctx) p ∧
      rawMove s4.net oldKey p.1 p.2 = rawMove s5.net newKey (entry b) ctx ∧
      Children (· ∈ sinks) (rawMove s5.net newKey (entry b) ctx).1 := by
  have one : rawMove s4.net oldKey (entry b) ctx =
      (.follow (.port 15 0),push (oldKey 15 .dupNeg) b ctx) := by
    cases b <;> rfl
  have two : rawMove s4.net oldKey (.port 15 0) (push (oldKey 15 .dupNeg) b ctx) =
      (.follow (.port 14 (slot b)),ctx) := by
    change NativeBalancedFanRead.action (some (.dupPos,oldKey 14 .dupPos)) 14 0 _ = _
    rw [same]
    exact exit (oldKey 15 .dupNeg) b 14 ctx
  exact ⟨2,(.port 14 (slot b),ctx),Nat.le_refl _, .next (q := (.port 15 0,push (oldKey 15 .dupNeg) b ctx)) one (.next two .nil),
    by cases b <;> rfl, by cases b <;> exact True.intro⟩

theorem layers [DecidableEq K] {oldKey newKey : Nat → Tag → K}
    (same : oldKey 14 .dupPos = oldKey 15 .dupNeg) :
    Layers (rawMove s4.net oldKey) (rawMove s5.net newKey) (· ∈ sinks) 2 := by
  intro e ctx mem
  simp only [sinks,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,(.pin 0,ctx),by decide,.nil,rfl,show (.port 0 0) ∈ sinks by decide⟩
  · exact ⟨0,(.port 0 0,ctx),by decide,.nil,rfl,show (.port 1 2) ∈ sinks by decide⟩
  · exact ⟨0,(.port 1 2,ctx),by decide,.nil,rfl,show (.port 2 2) ∈ sinks by decide⟩
  · exact ⟨0,(.port 2 2,ctx),by decide,.nil,rfl,show (.port 3 2) ∈ sinks by decide⟩
  · exact ⟨0,(.port 3 2,ctx),by decide,.nil,rfl,
      show (.port 6 0) ∈ sinks ∧ (.port 6 1) ∈ sinks by decide⟩
  · exact ⟨0,(.port 6 0,ctx),by decide,.nil,rfl,
      show (.port 7 0) ∈ sinks ∧ (.port 7 1) ∈ sinks by decide⟩
  · exact cut_layer same true ctx
  · exact ⟨0,(.port 7 0,ctx),by decide,.nil,rfl,True.intro⟩
  · exact cut_layer same false ctx

/-- Whole-root preservation for the actual final ANN of the witness. The
term is not a fixed expected value and the fuel is not restricted to a
probe. Any pre-read keeps its fuel; a post-read lifts using at most 3k. -/
theorem root_equiv [DecidableEq K] {oldKey newKey : Nat → Tag → K}
    (same : oldKey 14 .dupPos = oldKey 15 .dupNeg) (ctx : Context K) :
    (∃ k, rawRead s4.net oldKey k [] ctx (.pin 0) = some t) ↔
    (∃ k, rawRead s5.net newKey k [] ctx (.pin 0) = some t) :=
  NativeReadCorridorTransfer.iff_readable (layers same)
    (show (.pin 0) ∈ sinks by decide)

end S8S10.PortOrigin.NativeAnnLastTransfer
