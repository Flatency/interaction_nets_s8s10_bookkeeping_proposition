import S8S10.NativeLamFanTrace
import S8S10.NativeResidentReadSurvival
import S8S10.PassiveReadNormal

/-! An actual event-labelled reader prefix survives one arbitrary native
firing when each inspected old wire avoids both consumed owners. All
post-firing reader layers, labels and events are derived, never assumed. -/
namespace S8S10.PortOrigin.NativeLamEventSurvival

open NativeBalancedFanRead (rawMove)
open NativeRetainedFanNames (labelKey)
open LampingReadbackConstruction (ForkKey)
open NativeRelationalRead (Point step reposition under)
open NativeLamFanEvents (Event eventAt)
open NativeLamFanTrace (Events)

abbrev Key := Option ForkKey

/-- Both ends of the old inspection survive, with its actual mate and label.
This condition mentions only the old physical graph and consumed IDs. -/
def Clear (r : RefState) (f : Frame) (e : Endpoint) : Prop :=
  e.away f.positiveId f.negativeId ∧
    ∃ n slot tag, Readback.mate r.net e = some (.port n slot) ∧
      Readback.label r.net n = some tag ∧ n ≠ f.positiveId ∧ n ≠ f.negativeId

/-- The whole returned view and context survive, including real key effects. -/
theorem Clear.layer (clear : Clear r f e) (fire : RefFire o r f u)
    (wf : r.net.WellFormed nativeSignature bd) (ctx : FanContext.Context Key) :
    rawMove u.net (labelKey u) e ctx = rawMove r.net (labelKey r) e ctx := by
  obtain ⟨away,n,slot,tag,mate,label,hp,hn⟩ := clear
  exact NativeResidentReadSurvival.layer_step fire wf
    (PassiveReadNormal.label_live label) (PassiveReadNormal.mate_wire mate) away hp hn ctx

/-- The physical event itself survives: actual mate, label and retained
producer key are all preserved by this actual firing. -/
theorem Clear.event (clear : Clear r f e) (fire : RefFire o r f u)
    (wf : r.net.WellFormed nativeSignature bd) (target : Key) :
    eventAt u.net (labelKey u) target e = eventAt r.net (labelKey r) target e := by
  obtain ⟨away,n,slot,tag,mate,label,hp,hn⟩ := clear
  have live := PassiveReadNormal.label_live label
  have regular := FanNativeWires.Regular.of_wellFormed (fire.wellFormed wf)
  have newMate := ReadbackSockets.mate_of_wire regular
    (NativeResidentReadSurvival.wire_step fire (PassiveReadNormal.mate_wire mate) away ⟨hp,hn⟩)
  have newLabel := ReadbackSockets.label_of_mem regular
    (NativeResidentReadSurvival.resident_step fire live hp hn)
  simp only [eventAt,mate,label,newMate,newLabel,
    NativeRetainedFanNames.labelKey_survives fire live hp hn]

/-- An actual Events path with physical guards on its inspected layers.
A reflexive endpoint is not inspected, so requires no guard. -/
inductive Guarded (r : RefState) (f : Frame) (target : Key) :
    Point Key → List Nat → List Event → Point Key → Prop where
  | refl : Guarded r f target p [] [] p
  | follow (clear : Clear r f p.cursor.1)
      (move : step (rawMove r.net (labelKey r)) p = (.follow e,ctx))
      (tail : Guarded r f target (reposition p (e,ctx)) owners word z) :
      Guarded r f target p owners (eventAt r.net (labelKey r) target p.cursor.1 :: word) z
  | lam (clear : Clear r f p.cursor.1)
      (move : step (rawMove r.net (labelKey r)) p = (.abstraction n,ctx))
      (tail : Guarded r f target (under p n ctx) owners word z) :
      Guarded r f target p (owners ++ [n]) (eventAt r.net (labelKey r) target p.cursor.1 :: word) z
  | app_fn (clear : Clear r f p.cursor.1)
      (move : step (rawMove r.net (labelKey r)) p = (.application fn arg,ctx))
      (tail : Guarded r f target (reposition p (fn,ctx)) owners word z) :
      Guarded r f target p owners (eventAt r.net (labelKey r) target p.cursor.1 :: word) z
  | app_arg (clear : Clear r f p.cursor.1)
      (move : step (rawMove r.net (labelKey r)) p = (.application fn arg,ctx))
      (tail : Guarded r f target (reposition p (arg,ctx)) owners word z) :
      Guarded r f target p owners (eventAt r.net (labelKey r) target p.cursor.1 :: word) z

/-- Erasing only the guards gives the original actual event path. -/
theorem Guarded.forget (path : Guarded r f target p owners word z) :
    Events r.net (labelKey r) target p owners word z := by
  induction path with
  | refl => exact .refl
  | follow _ move _ ih => exact .follow move ih
  | lam _ move _ ih => exact .lam move ih
  | app_fn _ move _ ih => exact .app_fn move ih
  | app_arg _ move _ ih => exact .app_arg move ih

/-- The same actual lexical points, owner word, event word, and complete
contexts remain valid after the firing. No post-firing Events premise is used. -/
theorem Guarded.after_fire (path : Guarded r f target p owners word z)
    (fire : RefFire o r f u) (wf : r.net.WellFormed nativeSignature bd) :
    Events u.net (labelKey u) target p owners word z := by
  induction path with
  | refl => exact .refl
  | follow clear move _ ih =>
    have actual := (clear.layer fire wf _).trans move
    simpa only [clear.event fire wf target] using Events.follow actual ih
  | lam clear move _ ih =>
    have actual := (clear.layer fire wf _).trans move
    simpa only [clear.event fire wf target] using Events.lam actual ih
  | app_fn clear move _ ih =>
    have actual := (clear.layer fire wf _).trans move
    simpa only [clear.event fire wf target] using Events.app_fn actual ih
  | app_arg clear move _ ih =>
    have actual := (clear.layer fire wf _).trans move
    simpa only [clear.event fire wf target] using Events.app_arg actual ih

end S8S10.PortOrigin.NativeLamEventSurvival

namespace S8S10.PortOrigin.NativeLamFanTrace

open NativeLamFanEvents (Event)

/-- Events concatenate in traversal order; later lambda owners precede
earlier owners because the owner word is in final environment order. -/
theorem Events.trans [DecidableEq K] {key : Nat → Tag → K}
    (first : Events g key target p owners left q)
    (second : Events g key target q added right z) :
    Events g key target p (added ++ owners) (left ++ right) z := by
  induction first with
  | refl => simpa only [List.append_nil,List.nil_append] using second
  | follow move _ ih => exact .follow move (ih second)
  | lam move _ ih =>
    simpa only [List.append_assoc,List.cons_append] using Events.lam move (ih second)
  | app_fn move _ ih => exact .app_fn move (ih second)
  | app_arg move _ ih => exact .app_arg move (ih second)

end S8S10.PortOrigin.NativeLamFanTrace
