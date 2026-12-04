import S8S10.LampingReferencePaths
import S8S10.RepeatedAllScheduleContacts

namespace S8S10.PortOrigin.LampingRepeatedWindowAudit

open Lamping
open RepeatedAllScheduleContacts (producer)
open LampingContactPrefixes.Repeated (graph)
open RepeatedSource (source)
open LampingReferencePaths (SourceView)

def check (t : Term) (g : Net Tag) (key : ProducerBindingTransport.Key) (bit : Bool)
    (ps : List Lambda.Path) (st : LampingPrefixObservation.Stage) :=
  (BindingChoice.select (st.cells g key)).all (· == bit) &&
  ((LampingForkSourceSquare.forkStage t ps g st.before key).bind fun fork =>
    BindingChoice.select (LampingForkSourceSquare.forkCells g key fork)).all (· == bit)

theorem of_audit (audit : LampingRebasedHistory.auditHistory t g key fuel (check t g key bit) = true)
    (base : r.initialNet = g) (id_ : ProducerBindingTransport.key r p n = some key)
    (view : SourceView t r p n xs u) (sel : BindingChoice.select xs = some d) : d = bit := by
  rcases view with ⟨k,pre,post,st,found,_,built,rfl,_⟩ | ⟨k,pre,post,st,found,_,built,rfl,_⟩
  · have same := Option.some.inj (found.symm.trans id_)
    subst k
    rw [base] at built sel
    have ok := (Bool.and_eq_true_iff.mp (LampingRebasedHistory.all_histories audit built)).1
    simpa only [sel,Option.all_some,beq_iff_eq] using ok
  · have same := Option.some.inj (found.symm.trans id_)
    subst k
    rw [base] at built sel
    obtain ⟨other,hit,fork⟩ := LampingForkEndpoint.audited_prefix built
    have ok := (Bool.and_eq_true_iff.mp (LampingRebasedHistory.all_histories audit hit)).2
    simpa only [fork,Option.bind_some,sel,Option.all_some,beq_iff_eq] using ok

private def checked (i : Fin 6) (d : Bool) :=
  LampingRebasedHistory.auditHistory source graph (producer i) 3 (check source graph (producer i) d)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem first_four (i : Fin 4) : checked ⟨i.val,by omega⟩ (decide (i.val ≠ 0)) = true := by
  have cases_ : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have := i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rcases cases_ with rfl | rfl | rfl | rfl
  · change checked 0 false = true; decide +kernel
  · change checked 1 true = true; decide +kernel
  · change checked 2 true = true; decide +kernel
  · change checked 3 true = true; decide +kernel

theorem early_unique (i : Fin 4) (base : r.initialNet = graph)
    (id_ : ProducerBindingTransport.key r p n = some (producer ⟨i.val,by omega⟩))
    (view : SourceView source r p n xs u) (sel : BindingChoice.select xs = some d) : d = decide (i.val ≠ 0) :=
  of_audit (t := source) (g := graph) (key := producer ⟨i.val,by omega⟩) (fuel := 3)
    (bit := decide (i.val ≠ 0)) (first_four i) base id_ view sel

end S8S10.PortOrigin.LampingRepeatedWindowAudit
