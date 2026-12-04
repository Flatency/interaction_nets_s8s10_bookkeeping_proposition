import S8S10.PropagatedSocketCore
import S8S10.SpreadCopyPairingSpec

namespace S8S10.PortOrigin.PropagatedSocket

private instance (r : RefState) (p n : Nat) : Decidable (HistoryOracle.LiveFan r p n) := by
  unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
  infer_instance

/-- The socket coordinates refer to the compiled input, so this observation
    uses a beta event in the initial marked term. -/
def query (event : Addr) (r : RefState) (p n : Nat) : Option Bool := do
  guard (decide (HistoryOracle.LiveFan r p n))
  let t ← r.source?
  let before := FiniteSourceHistory.initial t
  let after_ ← FiniteSourceHistory.step before event
  BindingChoice.select (table r before after_ p n)


private theorem socket_kept {id : Nat} (edge : RefFire o r f u) (mem : (id,tag) ∈ r.net.nodes)
    (left : id ≠ f.positiveId) (right : id ≠ f.negativeId) (b : Bool) :
    socket u id tag b = socket r id tag b := by
  have base := RefState.initialNet_steps (Schedule.Steps.cons ⟨f,edge⟩ .nil)
  have past : u.past = f :: r.past := by cases edge; rfl
  have old : id < f.before.nextId := by
    have same : f.before = r.net := by cases edge; rfl
    exact same ▸ Net.lt_nextId_of_mem mem
  have forks : SourcePlacementRecovery.fork? u = SourcePlacementRecovery.fork? r := by
    funext x
    simp [SourcePlacementRecovery.fork?,SourcePlacementRecovery.placement,RefState.source?,base]
  simp [socket,forks,guard,
    RefState.source?,base,past,history,old,left,right]

/-- Any other redex, including another fan meeting, can be fired before
    this pair. Its four source sockets and the physical decision survive. -/
theorem delay (run : Schedule.Trace (RefFire o) fs r u)
    (skipPair : ∀ f ∈ fs, (f.positiveId,f.negativeId) ≠ (p,n))
    (wf : r.net.WellFormed nativeSignature boundary) (live : HistoryOracle.LiveFan r p n) :
    HistoryOracle.LiveFan u p n ∧
    (∀ b, socket u p .dupPos b = socket r p .dupPos b ∧ socket u n .dupNeg b = socket r n .dupNeg b) ∧
    (∀ f ∈ fs, DisjointPair f.positiveId f.negativeId p n) ∧
    FrontCopyReplay.oracle u p n = FrontCopyReplay.oracle r p n := by
  induction run with
  | nil => exact ⟨live,fun _ => ⟨rfl,rfl⟩,by simp,rfl⟩
  | @cons r f s fs u edge tail ih =>
    have apart : DisjointPair f.positiveId f.negativeId p n := by
      cases edge with
      | fire pair _ =>
        rcases ActiveAt.eq_or_disjoint wf pair live with ⟨rfl,rfl,_,_⟩ | sep
        · exact False.elim (skipPair _ List.mem_cons_self rfl)
        · exact sep
    have next : HistoryOracle.LiveFan s p n := by cases edge; exact live.after_disjoint apart
    obtain ⟨last,ports,other,unchanged⟩ := ih (fun e he => skipPair e (.tail _ he)) (edge.wellFormed wf) next
    refine ⟨last,fun b => ⟨((ports b).1).trans (socket_kept edge live.2.1 apart.1 apart.2.1 b),
      ((ports b).2).trans (socket_kept edge live.2.2.1 apart.2.2.1 apart.2.2.2 b)⟩,
      fun e he => (List.mem_cons.mp he).elim (fun eq => eq ▸ apart) (other e),unchanged.trans ?_⟩
    have one := Schedule.Trace.cons edge Schedule.Trace.nil
    have pos := IdentityForkPhysicalPorts.retained one live.2.1 (by simpa using And.intro apart.1 apart.2.1)
    have neg := IdentityForkPhysicalPorts.retained one live.2.2.1 (by simpa using And.intro apart.2.2.1 apart.2.2.2)
    simp only [FrontCopyReplay.oracle,pos.2,neg.2]

end S8S10.PortOrigin.PropagatedSocket
