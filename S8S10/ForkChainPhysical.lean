import S8S10.LambdaCopyRecords
import S8S10.ForkChainSchedule

namespace S8S10.PortOrigin.ForkChainPhysical

open Schedule (Steps Trace)
open FrontCopyReplay (records)
open GroupedRequestMachine (absoluteUses)
open GroupedRequestOrigins (Label)
open ForkChainMeeting (locate Meeting)

theorem lookup_node (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (live : (n,tag) ∈ r.net.nodes) :
    (FrontCopyReplay.decode r).nodes.lookup n = some (.core tag (records r n tag)) := by
  have ids : ((FrontCopyReplay.decode r).nodes.map Prod.fst).Nodup := by
    simpa [FrontCopyReplay.decode,GroupedRequestMachine.decorate,List.map_map,Function.comp_def] using
      ReachableNodeIds.of_wellFormed (reference_compiled_wellFormed ct pre)
  exact (GroupedKeyedObservation.lookup_spec ids).mpr (List.mem_map.mpr ⟨_,live,rfl⟩)

private theorem born_member (edge : RefFire o s f u) (lam : f.action.positive = .lam)
    (dup : f.action.negative = .dupNeg) (mem : (slot,tag) ∈ IdentityNativeMeeting.nativePatch.nodes) :
    (f.before.nextId + slot,tag) ∈ u.net.nodes := by
  cases edge with
  | @fire i j a b patch active rule =>
    change a = .lam at lam
    change b = .dupNeg at dup
    subst a; subst b
    cases Option.some.inj ((IdentityNativeMeeting.native_patch _).symm.trans rule)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩)

/-- Read the two current physical records. Each of the four auxiliary
    ports decodes to its complete ordered group of lexical occurrences. -/
theorem port_groups (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m)
    (b : Bool) :
    Label.ports (records r p .dupPos) b =
        some ((absoluteUses m.fork b).map (IdentityGroupObservation.port (m.cut ++ [.arg]) .binder)) ∧
    Label.ports (records r n .dupNeg) b =
        some ((absoluteUses m.fork b).map (IdentityGroupObservation.port (m.cut ++ [.arg]) .body)) := by
  obtain ⟨_,_,loc,fork,_,untouched,linked,_,_,_⟩ := ForkChainMeeting.located ct pre hit
  obtain ⟨later,s,u,beginning,step,tail,kept,born,ancestry⟩ := ForkChainMeeting.native_history ct pre hit
  have hist : s.past = m.older := by simpa [refInit] using FixedReference.past_of_trace beginning
  have obj := LambdaCopyRecords.linked_record ct ancestry linked loc
  have original := (Compiler.CompiledForks.rootLookup_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,fork⟩)
  have fan := LambdaCopyRecords.fork_record ct beginning original (fun e he => untouched e (hist ▸ he))
  obtain ⟨lam,dup,pos,neg⟩ := RepeatedRecognition.atBirth_layout.mp born
  have left := IdentityForkPhysicalPorts.retained tail
    (pos.symm ▸ born_member step lam dup (slot := 2) (tag := .dupPos) (by decide) :
        (p,Tag.dupPos) ∈ u.net.nodes)
    (fun e mem => ⟨(kept e (List.mem_reverse.mp mem)).2.2.1,(kept e (List.mem_reverse.mp mem)).2.2.2.1⟩)
  have right := IdentityForkPhysicalPorts.retained tail
    (neg.symm ▸ born_member step lam dup (slot := 3) (tag := .dupNeg) (by decide) :
        (n,Tag.dupNeg) ∈ u.net.nodes)
    (fun e mem => (kept e (List.mem_reverse.mp mem)).2.2.2.2)
  rw [left.2,right.2,pos,neg,LambdaCopyRecords.spread_record step lam dup,
    LambdaCopyRecords.spread_record step lam dup,obj,fan]
  obtain ⟨d,found,ports⟩ := ForkChainLabels.linked_ports (m.cut ++ [.arg]) linked
  obtain rfl := Option.some.inj (found.symm.trans fork)
  exact ⟨ports .binder b,ports .body b⟩

/-- The four cells read from the live physical net agree as ordered lists
    with the source history, even when its selected beta moved. -/
theorem physical_wires (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r) (hit : locate r p n = some m)
    (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial t) moves = some late)
    (intact : RepeatedLocalHistory.subtree late actual = RepeatedLocalHistory.subtree (FiniteSourceHistory.initial t) m.cut) :
    GroupedPhysicalObservation.table (FrontCopyReplay.decode r) t (IdentityForkSourceTable.windows m.cut m.fork) p n =
      ForkChainMeeting.table r p n m (moves ++ [actual]) (IdentityForkSourceTable.refs actual m.fork moves.length) := by
  obtain ⟨_,_,_,_,live,_⟩ := ForkChainMeeting.located ct pre hit
  rw [ForkChainMeeting.source_wires ct pre hit legal intact]
  funext i j
  unfold GroupedPhysicalObservation.table
  rw [lookup_node ct pre live.2.1,lookup_node ct pre live.2.2.1]
  change (do
    let ps ← Label.ports (records r p .dupPos) i
    let ns ← Label.ports (records r n .dupNeg) j
    SourceWindowBinding.readGroups t (IdentityForkSourceTable.windows m.cut m.fork) ps ns) = _
  rw [(port_groups ct pre hit i).1,(port_groups ct pre hit j).2]
  rfl

/-- A lexical beta address and the chronological sequence of left/right
    choices identify the four physical port groups across schedules. The
    two histories, front IDs and allocation orders may all differ. -/
theorem across_schedules (ct : t.Closed)
    (left : Steps (RefStep o₁) k₁ (refInit A t) r₁) (right : Steps (RefStep o₂) k₂ (refInit A t) r₂)
    (hit₁ : locate r₁ p₁ n₁ = some m₁) (hit₂ : locate r₂ p₂ n₂ = some m₂)
    (cut : m₁.cut = m₂.cut) (bits : m₁.branches.map Prod.snd = m₂.branches.map Prod.snd) :
    GroupedPhysicalObservation.table (FrontCopyReplay.decode r₁) t (IdentityForkSourceTable.windows m₁.cut m₁.fork) p₁ n₁ =
      GroupedPhysicalObservation.table (FrontCopyReplay.decode r₂) t (IdentityForkSourceTable.windows m₂.cut m₂.fork) p₂ n₂ := by
  have empty : FiniteSourceHistory.run (FiniteSourceHistory.initial t) [] = some (FiniteSourceHistory.initial t) := rfl
  rw [physical_wires ct left hit₁ (actual := m₁.cut) empty rfl,
    physical_wires ct right hit₂ (actual := m₂.cut) empty rfl]
  exact ForkChainSchedule.source_wires ct left right hit₁ hit₂ cut bits empty rfl empty rfl

end S8S10.PortOrigin.ForkChainPhysical
