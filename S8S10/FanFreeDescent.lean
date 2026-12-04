import S8S10.FixedReference

namespace S8S10.FanFreeDescent

open FixedReference (WF state Step oracle)

private theorem clear (wf : WF r) (known : Schedule.Trace (Step bit) cs (state r wf) t)
    (halt : Schedule.Terminal (Schedule.Unlabelled (Step bit)) t)
    (off : ∀ c ∈ cs, c.pairing = none) (i j) : ¬ ActiveAt nativeSignature r.net i j .dupPos .dupNeg := by
  intro pair
  obtain ⟨rhs,chosen⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl bit)
  have fire := RefFire.fire (oracle := oracle bit) pair chosen
  have edge := FixedReference.project wf fire
  obtain ⟨_,_,perm⟩ := Schedule.LabelDiamond.strip (E := Step bit) (FixedReference.labelDiamond bit) known halt edge
  have absent := off _ (perm.mem_iff.mpr (.head _))
  cases absent

private theorem plain (fire : RefFire o s f r) (no : ∀ i j, ¬ ActiveAt nativeSignature s.net i j .dupPos .dupNeg) :
    f.action.pairing = none := by
  cases fire with
  | @fire i j a b rhs live _ =>
    have apart : ¬ (a = .dupPos ∧ b = .dupNeg) := by rintro ⟨rfl,rfl⟩; exact no _ _ live
    simp [frameOf,actionOf,apart]

private theorem follow (pre : Schedule.Trace (RefFire o) gs s r)
    (wf : WF s) (known : Schedule.Trace (Step bit) cs (state s wf) t)
    (halt : Schedule.Terminal (Schedule.Unlabelled (Step bit)) t) (off : ∀ c ∈ cs, c.pairing = none) :
    Schedule.Trace (RefFire (oracle bit)) gs s r := by
  induction pre generalizing cs with
  | nil => exact .nil
  | cons one _ ih =>
    have same := FixedReference.switch_nonfan one (plain one (clear wf known halt off)) (oracle bit)
    have edge := FixedReference.project wf same
    obtain ⟨_,more,labels⟩ := Schedule.LabelDiamond.strip (E := Step bit) (FixedReference.labelDiamond bit) known halt edge
    exact .cons same (ih (FixedReference.wellFormed wf same) more
      (fun c h => off c (labels.mem_iff.mpr (.tail _ h))))

private theorem off_map {fs : List Frame} (off : ∀ f ∈ fs, f.action.pairing = none) :
    ∀ c ∈ fs.map Frame.action, c.pairing = none := by
  intro c m
  obtain ⟨f,h,rfl⟩ := List.mem_map.mp m
  exact off f h

/-- Every actual prefix under an arbitrary oracle replays with the fixed
    bit. A fan need not be selected to contradict the known label multiset;
    enabling one already makes its fixed-bit contraction available. -/
theorem no_exposed (wf : WF s) (known : Schedule.Trace (RefFire (oracle bit)) fs s t)
    (halt : Schedule.Terminal (RefStep (oracle bit)) t) (off : ∀ f ∈ fs, f.action.pairing = none)
    (pre : Schedule.Trace (RefFire o) gs s r) :
    Schedule.Trace (RefFire (oracle bit)) gs s r ∧ gs.length ≤ fs.length ∧
      ∀ i j, ¬ ActiveAt nativeSignature r.net i j .dupPos .dupNeg := by
  have path := FixedReference.project_trace wf known
  have stop := (FixedReference.terminal_iff (FixedReference.wellFormed_trace wf known) bit).mpr halt
  have clean := off_map off
  have raw := follow pre wf path stop clean
  obtain ⟨hs,more,perm⟩ := Schedule.LabelDiamond.completePrefix (E := Step bit) (FixedReference.labelDiamond bit)
    path stop (FixedReference.project_trace wf raw)
  have lengths := perm.length_eq
  simp only [List.length_map,List.length_append] at lengths
  exact ⟨raw,by omega,clear _ more stop (fun c h => clean c (perm.mem_iff.mpr (List.mem_append_right _ h)))⟩

/-- One whole-net terminal execution whose actions contain no paired
    interaction controls every scheduler and every history-dependent fan
    oracle. The final raw allocator and frame order may differ. -/
theorem maximal (wf : WF s) (known : Schedule.Trace (RefFire (oracle bit)) fs s t)
    (halt : Schedule.Terminal (RefStep (oracle bit)) t) (off : ∀ f ∈ fs, f.action.pairing = none)
    (run : Schedule.MaximalRun (RefStep o) s outcome) :
    ∃ u gs, outcome = some (fs.length,u) ∧ Schedule.Trace (RefFire o) gs s u ∧
      graphOf u.net = graphOf t.net ∧ (fs.map Frame.action).Perm (gs.map Frame.action) := by
  cases run with
  | finite pre terminal =>
    obtain ⟨gs,path,count⟩ := pre.labels
    obtain ⟨same,_,_⟩ := no_exposed wf known halt off path
    have stopped := (ref_terminal_iff (oracle bit) _).mpr ((ref_terminal_iff o _).mp terminal)
    obtain ⟨graph,labels⟩ := FixedReference.same_terminal wf known same halt stopped
    have length := labels.length_eq
    simp only [List.length_map] at length
    exact ⟨_,gs,by simp [length,count],path,graph.symm,labels⟩
  | infinite seq =>
    obtain ⟨_,tooLong⟩ := seq.prefixOfLength (fs.length+1)
    obtain ⟨gs,path,len⟩ := tooLong.labels
    have bound := (no_exposed wf known halt off path).2.1
    omega

end S8S10.FanFreeDescent
