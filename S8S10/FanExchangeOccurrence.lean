import S8S10.FanFiniteExchange

namespace S8S10.PortOrigin.FanResidualReplay

open FanChainTrace (Event Path Routed)
open FanPathSquare (Observed Sample sample)

/-- The frame really occurred in the log, with this chronological past,
    and its selected output is connected by the native rule. -/
structure ProducerRead (I : Lineage.Input) (log : List Frame) (e : Event) (row : Sample) : Prop where
  atFrame : ∃ later past, log = later ++ e.frame :: past ∧ sample I past e = row
  routed : Routed e

theorem sample_count (h : Observed I a b x y es rows) : rows.length = es.length := by
  induction h with
  | nil => rfl
  | wait _ _ ih => exact ih
  | fire _ _ ih => simp [ih]

/-- Keep the path to the actual indexed producer. Equal-looking repetitions
    in the input history cannot stand in for the indexed birth. -/
theorem locate_index (h : Observed I older log start finish es rows) (k : Nat) (hk : k < es.length) :
    ∃ row later past, rows[k]? = some row ∧ log = later ++ es[k].frame :: past ∧
      Path older past start es[k].input (es.take k) ∧ Routed es[k] ∧ sample I past es[k] = row := by
  induction h generalizing k with
  | nil => simp at hk
  | wait prev _ ih =>
    obtain ⟨row,l,p,pos,eq,pre,route,read⟩ := ih k hk
    exact ⟨row,_ :: l,p,pos,by rw [eq]; rfl,pre,route,read⟩
  | @fire past _ es rows e prev route ih =>
    by_cases old : k < es.length
    · obtain ⟨row,l,p,pos,eq,pre,routed,read⟩ := ih k old
      have kr : k < rows.length := (sample_count prev).symm ▸ old
      rw [List.getElem_append_left old]
      exact ⟨row,_ :: l,p,by simpa [List.getElem?_append,kr] using pos,by rw [eq]; rfl,
        by simpa [List.take_append_of_le_length (Nat.le_of_lt old)] using pre,routed,read⟩
    · have last : k = es.length := by simp at hk; omega
      subst k
      simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero]
      exact ⟨_,[],past,by simp [← sample_count prev],rfl,by simpa using prev.path,route,rfl⟩

/-- For every selected producer, recover the two actual occurrences and the
    same local read (rule, RHS selector, positive and negative parent labels).
    Its index counts only selected births, independently of the firing order. -/
theorem FiniteAgreement.producer_at (agree : FiniteAgreement I a ws older start finish l t es fs)
    (k : Nat) (hk : k < es.length) :
    ∃ (hk' : k < fs.length) (row : Sample),
      ProducerRead I l.past es[k] row ∧ ProducerRead I t.past fs[k] row := by
  obtain ⟨rows,left,right⟩ := agree.reads
  have same := (sample_count left).symm.trans (sample_count right)
  have hk' := same ▸ hk
  obtain ⟨s,lp,lb,hs,loc,_,routed,sampleL⟩ := locate_index left k hk
  obtain ⟨u,rp,rb,hu,loc',_,routed',sampleR⟩ := locate_index right k hk'
  cases Option.some.inj (hs.symm.trans hu)
  exact ⟨hk',s,⟨⟨lp,lb,loc,sampleL⟩,routed⟩,⟨⟨rp,rb,loc',sampleR⟩,routed'⟩⟩

end S8S10.PortOrigin.FanResidualReplay
