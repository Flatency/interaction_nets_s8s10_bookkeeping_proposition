import S8S10.SpreadCopySourceSearch
import S8S10.OpenBindingObservation

namespace S8S10.PortOrigin.SpreadCopyDevelopment

open Source (Addr)
open FiniteSourceHistory (initial run)
open CompiledForkBeta (stamp)
open SpreadCopyMeeting (Site locate)

/-- The source redex recovered from compilation provides a full window,
    independently of which later source developments are observed. -/
theorem canonical (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : locate r p n = some m) : ∃ c : Contact m t [] m.cut, c.Full := by
  obtain ⟨_,_,fork,_,h⟩ := SpreadCopyMeeting.located ct pre hit
  let base := (m.cut ++ [Branch.fn]) ++ [Branch.body]
  let actual := m.cut ++ [Branch.arg]
  have red := (CompiledForkBeta.initial_subtree t m.cut).trans (congrArg _ h.redex)
  change RepeatedLocalHistory.subtree (initial t) m.cut = some (.app ⟨m.cut,[]⟩
    (.lam ⟨m.cut ++ [.fn],[]⟩ (stamp base m.fork.body)) (stamp actual m.argument)) at red
  have varPath := OpenBindingObservation.subterm_append h.binder (.body :: m.inside)
  change Source.subtermAt m.argument (m.owner ++ .body :: m.inside) = Source.subtermAt m.body m.inside at varPath
  let w : Window m t [] m.cut m.owner m.inside :=
    ⟨_,_,_,_,_,_,_,rfl,red,rfl,h.fn.symm,CompiledForkBeta.mark_stamp _ actual _ h.binder,
      CompiledForkBeta.mark_stamp _ actual _ (varPath.trans h.use),h.positive.symm,
      by simpa [actual,h.positive,List.append_assoc] using h.negative.symm,
      by rw [CompiledForkBeta.stamp_erase]; exact ⟨_,h.binder,h.use⟩⟩
  refine ⟨⟨_,_,w⟩,?_⟩
  intro i empty
  have valid := CompiledForkCells.valid_lookup fork
  obtain ⟨v,hv⟩ := CompiledForkCells.populated valid i
  have leaf := CompiledForkCells.valid_arm valid i v hv
  have mark := CompiledForkBeta.mark_stamp _ base _ leaf
  have mem : v ∈ groups w i := NestedSpreadSourceHistory.mem_uses.mpr
    ⟨SourceMarkWords.address_mem mark,by simpa [w,CompiledForkBeta.stamp_erase] using leaf,
      _,mark,by rw [ForkChainLabels.absolute_arm]; exact List.mem_map.mpr ⟨v,hv,by simp [base,h.fn]⟩⟩
  change groups w i = [] at empty
  simp [empty] at mem

structure Probe where
  moves : List Addr
  event : Addr

/-- Try the supplied finite source history first. An empty observation
    falls back to the marked beta at compilation, also read from its four
    cells. Both results are computed without consulting a physical key. -/
def queryWith (observe : Site → Probe) (r : RefState) (p n : Nat) : Option Bool := do
  let m ← locate r p n
  let t ← r.source?
  let x := observe m
  answerAt m t x.moves x.event <|> answerAt m t [] m.cut

theorem query_agrees (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (observe : Site → Probe) : queryWith observe r p n = SpreadCopyMeeting.query r p n := by
  cases found : locate r p n with
  | none => simp [queryWith,SpreadCopyMeeting.query,found]
  | some m =>
    have seed := (at_iff (moves := []) (event := m.cut) ct pre found).mpr ⟨rfl,canonical ct pre found⟩
    rw [SpreadCopyMeeting.answer ct pre found]
    simp only [queryWith,found,RefState.source_of_steps ct pre]
    cases obs : answerAt m t (observe m).moves (observe m).event with
    | none => simpa [obs] using seed
    | some v =>
      obtain ⟨rfl,_⟩ := (at_iff ct pre found).mp obs
      simp [obs]

end S8S10.PortOrigin.SpreadCopyDevelopment
