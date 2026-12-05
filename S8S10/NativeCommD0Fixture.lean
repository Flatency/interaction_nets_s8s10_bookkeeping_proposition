import S8S10.NativeCommBodyFixture
import S8S10.PortHistoryDecoder

namespace S8S10.PortOrigin.NativeCommD0Fixture
open NativeCommBodyFixture (key sockets)
open NativeAnnLastWitness (source s0 s4)

/-- The exact actual producer pair has no prior positive COMM spine.
Its unique history plan is the initial body/body window. -/
theorem history_decoded : PortHistoryDecoder.decode s0.net key = some (.start (.body sockets)) := rfl

/-- No source history, including partially observed ones, gives an extra
crossing at this real contact. This is the original PortHistory relation. -/
theorem no_extra_cross :
    ¬ PositiveReportSupport.OffDiagonal
      (PortHistory.reports PortHistory.sourceRead PortHistoryDecoder.decode) source s0.net key := by
  rintro ⟨ps,rows,⟨plan,s,dec,h,emitted⟩,i,j,off,occupied⟩
  cases Option.some.inj (dec.symm.trans history_decoded)
  cases h with
  | start w legal =>
    rcases emitted with rfl | ⟨a,b,_,rfl⟩
    · obtain ⟨ws,read,nonempty⟩ := (Option.any_eq_true ..).mp occupied
      have actual := (SparseGroupedSource.observe_some.mp read).2.2
      obtain ⟨wire,mem⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using nonempty)
      exact NativeCommBodyFixture.no_cross_wire off wire ⟨ps,s,legal,actual ▸ mem⟩
    · obtain ⟨rfl,rfl,wire,mem⟩ := SparseBindingEvidence.single_binding.mp occupied
      exact NativeCommBodyFixture.no_cross_wire off wire ⟨ps,s,legal,mem⟩

end S8S10.PortOrigin.NativeCommD0Fixture
