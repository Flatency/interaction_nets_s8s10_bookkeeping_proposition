import S8S10.RepeatedSuffixAnn

namespace S8S10.PortOrigin.SeparatedBodyReportUnion
open GroupedRequestOrigins (Request History)
open ProducerBindingTransport (Key)

/-- Decoding exclusions for a pure grouped binder/body contact. These are
properties of the actual producer shapes, not constraints on legal reports. -/
structure Silent (t : Term) (g : Net Tag) (k : Key) : Prop where
  returned : MultiOwnerBodyReturn.fromKey t g k = none
  identity : IdentityCallerWindow.decode t g k = none
  native : NativeBinderSocketRead.decode t g k = none
  birth : BinderSocketBirth.decode t g k = none
  copied : DynamicCopySockets.pin g k.1 false = none
  window : LampingBinderCut.window g k = none
  input : InputGraphSocketBindings.exposure t g k = none
  residual : GroupedResidualPins.decode g k = none
  eager : EagerBodyPins.decode g k = none

/-- The full original union is cross-free whenever the real binder/body
fronts share a lexically separated request and all other geometries fail.
The request owner and object histories may have arbitrary nested copies.
Every finite source history and every incomplete report is covered. -/
theorem no_cross (closed : t.Closed) (silent : Silent t g k)
    (pos : FrozenSocketOrigins.locate g k.1 = some (.front (.node .lam hp) 0 q))
    (neg : FrozenSocketOrigins.locate g k.2 = some (.front (.node .lam hn) 1 q))
    (decoded : GroupedLambdaSockets.fromKey g k = some sockets)
    (history : PortHistoryDecoder.decode g k = some (.start (.body sockets)))
    (lexical : ∀ side use, use ∈ q.uses.get side → Source.binderAt t use = some binder)
    (separate : ∀ use ∈ q.uses.first, use ∉ q.uses.second) :
    ¬ PositiveReportSupport.OffDiagonal GeneralPortReference.raw t g k := by
  have sparse := NativeCommSourceGroups.from_key_no_partial_cross pos neg decoded lexical separate
  have no_returns : ∀ ps table, ¬ BinderReturnReference.returns t g k ps table := by
    intro ps table
    rintro ((⟨⟨f,found,_⟩,_⟩ | ⟨p,_,found,_⟩) | ⟨f,_,_,_,_,_,found,_⟩)
    · rw [silent.returned] at found; cases found
    · rw [silent.identity] at found; cases found
    · rw [silent.returned] at found; cases found
  rintro ⟨ps,table,((((((early|copied)|local_)|later)|body)|sp)|extra),i,j,off,occupied⟩
  · change BinderReturnReference.reports t g k ps table at early
    rcases early with (((native_|input_)|grouped)|ret)
    · rcases native_ with ⟨_,a,_,found,_⟩ | ⟨_,p,_,_,_,found,_⟩
      · rw [silent.native] at found; cases found
      · rw [silent.birth] at found; cases found
    · obtain ⟨_,_,found,_⟩ := input_
      rw [silent.input] at found; cases found
    · obtain ⟨socks,ans,_,found,_,seen,rfl⟩ := (GroupedSocketLamping.reports_iff closed).mp grouped
      cases Option.some.inj (decoded.symm.trans found)
      obtain ⟨pre,rest,s,rs,_,ran,loc,read⟩ := seen i
      obtain ⟨h,wire⟩ := (FirstForkCertificate.cell_iff loc read).mp occupied
      exact NativeCommSourceGroups.from_key_no_wire pos neg decoded lexical separate off _
        ⟨pre,s,ran,NativeCommD0Grouped.scoped_wire ran wire⟩
    · exact no_returns _ _ ret
  · exact CopiedReturnCalls.silent (j := false) (.inl silent.copied) copied
  · obtain ⟨_,_,_,_,found,_⟩ := local_
    rw [silent.window] at found; cases found
  · obtain ⟨_,_,found,_⟩ := later
    rw [silent.residual] at found; cases found
  · obtain ⟨_,_,_,_,_,found,_⟩ := body
    rw [silent.eager] at found; cases found
  · exact sparse ⟨ps,table,sp,i,j,off,occupied⟩
  · obtain ⟨plan,s,dec,h,emitted⟩ := extra
    cases Option.some.inj (dec.symm.trans history)
    cases h with
    | start w legal =>
      rcases emitted with rfl | ⟨a,b,_,rfl⟩
      · obtain ⟨ws,read,nonempty⟩ := (Option.any_eq_true ..).mp occupied
        have actual := (SparseGroupedSource.observe_some.mp read).2.2
        obtain ⟨wire,mem⟩ := List.isEmpty_eq_false_iff_exists_mem.mp (by simpa using nonempty)
        exact NativeCommSourceGroups.from_key_no_wire pos neg decoded lexical separate off wire
          ⟨ps,s,legal,actual ▸ mem⟩
      · obtain ⟨rfl,rfl,wire,mem⟩ := SparseBindingEvidence.single_binding.mp occupied
        exact NativeCommSourceGroups.from_key_no_wire pos neg decoded lexical separate off wire ⟨ps,s,legal,mem⟩
end S8S10.PortOrigin.SeparatedBodyReportUnion
