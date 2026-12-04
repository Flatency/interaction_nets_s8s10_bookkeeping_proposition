import S8S10.ReturnPortAgreement

namespace S8S10.PortOrigin.ReturnCutExposure

open Source (Addr subtermAt)
open Development (Mark)
open BodyReturnDomain (Focus)
open MultiOwnerBodyReturn (fromKey)
open LampingSocketAccess (sourceCut)
open AffineReturnPorts (sites)
open LampingCommonCut (Ports)

/-- The common cut is recovered separately at each of the four auxiliary
    ports, even if the body only contains captured variables. -/
theorem common_iff (p : Ports) : p.commonCut t = some c ↔ ∀ b,
    sourceCut t (p.pos.get b) = some c ∧ sourceCut t (p.neg.get b) = some c := by
  cases h : sourceCut t p.pos.first with
  | none => simp [Ports.commonCut,h,Bool.forall_bool,Branches.get]
  | some a =>
    simp only [Bool.forall_bool]
    change p.commonCut t = some c ↔ (sourceCut t p.pos.first = some c ∧ sourceCut t p.neg.first = some c) ∧
      sourceCut t p.pos.second = some c ∧ sourceCut t p.neg.second = some c
    by_cases good : (sourceCut t p.pos.second == some a &&
        (sourceCut t p.neg.first == some a && sourceCut t p.neg.second == some a)) = true
    · obtain ⟨sec,l,r⟩ := (by simpa [Bool.and_eq_true] using good :
          sourceCut t p.pos.second = some a ∧ sourceCut t p.neg.first = some a ∧ sourceCut t p.neg.second = some a)
      simp [Ports.commonCut,h,sec,l,r,guard]
    · constructor
      · intro no
        have bad : ¬ (sourceCut t p.pos.second = some a ∧ sourceCut t p.neg.first = some a ∧ sourceCut t p.neg.second = some a) := by
          simpa using good
        have miss : p.commonCut t = none := by simp [Ports.commonCut,h,guard,bad]
        simp [miss] at no
      · rintro ⟨⟨first,l⟩,sec,r⟩
        cases Option.some.inj (h.symm.trans first)
        simp [sec,l,r] at good

theorem cuts (hit : InputGraphSocketBindings.exposure t g k = some e) (b : Bool) :
    sourceCut t (e.ports.pins.pos.get b) = some e.cut ∧ sourceCut t (e.ports.pins.neg.get b) = some e.cut := by
  obtain ⟨w,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨c,atC,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨u,_,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  exact (common_iff w.pins).mp atC b

private theorem mark_eq (h : m.origin = a) (raw : m.copies = []) : m = (⟨a,[]⟩ : Mark) := by
  cases m; simp_all

/-- From one real arm of the source cut, recover the actual redex whose
    function is the caller and whose argument contains the decoded lambda.
    Binding and address membership, rather than a four-port table, identify it. -/
theorem direct {f : Focus} (lex : FrozenRequestBinding.SourceUses t f.row)
    (cut : sourceCut t pin = some c) (use_ : pin.uses = sites f.row i)
    (body : pin.focus = [f.owner.origin ++ [.body]]) (caller : f.row.caller.copies = [])
    (owner : f.owner.copies = []) : InitialBodyReturn.Direct t f c := by
  obtain ⟨⟨fn,arg,redex⟩,nonempty,used,_,below⟩ := LampingSocketAccess.cut_lexical cut
  obtain ⟨a,inside⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨m,member,origin⟩ := List.mem_map.mp (show a ∈ sites f.row i from use_ ▸ inside)
  have atFn := Option.some.inj ((lex i m member).2.symm.trans (origin ▸ used a inside))
  have inArg := List.isPrefixOf_iff_prefix.mp (below _ (body ▸ List.mem_singleton_self _))
  rcases List.prefix_concat_iff.mp inArg with same | ⟨host,path⟩
  · have end_ := congrArg List.reverse same
    simp at end_
  · exact ⟨fn,arg,host,redex,mark_eq atFn caller,mark_eq path.symm owner⟩

theorem source_body (input : Readback.graphInput? (graphOf g) = some t) (hit : fromKey t g k = some f) :
    subtermAt t (f.owner.origin ++ [.body]) = some f.body :=
  (LampingProjection.descend (FrozenRequestBinding.focus input hit).2.2.2 [.body]).trans (by simp [subtermAt])

/-- Both readers have an observation at precisely the same source beta.
    No suffix, copied binder, or terminal term is supplied by the caller. -/
theorem report_at_cut (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (hit : fromKey t g k = some f) (fire : FiniteSourceHistory.step (FiniteSourceHistory.initial t) c = some u)
    (atC : InitialBodyReturn.Direct t f c) :
    MultiOwnerBodyReturn.reports t g k [c] (VariablePortReference.observe (MultiOwnerBodyReturn.ports f) u) := by
  obtain ⟨_,atU,report⟩ := InitialBodyReturn.direct_report ct input hit atC
  cases Option.some.inj (atU.symm.trans fire)
  exact report

end S8S10.PortOrigin.ReturnCutExposure
