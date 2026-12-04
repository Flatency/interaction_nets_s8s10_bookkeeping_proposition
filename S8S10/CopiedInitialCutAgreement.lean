import S8S10.CopiedReturnDecisions
import S8S10.ReturnRequestGroups

namespace S8S10.PortOrigin.CopiedInitialCutAgreement

open Source (Addr)
open SocketCausality (Tree groups socket)
open DynamicBinderPorts (Fork)
open DynamicCopySockets (Pin pin request reorder)
open PropagatedSocket (Socket)

/-- When the causal traversal reaches an original fork, a successful binary
    request forces its selected group to consist of one original use. -/
theorem request_group (read : request g tree = some f) (group : groups g tree b = some xs) :
    xs = [(f.uses.get b).origin] := by
  induction tree generalizing f b xs with
  | input obj =>
    cases obj with
    | application | lambda => contradiction
    | fork owner divider =>
      obtain ⟨label,decoded,last⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨l,hl,more⟩ := Option.bind_eq_some_iff.mp decoded
      split at more <;> try contradiction
      obtain ⟨r,hr,done_⟩ := Option.bind_eq_some_iff.mp more
      split at done_ <;> try contradiction
      cases done_
      cases last
      cases b
      · exact Option.some.inj (group.symm.trans hl)
      · exact Option.some.inj (group.symm.trans hr)
  | output a slot pos neg ih ij =>
    obtain ⟨⟨left,aux,bs⟩,layout,prior⟩ := Option.bind_eq_some_iff.mp group
    simp only [request,layout] at read
    cases left with
    | false =>
      obtain ⟨f',found,rfl⟩ := Option.map_eq_some_iff.mp read
      have old := ij (f := f') (b := bs.get b) found prior
      cases b <;> exact old
    | true =>
      obtain ⟨f',found,rfl⟩ := Option.map_eq_some_iff.mp read
      have old := ih (f := f') (b := bs.get b) found prior
      cases b <;> exact old

/-- The use coordinate of a dynamic pin agrees with the complete static
    group whenever both operations succeed. -/
theorem pin_group (found : pin g tree b = some d) (group : groups g tree b = some xs) :
    xs = [d.use.origin] := by
  cases tree with
  | input => contradiction
  | output a slot pos neg =>
    obtain ⟨⟨left,aux,bs⟩,layout,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨f,req,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨obj,path⟩,_,last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    simp only [groups,layout] at group
    cases left <;> exact request_group req group

private theorem ordinary_groups (found : LampingCommonCut.ports g k = some ports) (b : Bool) :
    groups g k.1 b = some (ports.pos.get b).uses ∧ groups g k.2 b = some (ports.neg.get b).uses := by
  obtain ⟨_,pos,h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,neg,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨_,p,more⟩ := Option.bind_eq_some_iff.mp pos
  obtain ⟨_,p',last⟩ := Option.bind_eq_some_iff.mp more
  cases last
  obtain ⟨_,n,more⟩ := Option.bind_eq_some_iff.mp neg
  obtain ⟨_,n',last⟩ := Option.bind_eq_some_iff.mp more
  cases last
  cases b
  · exact ⟨ReturnRequestGroups.socket_groups p,ReturnRequestGroups.socket_groups n⟩
  · exact ⟨ReturnRequestGroups.socket_groups p',ReturnRequestGroups.socket_groups n'⟩

/-- Both roles of the initial-cut decoder obtain uses from the causal group
    at each auxiliary. Binder pins change which endpoint a focus designates. -/
theorem window_groups (found : LampingBinderCut.window g k = some w) (b : Bool) :
    groups g k.1 b = some (w.pins.pos.get b).uses ∧ groups g k.2 b = some (w.pins.neg.get b).uses := by
  unfold LampingBinderCut.window at found
  split at found
  · cases found
    exact ordinary_groups (by assumption) b
  · obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨ps,binder,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨q,n,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨q',n',last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    have pg : ∀ j, groups g k.1 j = some (ps.get j).uses := by
      cases eq : k.1 with
      | input obj => rw [eq] at binder; contradiction
      | output act slot pos neg =>
        rw [eq] at binder
        cases pos with
        | output => contradiction
        | input obj =>
          cases obj with
          | fork | application => contradiction
          | lambda path =>
            obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp binder
            obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
            split at rest <;> try contradiction
            obtain ⟨l,hl,rest⟩ := Option.bind_eq_some_iff.mp rest
            obtain ⟨r,hr,last⟩ := Option.bind_eq_some_iff.mp rest
            cases last
            intro j
            cases j <;> assumption
    cases b
    · exact ⟨pg false,ReturnRequestGroups.socket_groups n⟩
    · exact ⟨pg true,ReturnRequestGroups.socket_groups n'⟩

private theorem comm_bits {test : Bool → Bool → Bool}
    (sel : BindingChoice.select (fun i j => some (if test i j then [()] else [])) = some false)
    (i j : Bool) : test i j = true := by
  have yes := ((((BindingChoice.select_eq_some_iff ..).mp sel).2 false).mpr rfl i j).mp (Patch.supports_comm i j)
  cases h : test i j with
  | false => simp [BindingChoice.binding,h] at yes
  | true => rfl

/-- Every COMM answer of the initial-cut query requires a common use in
    every pair of auxiliary groups. This holds for both window roles. -/
theorem initial_comm_uses (old : InitialCutDecision.query t g k = some false) :
    ∃ w, LampingBinderCut.window g k = some w ∧ ∀ i j,
      ∃ a ∈ (w.pins.pos.get i).uses, a ∈ (w.pins.neg.get j).uses := by
  obtain ⟨w,found,tail⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨_,_,sel⟩ := Option.bind_eq_some_iff.mp tail
  refine ⟨w,found,fun i j => ?_⟩
  cases role : w.positive with
  | subtree =>
    rw [role] at sel
    exact (ReturnGroupedCutWires.support_iff.mp (comm_bits sel i j)).1
  | binder =>
    rw [role] at sel
    exact (InitialBinderCutSupport.support_iff.mp (comm_bits sel i j)).1

/-- An initial-cut COMM excludes every complete copied-producer report,
    including reports that select no patch. Its first negative group cannot
    intersect the two distinct positive singleton groups. -/
theorem no_copied_report (old : InitialCutDecision.query t g k = some false) :
    ¬ CopiedProducerReports.reports t g k xs rows := by
  intro read
  obtain ⟨w,window,overlap⟩ := initial_comm_uses old
  obtain ⟨lo,hlo⟩ := Option.isSome_iff_exists.mp (CopiedPinSeparation.pins_defined read false false).1
  obtain ⟨hi,hhi⟩ := Option.isSome_iff_exists.mp (CopiedPinSeparation.pins_defined read true false).1
  obtain ⟨neg,hn⟩ := Option.isSome_iff_exists.mp (CopiedPinSeparation.pins_defined read false false).2
  have col := pin_group hn (window_groups window false).2
  have same {b : Bool} {d : Pin} (found : pin g k.1 b = some d) : d.use.origin = neg.use.origin := by
    simpa [pin_group found (window_groups window b).1,col] using overlap b false
  exact CopiedPinOrigins.pin_origins hlo hhi ((same hlo).trans (same hhi).symm)

theorem no_witness (old : InitialCutDecision.query t g k = some false) :
    ¬ CopiedReturnDecisions.Witness t g k := by
  rintro ⟨_,_,read,_⟩
  exact no_copied_report old read

end S8S10.PortOrigin.CopiedInitialCutAgreement
