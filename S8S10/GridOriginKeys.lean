import S8S10.GridOriginRequests
import S8S10.LineageLexicalRoots
import S8S10.FanDescriptorOrigins
import S8S10.RepeatedCommBudget

namespace S8S10.PortOrigin.GridOrigin

open RepeatedGridPorts (End matchesAt outerRequest)
open RepeatedBinderPorts (fBinder xBinder)
open ResidualRequests (Descriptor)
open Schedule (Steps)

private def Owned (prior : Nat → Option Descriptor) : Prop :=
  ∀ i d, prior i = some d → d.base.owner = fBinder.origin →
    d.owner = .source fBinder.origin

private theorem initial (mode : Machine) : Owned (mode.log []) := by
  intro i d hit base
  cases mode <;> obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit <;> exact congrArg _ base

private def newborn : Machine → Descriptor → Descriptor → Nat → Option Descriptor
  | .grouped => ResidualRequests.born
  | .frontCopy => FrontCopyFanHistory.born

private theorem copied_base (outer inner : Descriptor) (side : Bool) :
    (outer.copied inner side).base = inner.base := by
  unfold Descriptor.copied
  split <;> rfl

private theorem born_owned (p n : Descriptor)
    (hp : p.base.owner = fBinder.origin → p.owner = .source fBinder.origin)
    (hn : n.base.owner ≠ fBinder.origin)
    (hit : newborn mode p n slot = some d) (base : d.base.owner = fBinder.origin) :
    d.owner = .source fBinder.origin := by
  cases mode with
  | grouped =>
    change ResidualRequests.born p n slot = some d at hit
    unfold ResidualRequests.born at hit
    split at hit <;> cases hit
    all_goals first | exact hp base | exact False.elim (hn ((congrArg SourceForkRequests.Request.owner
      (copied_base ..)).symm.trans base))
  | frontCopy =>
    change FrontCopyFanHistory.born p n slot = some d at hit
    unfold FrontCopyFanHistory.born at hit
    split at hit <;> cases hit
    all_goals first | exact hp base | exact False.elim (hn base)

private theorem step {mode : Machine} {f : Frame} (hw : Owned (mode.log past))
    (cross : f.action.pairing = some false →
      ∀ n, mode.log past f.negativeId = some n → n.base.owner ≠ fBinder.origin) :
    Owned (mode.log (f :: past)) := by
  intro i d hit base
  cases mode <;> simp only [Machine.log,ResidualRequests.history,FrontCopyFanHistory.history,
    ResidualRequests.advance,FrontCopyFanHistory.advance] at hit
  all_goals
    split at hit
    · split at hit
      · contradiction
      · exact hw _ _ hit base
    · split at hit
      · contradiction
      next paid =>
        obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨n,hn,born⟩ := Option.bind_eq_some_iff.mp h
        first
        | exact born_owned (mode := .grouped) p n (hw _ _ hp) (cross paid n hn) born base
        | exact born_owned (mode := .frontCopy) p n (hw _ _ hp) (cross paid n hn) born base
      · split at hit
        · obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hit
          exact hw _ p hp base
        · split at hit
          · obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp hit
            exact hw _ n hn base
          · contradiction

private def comm (f : Frame) := f.action.pairing == some false

private theorem delay {mode : Machine} {newer older : List Frame} (quiet : newer.filter comm = []) (old : Owned (mode.log older)) :
    Owned (mode.log (newer ++ older)) := by
  induction newer with
  | nil => exact old
  | cons f fs ih =>
    cases h : comm f with
    | true => simp [h] at quiet
    | false =>
      apply step (ih (by simpa [List.filter_cons,h] using quiet))
      intro yes
      simp [comm,yes] at h

private theorem of_label (mode : Machine) (pre : Steps (RefStep o) k RepeatedTrace.initial r)
    (live : (i,t) ∈ r.net.nodes) (fan : SoleFanAncestry.Fan t)
    (label : (Lineage.history RepeatedEveryPrefix.sourceInput r.past).lookup i = some l)
    (req : l.request = some q) :
    ∃ d, mode.atNode r i = some d ∧ d.base.owner = q.binder.origin ∧ d.base.cut = q.uses.second := by
  obtain ⟨a,hit,owner,cut⟩ := LineageLexicalRoots.repeated pre live fan label req
  cases mode with
  | grouped => exact ⟨a,hit,owner,cut⟩
  | frontCopy =>
    obtain ⟨f,hf,same⟩ := FanDescriptorOrigins.agree hit
    exact ⟨f,hf,same.base ▸ owner,same.base ▸ cut⟩

private theorem active_at (hit : RepeatedBinderPorts.matches r p n = true) :
    ActiveAt nativeSignature r.net p n .dupPos .dupNeg := by
  simp only [RepeatedBinderPorts.matches,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact hit.1.1

private theorem grid_active (hit : matchesAt r p n j = true) :
    ActiveAt nativeSignature r.net p n .dupPos .dupNeg := by
  simp only [matchesAt,Bool.and_eq_true,decide_eq_true_eq] at hit
  exact hit.1.1

/-- With at most one COMM in this history, the recognized crossing is that
    COMM. Its copied object has lexical root x, so every f descriptor still
    carries the original outer binder, including copies of travelling fronts. -/
theorem descriptors (mode : Machine) (pre : Steps (RefStep o) k RepeatedTrace.initial r)
    (budget : (r.past.filter fun f => f.action.pairing == some false).length ≤ 1)
    (seen : matchesAt r p n j = true) :
    ∃ a b, mode.atNode r p = some a ∧ mode.atNode r n = some b ∧
      a.owner = .source fBinder.origin ∧ b.owner = .source fBinder.origin ∧
      a.base.cut = RepeatedSource.siteF true ∧ b.base.cut = RepeatedSource.siteF true := by
  obtain ⟨later,f,older,eq,_,_,birth⟩ :=
    RepeatedGridPorts.traceUse_iff.mp (RepeatedGridPorts.births seen).1
  obtain ⟨_,pos,neg,bit,_,cross⟩ := fork_layout birth
  obtain ⟨_,_,start,fire⟩ := refFire_at_history pre eq
  have paid := comm_bit fire pos neg bit
  have on : comm f = true := by simp [comm,paid]
  change (r.past.filter comm).length ≤ 1 at budget
  rw [eq,List.filter_append,List.filter_cons_of_pos on,List.length_append,List.length_cons] at budget
  have before : older.filter comm = [] := List.length_eq_zero_iff.mp (by omega)
  have after : later.filter comm = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨_,_,_,original,_,rfl⟩ := RepeatedBinderPorts.requests cross
  obtain ⟨inner,hn,hx,_⟩ := of_label mode start (active_at cross).2.2.1 (.inr rfl) original rfl
  have hc : Owned (mode.log (f :: older)) := by
    apply step (by simpa using delay (mode := mode) (older := []) before (initial mode))
    intro _ d hd eqOwner
    rw [computed mode start] at hn
    have same := Option.some.inj (hn.symm.trans hd)
    subst d
    exact (show xBinder.origin ≠ fBinder.origin by decide) (hx.symm.trans eqOwner)
  have whole : Owned (mode.log r.past) := eq ▸ delay after hc
  obtain ⟨hp,hn⟩ := RepeatedGridPorts.labels seen
  obtain ⟨a,ha,oa,ca⟩ := of_label mode pre (grid_active seen).2.1 (.inl rfl) hp rfl
  obtain ⟨b,hb,ob,cb⟩ := of_label mode pre (grid_active seen).2.2.1 (.inr rfl) hn rfl
  refine ⟨a,b,ha,hb,whole p a ?_ oa,whole n b ?_ ob,ca,cb⟩
  · simpa only [← computed mode pre] using ha
  · simpa only [← computed mode pre] using hb

def outerKey : GroupedStackOrder.Key :=
  (.source fBinder.origin, RepeatedSource.siteF true)

def Machine.keyAt : Machine → RefState → Nat → Option GroupedStackOrder.Key
  | .grouped => ResidualRequests.keyAt
  | .frontCopy => FrontCopyFanHistory.keyAt

/-- The actual owner and cut of each endpoint are determined even when
    the prefix oracle is arbitrary, as long as it has used at most one COMM. -/
theorem keys (mode : Machine) (pre : Steps (RefStep o) k RepeatedTrace.initial r)
    (budget : (r.past.filter fun f => f.action.pairing == some false).length ≤ 1)
    (seen : matchesAt r p n j = true) :
    mode.keyAt r p = some outerKey ∧ mode.keyAt r n = some outerKey := by
  obtain ⟨a,b,ha,hb,oa,ob,ca,cb⟩ := descriptors mode pre budget seen
  cases mode <;> simp_all [Machine.keyAt,Machine.atNode,FrontCopyFanHistory.keyAt,
    ResidualRequests.keyAt,outerKey]

/-- On grouped-machine prefixes both descriptors identify the same outer
    source fork, and the physical request comparison selects ANN. -/
theorem grouped (pre : Steps (RefStep ResidualRequests.compareRequests) k RepeatedTrace.initial r)
    (seen : matchesAt r p n j = true) :
    ResidualRequests.keyAt r p = some outerKey ∧ ResidualRequests.keyAt r n = some outerKey ∧
      ResidualRequests.compareRequests r p n = true := by
  obtain ⟨hp,hn⟩ := keys .grouped pre (RepeatedCommBudget.grouped pre) seen
  change ResidualRequests.keyAt r p = _ at hp
  change ResidualRequests.keyAt r n = _ at hn
  exact ⟨hp,hn,by simp [ResidualRequests.compareRequests,hp,hn]⟩

/-- The copied-front rule gives the same two source keys on all of its
    own native prefixes exposing this grid. -/
theorem frontCopy (pre : Steps (RefStep FrontCopyFanHistory.compareRequests) k RepeatedTrace.initial r)
    (seen : matchesAt r p n j = true) :
    FrontCopyFanHistory.keyAt r p = some outerKey ∧ FrontCopyFanHistory.keyAt r n = some outerKey ∧
      FrontCopyFanHistory.compareRequests r p n = true := by
  obtain ⟨hp,hn⟩ := keys .frontCopy pre (RepeatedCommBudget.front pre) seen
  change FrontCopyFanHistory.keyAt r p = _ at hp
  change FrontCopyFanHistory.keyAt r n = _ at hn
  exact ⟨hp,hn,by simp [FrontCopyFanHistory.compareRequests,hp,hn]⟩

end S8S10.PortOrigin.GridOrigin
