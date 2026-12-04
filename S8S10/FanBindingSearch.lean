import S8S10.FrozenFanWindow
import S8S10.DynamicBinderSearch

namespace S8S10.PortOrigin.FanBindingSearch

open FiniteSourceHistory (initial run findScript)

def searchFrozen (r : RefState) (p n fuel : Nat) := do
  let d ← FrozenFanContact.locate r p n
  let t ← r.source?
  findScript (fun s => (BindingChoice.select (d.cell s)).isSome) fuel (initial t)

theorem sound (hit : searchFrozen r p n k = some moves) :
    moves.length ≤ k ∧ FrozenFanContact.query r p n moves = some true := by
  obtain ⟨d,site,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨t,src,found⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨len,s,path,selected⟩ := FiniteSourceHistory.findScript_sound found
  obtain ⟨b,choice⟩ := Option.isSome_iff_exists.mp selected
  have ann := FrozenFanContact.choice ((BindingChoice.select_eq_some_iff ..).mp choice).1
  exact ⟨len,by simp [FrozenFanContact.query,site,src,path,ann]⟩

theorem complete (hit : FrozenFanContact.query r p n moves = some b) (bound : moves.length ≤ k) :
    (searchFrozen r p n k).isSome = true := by
  obtain ⟨d,site,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨t,src,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨s,path,chosen⟩ := Option.bind_eq_some_iff.mp rest
  simpa [searchFrozen,site,src] using FiniteSourceHistory.findScript_complete
    (test := fun s => (BindingChoice.select (d.cell s)).isSome) bound path (Option.isSome_iff_exists.mpr ⟨b,chosen⟩)

def Covered (r : RefState) (p n : Nat) := ∃ moves, FrozenFanContact.query r p n moves = some true

def extend (remaining : Paired) : Paired := fun r p n => Covered r p n ∨ remaining r p n

theorem agreement (ct : t.Closed) (pre : Schedule.Steps (RefStep prior) k (refInit A t) r) (hit : Covered r p n) :
    HistoryOracle.LiveFan r p n ∧ FrontCopyFanHistory.compareRequests r p n = true := by
  obtain ⟨moves,h⟩ := hit
  obtain ⟨_,site,_⟩ := Option.bind_eq_some_iff.mp h
  exact FrozenFanContact.physical_choice ct pre site

private theorem disjoint (hit : FrozenFanContact.locate r p n = some d) :
    ¬ DynamicBinderSpec.Covered r p n := by
  rintro ⟨ms,b,h⟩
  simp [DynamicBinderMeeting.query,FrozenFanContact.exclusive hit] at h

noncomputable def support (r : RefState) (p n : Nat) : Option Bool :=
  open Classical in DynamicBinderSpec.support r p n <|> (if Covered r p n then some true else none)

def answer (r : RefState) (p n k : Nat) : Option Bool :=
  (DynamicBinderSearch.search r p n k).map (fun _ => false) <|> (searchFrozen r p n k).map (fun _ => true)

def Witness (r : RefState) (p n : Nat) (moves : List Source.Addr) : Bool → Prop
  | false => DynamicBinderMeeting.query r p n moves = some false
  | true => FrozenFanContact.query r p n moves = some true

theorem answer_iff : answer r p n k = some b ↔ ∃ ms, ms.length ≤ k ∧ Witness r p n ms b := by
  cases old : DynamicBinderSearch.search r p n k with
  | some ms =>
    obtain ⟨bound,hit⟩ := DynamicBinderSearch.sound old
    constructor
    · intro ok
      obtain rfl : false = b := by simpa [answer,old] using ok
      exact ⟨ms,bound,hit⟩
    · rintro ⟨xs,_,q⟩
      cases b with
      | false => simp [answer,old]
      | true =>
        obtain ⟨d,site,_⟩ := Option.bind_eq_some_iff.mp q
        exact (disjoint site ⟨ms,false,hit⟩).elim
  | none =>
    constructor
    · intro ok
      simp only [answer,old,Option.map_none] at ok
      obtain ⟨ms,found,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact ⟨ms,sound found⟩
    · rintro ⟨ms,len,q⟩
      cases b with
      | false => simpa [old] using DynamicBinderSearch.complete q len
      | true =>
        obtain ⟨xs,found⟩ := Option.isSome_iff_exists.mp (complete q len)
        simp [answer,old,found]

theorem support_iff : support r p n = some b ↔ ∃ ms, Witness r p n ms b := by
  classical
  by_cases old : DynamicBinderSpec.Covered r p n
  · have absent : ¬ Covered r p n := by
      rintro ⟨ms,h⟩
      obtain ⟨d,hit,_⟩ := Option.bind_eq_some_iff.mp h
      exact disjoint hit old
    obtain ⟨ms,c,h⟩ := old
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,src,_⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := ((DynamicBinderMeeting.query_iff src).mp h).2
    have yes : DynamicBinderSpec.Covered r p n := ⟨ms,false,h⟩
    cases b with
    | false => simp [support,DynamicBinderSpec.support,yes,Witness,
        show ∃ ms, DynamicBinderMeeting.query r p n ms = some false from ⟨ms,h⟩]
    | true => simpa [support,DynamicBinderSpec.support,yes,Witness,Covered] using absent
  · have noneComm : ¬ ∃ ms, DynamicBinderMeeting.query r p n ms = some false :=
      fun ⟨ms,h⟩ => old ⟨ms,false,h⟩
    cases b <;> by_cases ann : Covered r p n <;>
      simp_all [support,DynamicBinderSpec.support,Witness,Covered]

/-- A reachable marked source redex, together with the actual producer
    description at the two principals. No selector or physical answer
    occurs in either alternative. -/
def SourceWindow (r : RefState) (p n : Nat) (s : Development.Marked) : Bool → Prop
  | false => ∃ d, DynamicBinderMeeting.Tracks r p n d ∧ d.Exposed s
  | true => ∃ d, FrozenFanContact.locate r p n = some d ∧ FrozenFanContact.Exposed d s

theorem witness_iff (src : r.source? = some t) :
    Witness r p n moves b ↔ ∃ s, run (initial t) moves = some s ∧ SourceWindow r p n s b := by
  cases b with
  | false =>
    rw [Witness,DynamicBinderMeeting.query_iff src]
    exact ⟨fun ⟨⟨d,s,atSite,path,obs⟩,_⟩ => ⟨s,path,d,atSite,obs⟩,
      fun ⟨s,path,d,atSite,obs⟩ => ⟨⟨d,s,atSite,path,obs⟩,rfl⟩⟩
  | true =>
    rw [Witness,FrozenFanContact.source_iff src]
    exact ⟨fun ⟨⟨d,s,atSite,path,obs⟩,_⟩ => ⟨s,path,d,atSite,obs⟩,
      fun ⟨s,path,d,atSite,obs⟩ => ⟨⟨d,s,atSite,path,obs⟩,rfl⟩⟩

theorem support_window (src : r.source? = some t) :
    support r p n = some b ↔
      ∃ s, FiniteSourceHistory.Reach (initial t) s ∧ SourceWindow r p n s b := by
  rw [support_iff]
  constructor
  · rintro ⟨ms,yes⟩
    obtain ⟨s,path,seen⟩ := (witness_iff src).mp yes
    exact ⟨s,FiniteSourceHistory.reach_of_run path,seen⟩
  · rintro ⟨s,path,seen⟩
    obtain ⟨ms,legal⟩ := path.exists_run
    exact ⟨ms,(witness_iff src).mpr ⟨s,legal,seen⟩⟩

end S8S10.PortOrigin.FanBindingSearch
