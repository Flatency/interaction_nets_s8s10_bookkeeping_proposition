import S8S10.LampingReadingSpec
import S8S10.ResidualSocketAudit

namespace S8S10.PortOrigin.LampingReadingAudit

open Lamping
open LampingContactReadings (Table Report Observed Allows)
open LampingPrefixMeaning (Fits)
open ProducerBindingTransport (Key key)
open LampingProjection (address)
open FiniteSourceHistory (initial step)

private def initialRows (t : Term) (g : Net Tag) (pair : Key) : Option Table := do
  let pins ← LampingCommonCut.ports g pair
  let cut ← pins.commonCut t
  return pins.rows t (← step (initial t) cut)

private def candidates (t : Term) (g : Net Tag) (pair : Key) (ps : List Lambda.Path) : List (Option Table) :=
  [LampingPrefixObservation.observe t g pair ps,initialRows t g pair,
   (LampingCommonCut.ports g pair).bind fun pins => LampingResidualSockets.observe t pins ps,
   match ps with | cut :: moves => LampingLinearPrefix.observe t g pair cut moves | [] => none]

private theorem candidates_sound (ct : t.Closed) (legal : LampingContactAudit.Legal t ps)
    (h : some xs ∈ candidates t g pair ps) : Report t g pair xs := by
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with direct | first | moved | rebased
  · obtain ⟨_,past,whole,rfl⟩ := legal
    obtain ⟨s,read⟩ := (LampingPrefixObservation.observe_iff ct whole).mp direct.symm
    exact .producers whole read
  · obtain ⟨pins,hp,rest⟩ := Option.bind_eq_some_iff.mp first.symm
    obtain ⟨cut,hc,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨u,fire,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact .initialCut hp hc fire
  · obtain ⟨pins,hp,read⟩ := Option.bind_eq_some_iff.mp moved.symm
    exact .relocated ⟨pins,hp,ps,legal,read⟩
  · cases ps with
    | nil => contradiction
    | cons cut ps => exact .linear ⟨cut,ps,legal,rebased.symm⟩

/-- One off-diagonal is enough to propose a bit. The separate audit
    checks the other off-diagonal, both diagonals and all other readings. -/
def propose (xs : Table) : Option Bool :=
  ((xs false true) <|> xs true false).map List.isEmpty

private theorem excludes (hit : propose xs = some d) (fits : Fits xs e) : e = d := by
  have side {i j : Bool} {ws : List (Source.Addr × Source.Addr)} (ne : i ≠ j) (eq : xs i j = some ws) :
      e = ws.isEmpty := by
    have h := fits i j (by simp [eq])
    cases e <;> cases ws <;> simp_all [Patch.supports_ann,Patch.supports_comm,BindingChoice.binding]
  cases l : xs false true with
  | some ws => exact (side (by decide) l).trans (by simpa [propose,l] using hit)
  | none =>
    cases h : xs true false with
    | none => simp [propose,l,h] at hit
    | some ws => exact (side (by decide) h).trans (by simpa [propose,l,h] using hit)

private def beforeOK (t : Term) (g : Net Tag) (pair : Key) (d : Bool) (ps : List Lambda.Path) (s : Development.Marked) :=
  (LampingPrefixObservation.stageAt t g pair ps s).all fun st => decide (Fits (st.cells g pair) d)

def audit (t : Term) (g : Net Tag) (pair : Key) (d : Bool) (fuel : Nat) : Bool :=
  let owners := LampingPrefixSearch.requests g pair
  (initialRows t g pair).all (fun xs => decide (Fits xs d)) &&
    ((LampingCommonCut.ports g pair).all (fun pins => ResidualSocketAudit.audit pins d fuel (initial t)) &&
    (owners.all (fun ws => LampingPrefixSearch.audit ws (beforeOK t g pair d) fuel [] (initial t)) &&
     (owners.isNone || LampingLinearPrefix.audit t g pair d fuel)))

theorem audit_sound (ok : audit t g pair d fuel = true) (h : Report t g pair xs) : Fits xs d := by
  simp only [audit,Bool.and_eq_true] at ok
  obtain ⟨one,moved,before,linear⟩ := ok
  cases h with
  | producers whole read =>
    obtain ⟨ran,p,u,q,z,hit,more⟩ := read
    obtain ⟨needed,owners,_⟩ := LampingPrefixSearch.event_words hit
    simp only [owners,Option.all_some] at before
    have pass := LampingPrefixSearch.all_prefixes owners before ran hit
    have orig := LampingPrefixObservation.of_reads ⟨ran,p,u,q,z,hit,more⟩
    obtain ⟨st,found,rfl⟩ := Option.map_eq_some_iff.mp orig
    simp only [LampingPrefixObservation.stage,ran,Option.bind_some,bind] at found
    simpa [beforeOK,found] using pass
  | initialCut hp hc step => simpa [initialRows,hp,hc,step] using one
  | relocated h =>
    obtain ⟨pins,found,_⟩ := h
    simp only [found,Option.all_some] at moved
    exact ResidualSocketAudit.sound found moved ⟨_,found,‹_›⟩
  | linear h =>
    apply LampingLinearPrefix.audit_sound (fuel := fuel) _ _ h
    obtain ⟨_,_,_,found⟩ := h
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨st,stage,_⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨pr,ev,_⟩ := Option.bind_eq_some_iff.mp stage
    obtain ⟨_,req,_⟩ := LampingPrefixSearch.event_words ev
    simpa [req] using linear

/-- Scripts locate a distinguishing cell. They do not limit the source
    histories on which the inferred bit must preserve every resolved cell. -/
def check (t : Term) (g : Net Tag) (pair : Key) (fuel : Nat) (scripts : List (List Lambda.Path)) : Option Bool := do
  let d ← scripts.findSome? fun ps => (candidates t g pair ps).findSome? (fun x => x.bind propose)
  guard (audit t g pair d fuel)
  return d

theorem exact_choice (ct : t.Closed) (legal : ∀ ps ∈ scripts, LampingContactAudit.Legal t ps)
    (named : key r p n = some pair) (ok : check t r.initialNet pair fuel scripts = some d) :
    ∀ e, Allows t r p n e ↔ e = d := by
  obtain ⟨val,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  have pass : audit t r.initialNet pair val fuel = true := by
    apply Classical.byContradiction
    intro h
    simp [h,guard,bind,failure] at rest
  have eq : val = d := by simpa [pass,guard] using rest
  subst val
  obtain ⟨ps,mem,atPast⟩ := List.exists_of_findSome?_eq_some read
  obtain ⟨tab,entry,hit⟩ := List.exists_of_findSome?_eq_some atPast
  obtain ⟨xs,rfl,proposed⟩ := Option.bind_eq_some_iff.mp hit
  have seen : Observed t r p n xs := ⟨pair,named,candidates_sound ct (legal ps mem) entry⟩
  intro e
  refine ⟨fun allowed => excludes proposed (allowed _ seen),?_⟩
  rintro rfl ys ⟨other,k,rep⟩
  cases Option.some.inj (named.symm.trans k)
  exact audit_sound pass rep

theorem determines (ct : t.Closed) (legal : ∀ ps ∈ scripts, LampingContactAudit.Legal t ps)
    (full : Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests) fs (refInit A t) z)
    (stop : Schedule.Terminal (RefStep FrontCopyFanHistory.compareRequests) z)
    (passed : LampingContactAudit.checkTraceWith (fun g pair => check t g pair fuel scripts) fs = true) :
    LampingReadingSpec.Determines t (refInit A t) FrontCopyFanHistory.compareRequests := by
  intro k r p n pre live
  obtain ⟨pair,named,hit⟩ := LampingContactAudit.all_live ct full stop passed pre live
  exact exact_choice ct legal named hit

end S8S10.PortOrigin.LampingReadingAudit
