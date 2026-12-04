import S8S10.CofinalSourceCoverage

namespace S8S10.PortOrigin.ExecutableProducerSchedule

open FrontCopyFanHistory (compareRequests)
open CofinalProducerSchedules (Prefix Extends Includes Horizon)
open ProducerScheduleCoverage (Event events)
open Schedule (Trace)
open NativeCoverageTree (next next_fire)
open FiniteScheduleEnumeration (prefixes mem_prefixes_iff)

private instance : DecidableEq ProducerHistoryMachine.Node := fun a b => by
  cases a with
  | manager _ m => exact nomatch m
  | core t x =>
    cases b with
    | manager _ m => exact nomatch m
    | core u y => simp only [Cell.core.injEq]; infer_instance

private instance : DecidableEq Event := fun a b => by
  cases a; cases b
  simp only [ProducerEventDiamond.Event.mk.injEq]
  infer_instance

/-- Remove exactly one copy of each requested event. -/
def containsAll [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | e :: es, seen => decide (e ∈ seen) && containsAll es (seen.erase e)

theorem containsAll_iff [DecidableEq α] (es seen : List α) :
    containsAll es seen = true ↔ ∃ extra, seen.Perm (es ++ extra) := by
  induction es generalizing seen with
  | nil => exact ⟨fun _ => ⟨seen,.refl _⟩,fun _ => rfl⟩
  | cons e es ih =>
    rw [containsAll,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨mem,extra,perm⟩
      exact ⟨extra,(List.perm_cons_erase mem).trans (perm.cons e)⟩
    · rintro ⟨extra,perm⟩
      have mem := perm.mem_iff.mpr (List.mem_cons_self : e ∈ e :: (es ++ extra))
      exact ⟨mem,extra,by simpa using perm.erase e⟩

private def frame (a : Prefix A t) (m : PortOrigin.Trace.Move) :=
  frameOf compareRequests a.last m.i m.j m.a m.b

private def push (a : Prefix A t) (m : PortOrigin.Trace.Move) (hm : m ∈ First.moves a.last.net) : Prefix A t :=
  ⟨a.frames ++ [frame a m], next compareRequests a.last m, a.path.append (.cons (next_fire hm) .nil)⟩

private theorem refl_ext (a : Prefix A t) : Extends a a := ⟨[],.nil,by simp⟩

private theorem push_ext (a : Prefix A t) (m : PortOrigin.Trace.Move) (hm : m ∈ First.moves a.last.net) :
    Extends a (push a m hm) := ⟨[frame a m],.cons (next_fire hm) .nil,rfl⟩

/-- Test the current prefix before exploring its successors. The current
    event list is cached so extending the search only decodes one new frame. -/
private def seek (want : List Event) (a : Prefix A t) (seen : List Event) : Nat → Option (Prefix A t)
  | 0 => if containsAll want seen then some a else none
  | h+1 => if containsAll want seen then some a else
      (First.moves a.last.net).attach.findSome? fun m =>
        seek want (push a m.val m.property) (seen ++ events a.last.past [frame a m.val]) h

private theorem push_seen (a : Prefix A t) (m : PortOrigin.Trace.Move) (hm : m ∈ First.moves a.last.net) :
    events [] a.frames ++ events a.last.past [frame a m] = events [] (push a m hm).frames :=
  (NativeProducerJoin.events_append a.path [frame a m]).symm

private theorem seek_sound (cache : seen = events [] a.frames)
    (found : seek want a seen h = some b) : Extends a b ∧
    (∃ extra, (events [] b.frames).Perm (want ++ extra)) ∧ b.frames.length ≤ a.frames.length + h := by
  induction h generalizing a seen with
  | zero =>
    unfold seek at found
    split at found <;> try contradiction
    cases found
    exact ⟨refl_ext _,(containsAll_iff ..).mp (cache ▸ ‹_›),Nat.le_refl _⟩
  | succ h ih =>
    unfold seek at found
    split at found
    · cases found
      exact ⟨refl_ext _,(containsAll_iff ..).mp (cache ▸ ‹_›),Nat.le_add_right _ _⟩
    · obtain ⟨m,_,hit⟩ := List.exists_of_findSome?_eq_some found
      obtain ⟨ext,inc,len⟩ := ih (cache ▸ push_seen a m.val m.property) hit
      refine ⟨CofinalProducerSchedules.trans (push_ext ..) ext,inc,?_⟩
      simp only [push,List.length_append,List.length_singleton] at len
      omega

private theorem seek_complete {a : Prefix A t} {fs : List Frame} (cache : seen = events [] a.frames)
    (path : Trace (RefFire compareRequests) fs a.last u) (len : fs.length ≤ h)
    (fits : ∃ extra, (events [] (a.frames ++ fs)).Perm (want ++ extra)) :
    (seek want a seen h).isSome = true := by
  induction h generalizing a fs u seen with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp len)
    have yes := (containsAll_iff want seen).mpr (by simpa [cache] using fits)
    simp [seek,yes]
  | succ h ih =>
    by_cases already : containsAll want seen = true
    · simp [seek,already]
    · rw [seek,if_neg already,List.findSome?_isSome_iff]
      cases fs with
      | nil => exact (already ((containsAll_iff ..).mpr (by simpa [cache] using fits))).elim
      | cons f fs =>
        cases path with
        | cons edge tail =>
          obtain ⟨m,enabled,rfl,rfl⟩ := FiniteScheduleEnumeration.fire_iff.mp edge
          let site := (⟨m,enabled⟩ : {m // m ∈ First.moves a.last.net})
          refine ⟨site,List.mem_attach ..,?_⟩
          apply ih (a := push a m enabled) (cache ▸ push_seen a m enabled) tail (Nat.le_of_succ_le_succ len)
          simpa [push,frame,List.append_assoc] using fits

/-- Absorb one donor by searching at most its length beyond the current
    endpoint. In particular, a donor already included needs no extra step. -/
def absorb (a : Prefix A t) (donor : List Frame) : Prefix A t :=
  (seek (events [] donor) a (events [] a.frames) donor.length).getD a

theorem absorb_spec (ct : t.Closed) (a : Prefix A t) (donor : List Frame)
    (legal : ∃ u, Trace (RefFire compareRequests) donor (refInit A t) u) :
    Extends a (absorb a donor) ∧ Includes donor (absorb a donor).frames ∧
      (absorb a donor).frames.length ≤ a.frames.length + donor.length := by
  obtain ⟨u,path⟩ := legal
  obtain ⟨b,⟨xs,post,eq⟩,inc,size⟩ := CofinalProducerSchedules.absorb ct a ⟨donor,u,path⟩
  change b.frames.length ≤ a.frames.length + donor.length at size
  change Includes donor b.frames at inc
  rw [eq,List.length_append] at size
  rw [eq] at inc
  obtain ⟨result,hit⟩ := Option.isSome_iff_exists.mp
    (seek_complete (a := a) rfl post (Nat.le_of_add_le_add_left size) inc)
  simpa [absorb,hit] using seek_sound rfl hit

private def sweep (a : Prefix A t) (batch : List (List Frame)) : Prefix A t := batch.foldl absorb a

private theorem sweep_spec (ct : t.Closed) (a : Prefix A t) (batch : List (List Frame))
    (legal : ∀ fs ∈ batch, ∃ u, Trace (RefFire compareRequests) fs (refInit A t) u) :
    Extends a (sweep a batch) ∧ (∀ fs ∈ batch, Includes fs (sweep a batch).frames) ∧
      (sweep a batch).frames.length ≤ a.frames.length + (batch.map List.length).sum := by
  induction batch generalizing a with
  | nil => exact ⟨refl_ext _,by simp,by simp [sweep]⟩
  | cons fs batch ih =>
    obtain ⟨first,inc,len⟩ := absorb_spec ct a fs (legal fs (.head _))
    obtain ⟨tail,all,bound⟩ := ih (absorb a fs) (fun x mem => legal x (.tail _ mem))
    refine ⟨CofinalProducerSchedules.trans first tail,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | later
      · exact inc.trans (CofinalProducerSchedules.include_of_extends tail)
      · exact all x later
    · change (sweep (absorb a fs) batch).frames.length ≤ _
      simp only [List.map_cons,List.sum_cons]
      omega

def extend_horizon (a : Prefix A t) (h : Nat) : Prefix A t :=
  sweep a (prefixes compareRequests (refInit A t) h)

theorem extend_spec (ct : t.Closed) (a : Prefix A t) (h : Nat) :
    Extends a (extend_horizon a h) ∧ Horizon (extend_horizon a h) h := by
  have each (fs) (mem : fs ∈ prefixes compareRequests (refInit A t) h) :
      ∃ u, Trace (RefFire compareRequests) fs (refInit A t) u := by
    obtain ⟨u,path,_⟩ := mem_prefixes_iff.mp mem
    exact ⟨u,path⟩
  obtain ⟨ext,inc,_⟩ := sweep_spec ct a _ each
  exact ⟨ext,fun path len => inc _ (mem_prefixes_iff.mpr ⟨_,path,len⟩)⟩

def chain (A : Placement) (t : Term) : Nat → Prefix A t
  | 0 => ⟨[],refInit A t,.nil⟩
  | h+1 => extend_horizon (chain A t h) (h+1)

theorem nested (ct : t.Closed) (A : Placement) (h : Nat) : Extends (chain A t h) (chain A t (h+1)) :=
  (extend_spec ct (chain A t h) (h+1)).1

theorem horizon (ct : t.Closed) (A : Placement) (h : Nat) : Horizon (chain A t h) h := by
  cases h with
  | zero =>
    intro fs u _ len
    obtain rfl : fs = [] := by simpa using len
    exact ⟨[],by simp [chain,events]⟩
  | succ h => exact (extend_spec ct (chain A t h) (h+1)).2

theorem coverage_iff (ct : t.Closed) (A : Placement) :
    CofinalSourceCoverage.HasWindows A t ↔ ∀ h, ∃ m, SingleScheduleAudit.check m (chain A t h).frames = true :=
  CofinalSourceCoverage.coverage_iff ct (chain A t) (horizon ct A)

theorem unbounded (ct : t.Closed) (forever : Schedule.InfiniteRun (RefStep compareRequests) (refInit A t)) (h : Nat) :
    h ≤ (chain A t h).frames.length := by
  obtain ⟨_,pre⟩ := forever.prefixOfLength h
  obtain ⟨fs,tr,len⟩ := pre.labels
  exact len ▸ (horizon ct A h tr (Nat.le_of_eq len)).length_le

end S8S10.PortOrigin.ExecutableProducerSchedule
