import S8S10.RepeatedBinderOffspring
import S8S10.RepeatedHistoryMeeting

namespace S8S10.PortOrigin.CopyChain

open RepeatedEveryPrefix (sourceInput)
open RepeatedRecognition (callKey atBirth survived birthKey)
open RepeatedMeetings (expected)

/-- A resident fork may wait through arbitrary interactions off its two
    principals. Stopping at consumption handles allocator ID reuse. -/
def Kept (f : Frame) (id : Nat) : Prop :=
  (id, Tag.dupNeg) ∈ f.before.nodes ∧ id ≠ f.positiveId ∧ id ≠ f.negativeId

instance (f id) : Decidable (Kept f id) := by unfold Kept; infer_instance

def Produced (f : Frame) (older : List Frame) (id : Nat) (i : Bool) : Prop :=
  f.action = actionOf .dupPos .dupNeg false ∧ id = f.before.nextId + i.toNat ∧
    RepeatedBinderPorts.matches ⟨f.before,older⟩ f.positiveId f.negativeId = true

instance (f older id i) : Decidable (Produced f older id i) := by unfold Produced; infer_instance

def forkFrom : List Frame → Nat → Bool → Bool
  | [], _, _ => false
  | f :: fs, id, i => if Kept f id then forkFrom fs id i else decide (Produced f fs id i)

/-- Trace the two final fronts to one physical LAM spread. Read its actual
    argument label and separately trace the consumed fork to its COMM slot. -/
def detect : List Frame → Nat → Nat → Bool → Bool
  | [], _, _, _ => false
  | f :: fs, p, n, i =>
    if atBirth f p n then
      (Lineage.history sourceInput fs).lookup f.positiveId == some (.syntax (callKey i).object) &&
        forkFrom fs f.negativeId i
    else if survived f p n then detect fs p n i else false

abbrev Chain (r : RefState) (p n : Nat) (i : Bool) := detect r.past p n i = true

/-- Recover the producing COMM and the interval before its fork is consumed.
    Lists of frames are most-recent-first. -/
theorem forkFrom_iff {id : Nat} : forkFrom past id i = true ↔
    ∃ between f older, past = between ++ f :: older ∧
      (∀ g ∈ between, Kept g id) ∧ Produced f older id i := by
  have apart {f fs} (birth : Produced f fs id i) (alive : Kept f id) : False :=
    f.before.fresh_disjoint alive.1 i.toNat birth.2.1
  induction past with
  | nil => constructor <;> intro h
           · contradiction
           · obtain ⟨l,_,_,eq,_⟩ := h; cases l <;> contradiction
  | cons g rest ih =>
    constructor
    · intro h
      unfold forkFrom at h
      split at h
      · obtain ⟨l,f,older,rfl,safe,prod⟩ := ih.mp h
        exact ⟨g::l,f,older,rfl,by simpa using And.intro (by assumption : Kept g id) safe,prod⟩
      · exact ⟨[],g,rest,rfl,by simp,of_decide_eq_true h⟩
    · rintro ⟨l,f,older,eq,safe,prod⟩
      cases l with
      | nil =>
        cases eq
        rw [forkFrom, if_neg (apart prod)]
        exact decide_eq_true prod
      | cons head tail =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        rw [forkFrom, if_pos (safe g (by simp))]
        exact ih.mpr ⟨tail,f,older,rfl,fun a m => safe a (by simp [m]),prod⟩

/-- Locate the consuming spread as well as the surviving binder/body fronts.
    Applying forkFrom_iff to the last conjunct locates the earlier COMM. -/
theorem detect_iff : detect past p n i = true ↔
    ∃ newer f older, past = newer ++ f :: older ∧ (∀ g ∈ newer, survived g p n) ∧
      atBirth f p n ∧ (Lineage.history sourceInput older).lookup f.positiveId =
        some (.syntax (callKey i).object) ∧ forkFrom older f.negativeId i = true := by
  induction past with
  | nil => constructor <;> intro h
           · contradiction
           · obtain ⟨l,_,_,eq,_⟩ := h; cases l <;> contradiction
  | cons g rest ih =>
    constructor
    · intro h
      rw [detect] at h
      split at h
      · obtain ⟨object,fork⟩ := Bool.and_eq_true_iff.mp h
        exact ⟨[],g,rest,rfl,by simp,by assumption,beq_iff_eq.mp object,fork⟩
      · split at h
        · obtain ⟨l,f,older,rfl,safe,site⟩ := ih.mp h
          exact ⟨g::l,f,older,rfl,by simpa using And.intro (by assumption : survived g p n) safe,site⟩
        · contradiction
    · rintro ⟨l,f,older,eq,safe,birth,obj,fork⟩
      cases l with
      | nil => cases eq; simp [detect,birth,obj,fork]
      | cons head tail =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        have kept := safe g (by simp)
        have away (b : atBirth g p n) : False :=
          g.before.fresh_disjoint kept.1 2 (RepeatedRecognition.atBirth_layout.mp b).2.2.1
        rw [detect, if_neg away, if_pos kept]
        exact ih.mpr ⟨tail,f,older,rfl,fun a m => safe a (by simp [m]),birth,obj,fork⟩

private def Invariant (r : RefState) : Prop :=
  (∀ id i, forkFrom r.past id i = true →
    (Lineage.history sourceInput r.past).lookup id = some (.fork (RepeatedBinderOffspring.copiedFork i))) ∧
  (∀ p n i, Chain r p n i → birthKey r.past p n = some (callKey i))

private theorem advance (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (fire : RefFire o r f u) (before : Invariant r) : Invariant u := by
  have past : u.past = f :: r.past := by cases fire; rfl
  have net : f.before = r.net := by cases fire; rfl
  constructor
  · intro id i hit
    rw [past,forkFrom] at hit
    split at hit
    · rename_i kept
      obtain ⟨mem,awayP,awayN⟩ := kept
      rw [net] at mem
      exact (Lineage.history_after_other fire mem awayP awayN).trans (before.1 id i hit)
    · obtain ⟨comm,rfl,matchCut⟩ := (of_decide_eq_true hit : Produced f r.past id i)
      rw [net] at matchCut
      exact (RepeatedBinderOffspring.offspring pre fire matchCut comm i).1
  · intro p n i hit
    change detect u.past p n i = true at hit
    rw [past,detect] at hit
    rw [past,birthKey]
    split at hit
    · rename_i birth
      rw [if_pos birth]
      obtain ⟨obj,fork⟩ := Bool.and_eq_true_iff.mp hit
      have same : Lineage.history sourceInput r.past = Lineage.history RepeatedMeetings.input r.past :=
        Lineage.history_change_rows RepeatedMeetings.input [] r.past
      have label := before.1 f.negativeId i fork
      rw [same] at obj label
      simp [RepeatedRecognition.parents,beq_iff_eq.mp obj,label,Lineage.Label.request,
        RepeatedBinderOffspring.copiedFork]
    · rename_i noBirth
      split at hit
      · rename_i kept
        simpa [noBirth,kept] using before.2 p n i hit
      · contradiction

private theorem established (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r) :
    Invariant r := by
  have go {s t m} (path : Schedule.Steps (RefStep o) m s t) :
      ∀ {j}, Schedule.Steps (RefStep o) j RepeatedTrace.initial s → Invariant s → Invariant t := by
    induction path with
    | nil => exact fun _ h => h
    | cons step _ ih =>
      intro j start prior
      obtain ⟨f,fire⟩ := step
      exact ih (start.snoc ⟨f,fire⟩) (advance start fire prior)
  exact go pre .nil ⟨by intros; contradiction,by intros; contradiction⟩

theorem ports (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (chain : Chain r p n i) (b : Bool) :
    Lineage.atPort sourceInput ⟨r⟩ p b = some (expected .binder i b) ∧
    Lineage.atPort sourceInput ⟨r⟩ n b = some (expected .body i b) := by
  have key := (established pre).2 p n i chain
  have ordered : RepeatedEveryPrefix.OrderedKey (callKey i) ⟨RepeatedSource.siteX false,RepeatedSource.siteX true⟩ :=
    fun past _ _ _ hit req eq => RepeatedMeetings.history_request_uses past hit req
      (congrArg Development.Mark.origin eq)
  have h := RepeatedEveryPrefix.key_ports pre ordered key b
  change Lineage.atPort { RepeatedMeetings.input with rows := [] } _ _ _ = _ ∧
    Lineage.atPort { RepeatedMeetings.input with rows := [] } _ _ _ = _
  simp only [Lineage.atPort_change_rows]
  cases b <;> exact h

theorem wires (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (chain : Chain r p n i) (seen : RepeatedHistoryMeeting.Seen moves i part) (j l : Bool) :
    RepeatedHistoryMeeting.probe part r p n j l =
      some (if j == l then [(RepeatedLocalHistory.occurrence l, RepeatedLocalHistory.binder j)] else []) := by
  unfold RepeatedHistoryMeeting.probe
  rw [(ports pre chain j).1,(ports pre chain l).2]
  exact RepeatedHistoryMeeting.observed_wires seen j l

/-- Independent physical and source schedules may choose different stops,
    addresses and logs. The calls are aligned by the producing COMM row. -/
theorem same_wires (pre : Schedule.Steps (RefStep o) k RepeatedTrace.initial r)
    (pre' : Schedule.Steps (RefStep o') k' RepeatedTrace.initial r')
    (left : Chain r p n i) (right : Chain r' p' n' i)
    (seen : RepeatedHistoryMeeting.Seen moves i part)
    (seen' : RepeatedHistoryMeeting.Seen moves' i part') (j l : Bool) :
    RepeatedHistoryMeeting.probe part r p n j l =
      RepeatedHistoryMeeting.probe part' r' p' n' j l :=
  (wires pre left seen j l).trans (wires pre' right seen' j l).symm

end S8S10.PortOrigin.CopyChain
