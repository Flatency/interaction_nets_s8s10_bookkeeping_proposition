import S8S10.NativeProducerJoin
import S8S10.FiniteScheduleEnumeration
import S8S10.SingleScheduleAudit

namespace S8S10.PortOrigin.CofinalProducerSchedules

open FrontCopyFanHistory (compareRequests)
open Schedule (Trace Steps)
open TraceSourceJoin (contacts)
open ProducerScheduleCoverage (name events project project_trace)
open FiniteScheduleEnumeration (prefixes mem_prefixes_iff)

/-- A real native prefix retains its own frame history and endpoint. -/
structure Prefix (A : Placement) (t : Term) where
  frames : List Frame
  last : RefState
  path : Trace (RefFire compareRequests) frames (refInit A t) last

def Extends (a b : Prefix A t) : Prop :=
  ∃ fs, Trace (RefFire compareRequests) fs a.last b.last ∧ b.frames = a.frames ++ fs

def Keys (fs : List Frame) := (contacts [] fs).map name

/-- Multiset inclusion for all ordered parent labels and charges, including
    ordinary frames and duplicate events. -/
def Includes (a b : List Frame) := ∃ extra, (events [] b).Perm (events [] a ++ extra)

theorem Includes.trans (first : Includes a b) (second : Includes b c) : Includes a c := by
  obtain ⟨xs,left⟩ := first
  obtain ⟨ys,right⟩ := second
  exact ⟨xs ++ ys,by simpa only [List.append_assoc] using right.trans (left.append_right ys)⟩

theorem Includes.length_le (h : Includes a b) : a.length ≤ b.length := by
  obtain ⟨extra,perm⟩ := h
  have len := perm.length_eq
  simp only [List.length_append,NativeProducerJoin.events_length] at len
  omega

theorem Includes.keys (h : Includes a b)
    (pa : Trace (RefFire o) a (refInit A t) u) (pb : Trace (RefFire o) b (refInit A t) v) :
    ∀ e ∈ Keys a, e ∈ Keys b := by
  obtain ⟨extra,perm⟩ := h
  have p := perm.filterMap project
  have ka : (events [] a).filterMap project = Keys a := project_trace pa
  have kb : (events [] b).filterMap project = Keys b := project_trace pb
  simp only [List.filterMap_append,ka,kb] at p
  exact fun e mem => p.mem_iff.mpr (List.mem_append_left _ mem)

theorem trans (ab : Extends a b) (bc : Extends b c) : Extends a c := by
  obtain ⟨xs,tr,eq⟩ := ab
  obtain ⟨ys,post,full⟩ := bc
  exact ⟨xs ++ ys,tr.append post,by rw [full,eq,List.append_assoc]⟩

theorem include_of_extends (h : Extends a b) : Includes a.frames b.frames := by
  obtain ⟨fs,_,eq⟩ := h
  rw [eq]
  exact ⟨events a.last.past fs,(NativeProducerJoin.events_append a.path fs) ▸ List.Perm.refl _⟩

/-- Append a residual schedule to the first history. Every entry in the
    second history then occurs on the resulting first history, including
    any entries whose source-tree lookup failed. -/
theorem absorb (ct : t.Closed) (a b : Prefix A t) :
    ∃ c : Prefix A t, Extends a c ∧ Includes b.frames c.frames ∧
      c.frames.length ≤ a.frames.length + b.frames.length := by
  obtain ⟨xs,ys,u,_,left,_,_,perm,sub,_⟩ := NativeProducerJoin.detailed ct a.path b.path
  have len : xs.length ≤ b.frames.length := by simpa only [NativeProducerJoin.events_length] using sub.length_le
  refine ⟨⟨_,u,a.path.append left⟩,⟨xs,left,rfl⟩,?_,?_⟩
  · exact ⟨events b.last.past ys,perm.trans (List.Perm.of_eq (NativeProducerJoin.events_append b.path ys))⟩
  · simpa using Nat.add_le_add_left len a.frames.length

private theorem sweep (ct : t.Closed) (a : Prefix A t) (batch : List (List Frame))
    (legal : ∀ fs ∈ batch, ∃ u, Trace (RefFire compareRequests) fs (refInit A t) u) :
    ∃ c : Prefix A t, Extends a c ∧ (∀ fs ∈ batch, Includes fs c.frames) ∧
      c.frames.length ≤ a.frames.length + (batch.map List.length).sum := by
  induction batch generalizing a with
  | nil => exact ⟨a,⟨[],.nil,by simp⟩,by simp,by simp⟩
  | cons fs batch ih =>
    obtain ⟨u,path⟩ := legal fs (by simp)
    obtain ⟨b,extended,inc,bound⟩ := absorb ct a ⟨fs,u,path⟩
    obtain ⟨c,tail,all,len⟩ := ih b (fun xs mem => legal xs (List.mem_cons_of_mem _ mem))
    refine ⟨c,trans extended tail,?_,?_⟩
    · intro xs mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact inc.trans (include_of_extends tail)
      · exact all xs later
    · simp only [List.map_cons,List.sum_cons]
      simp only at bound
      omega

def Horizon (a : Prefix A t) (h : Nat) := ∀ {fs u},
  Trace (RefFire compareRequests) fs (refInit A t) u → fs.length ≤ h → Includes fs a.frames

theorem extend_horizon (ct : t.Closed) (a : Prefix A t) (h : Nat) :
    ∃ next : Prefix A t, Extends a next ∧ Horizon next h := by
  let batch := prefixes compareRequests (refInit A t) h
  obtain ⟨b,ext,inc,_⟩ := sweep ct a batch (fun fs mem => by
    obtain ⟨r,path,_⟩ := mem_prefixes_iff.mp mem
    exact ⟨r,path⟩)
  exact ⟨b,ext,fun path len => inc _ (mem_prefixes_iff.mpr ⟨_,path,len⟩)⟩

/-- Successive checkpoints are extensions of one actual execution, chosen
    solely from native schedules. A checkpoint can repeat after a halt. -/
noncomputable def chain (A : Placement) (ct : t.Closed) : Nat → Prefix A t
  | 0 => ⟨[],refInit A t,.nil⟩
  | h+1 => (extend_horizon ct (chain A ct h) (h+1)).choose

theorem nested {t : Term} (A : Placement) (ct : t.Closed) (h : Nat) :
    Extends (chain A ct h) (chain A ct (h+1)) :=
  (extend_horizon ct (chain A ct h) (h+1)).choose_spec.1

theorem horizon {t : Term} (A : Placement) (ct : t.Closed) (h : Nat) : Horizon (chain A ct h) h := by
  cases h with
  | zero =>
    intro fs u _ len
    obtain rfl : fs = [] := by simpa using len
    exact ⟨[],by simp [chain,events]⟩
  | succ h => exact (extend_horizon ct (chain A ct h) (h+1)).choose_spec.2

end S8S10.PortOrigin.CofinalProducerSchedules
