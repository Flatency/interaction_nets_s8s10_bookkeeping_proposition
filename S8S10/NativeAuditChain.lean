import S8S10.FiniteScheduleEnumeration

namespace S8S10.PortOrigin.NativeAuditChain

open Schedule (Trace)

/-- A chronological native prefix. The stage endpoint is the actual native
    state, retaining the allocator and its full previous history. -/
structure Prefix (o : Oracle) (s : RefState) where
  frames : List Frame
  last : RefState
  path : Trace (RefFire o) frames s last

def Extends (a b : Prefix o s) : Prop :=
  ∃ fs, Trace (RefFire o) fs a.last b.last ∧ b.frames = a.frames ++ fs

theorem Extends.trans {a b c : Prefix o s} (ab : Extends a b) (bc : Extends b c) : Extends a c := by
  obtain ⟨xs,l,left⟩ := ab
  obtain ⟨ys,r,right⟩ := bc
  exact ⟨xs ++ ys,l.append r,by rw [right,left,List.append_assoc]⟩

variable {E : Type} (seen : List Frame → List E)

def Covers (xs ys : List Frame) : Prop := ∀ e ∈ seen xs, e ∈ seen ys

/-- Combining prefixes preserves an actual left prefix and all observed
    events on either side, up to their source-based names. -/
def Merge (o : Oracle) (s : RefState) : Prop := ∀ a b : Prefix o s,
  ∃ c : Prefix o s, Extends a c ∧ Covers seen a.frames c.frames ∧ Covers seen b.frames c.frames

def Horizon (a : Prefix o s) (h : Nat) : Prop :=
  ∀ {fs z}, Trace (RefFire o) fs s z → fs.length ≤ h → Covers seen fs a.frames

private theorem sweep (merges : Merge seen o s) (a : Prefix o s) (batch : List (List Frame))
    (legal : ∀ fs ∈ batch, ∃ z, Trace (RefFire o) fs s z) :
    ∃ b : Prefix o s, Extends a b ∧ Covers seen a.frames b.frames ∧ ∀ fs ∈ batch, Covers seen fs b.frames := by
  induction batch generalizing a with
  | nil => exact ⟨a,⟨[],.nil,by simp⟩,fun _ h => h,by simp⟩
  | cons fs tail ih =>
    obtain ⟨z,tr⟩ := legal fs List.mem_cons_self
    obtain ⟨b,ab,prev,head⟩ := merges a ⟨fs,z,tr⟩
    obtain ⟨c,bc,mid,rest⟩ := ih b (fun xs h => legal xs (List.mem_cons_of_mem _ h))
    refine ⟨c,ab.trans bc,fun e m => mid e (prev e m),?_⟩
    intro xs m
    rcases List.mem_cons.mp m with rfl | later
    · exact fun e h => mid e (head e h)
    · exact rest _ later

theorem enlarge (merges : Merge seen o s) (a : Prefix o s) (h : Nat) :
    ∃ b : Prefix o s, Extends a b ∧ Horizon seen b h := by
  obtain ⟨b,ext,_,cov⟩ := sweep seen merges a (FiniteScheduleEnumeration.prefixes o s h)
    (fun fs mem => by obtain ⟨z,tr,_⟩ := FiniteScheduleEnumeration.mem_prefixes_iff.mp mem; exact ⟨z,tr⟩)
  exact ⟨b,ext,fun tr sz => cov _ (FiniteScheduleEnumeration.mem_prefixes_iff.mpr ⟨_,tr,sz⟩)⟩

/-- The empty prefix already covers every zero-length trace, even if the
    observation function records data on the empty history. -/
noncomputable def chain (merges : Merge seen o s) : Nat → Prefix o s
  | 0 => ⟨[],s,.nil⟩
  | n+1 => (enlarge seen merges (chain merges n) (n+1)).choose

theorem nested (merge : Merge seen o s) (n : Nat) : Extends (chain seen merge n) (chain seen merge (n+1)) :=
  (enlarge seen merge _ _).choose_spec.1

theorem horizon (merge : Merge seen o s) (n : Nat) : Horizon seen (chain seen merge n) n := by
  cases n with
  | zero =>
    intro fs z tr le; obtain rfl : fs = [] := by simpa using le
    exact fun _ m => m
  | succ n => exact (enlarge seen merge _ _).choose_spec.2

end S8S10.PortOrigin.NativeAuditChain
