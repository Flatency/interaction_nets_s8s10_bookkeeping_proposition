import S8S10.Machine
import S8S10.NativeRootDiscovery

/-! Frame classification without the heavyweight reference aggregation.
The existing declarations keep their names and exact definitions. -/
namespace S8S10.PortOrigin.NativeCopyReadTrace
abbrev beta : Action := ⟨.lam,.app,none⟩
abbrev lambdaCopy : Action := ⟨.lam,.dupNeg,none⟩

end S8S10.PortOrigin.NativeCopyReadTrace

namespace S8S10.PortOrigin.NativeResidualBeta
/-- Inspect the lambda body and binder on the actual pre-net of this frame. -/
def directIdentity (f : Frame) : Bool :=
  f.action == ⟨.lam,.app,none⟩ &&
    Readback.mate f.before (.port f.positiveId 1) == some (.port f.positiveId 2)

end S8S10.PortOrigin.NativeResidualBeta

namespace S8S10.PortOrigin.NativeCheckpointCoverage
open NativeCopyReadTrace (beta lambdaCopy)
/-- After the first beta, any rule outside the root component is covered.
    Inside it, test the native rule and the two auxiliary lambda sockets. -/
def acceptsFrame (f : Frame) : Bool :=
  !((RootComponentProjection.names f.before).contains f.positiveId) ||
    (f.action != lambdaCopy && (f.action != beta || NativeResidualBeta.directIdentity f))

/-- The first physical beta can contract any body at any source position. -/
def covered : List Frame → Bool
  | [] => true
  | f :: fs => if f.action = beta then fs.all acceptsFrame else covered fs

/-- The two remaining actions are in the root component at the time of
    firing, and occur strictly after an earlier physical beta. -/
theorem uncovered_iff (fs : List Frame) : covered fs = false ↔
    ∃ pre first mid f post, fs = pre ++ first :: (mid ++ f :: post) ∧ first.action = beta ∧
      f.positiveId ∈ RootComponentProjection.names f.before ∧
      (f.action = lambdaCopy ∨ (f.action = beta ∧ NativeResidualBeta.directIdentity f = false)) := by
  have failFrame (f : Frame) : acceptsFrame f = false ↔ f.positiveId ∈ RootComponentProjection.names f.before ∧
      (f.action = lambdaCopy ∨ (f.action = beta ∧ NativeResidualBeta.directIdentity f = false)) := by
    by_cases copy : f.action = lambdaCopy <;> by_cases bet : f.action = beta <;>
      simp [acceptsFrame,copy,bet]
  have member (fs : List Frame) : fs.all acceptsFrame = false ↔ ∃ mid f post, fs = mid ++ f :: post ∧ acceptsFrame f = false := by
    constructor
    · intro bad
      obtain ⟨f,mem,no⟩ := List.all_eq_false.mp bad
      obtain ⟨l,r,eq⟩ := List.append_of_mem mem
      exact ⟨l,f,r,eq,by simpa using no⟩
    · rintro ⟨mid,f,post,rfl,no⟩
      exact List.all_eq_false.mpr ⟨f,List.mem_append_right _ (.head _),by simp [no]⟩
  constructor
  · induction fs with
    | nil => simp [covered]
    | cons f fs ih =>
      intro no
      by_cases b : f.action = beta
      · obtain ⟨mid,g,post,eq,bad⟩ := (member fs).mp (by simpa [covered,b] using no)
        exact ⟨[],f,mid,g,post,by simp [eq],b,(failFrame g).mp bad⟩
      · obtain ⟨pre,first,mid,g,post,eq,rest⟩ := ih (by simpa [covered,b] using no)
        exact ⟨f :: pre,first,mid,g,post,by simp [eq],rest⟩
  · rintro ⟨pre,first,mid,f,post,rfl,b,off,bad⟩
    have no := (failFrame f).mpr ⟨off,bad⟩
    induction pre with
    | nil => simpa [covered,b] using (member _).mpr ⟨mid,f,post,rfl,no⟩
    | cons g pre ih =>
      by_cases firstBeta : g.action = beta
      · have mem : f ∈ pre ++ first :: (mid ++ f :: post) :=
          List.mem_append_right _ (.tail _ (List.mem_append_right _ (.head _)))
        have rest : (pre ++ first :: (mid ++ f :: post)).all acceptsFrame = false :=
          List.all_eq_false.mpr ⟨f,mem,by simp [no]⟩
        simpa [covered,firstBeta] using rest
      · simpa [covered,firstBeta] using ih

end S8S10.PortOrigin.NativeCheckpointCoverage
