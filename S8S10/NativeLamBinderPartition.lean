import S8S10.NativeLamDynamicFrames
import S8S10.NativeLamCopyLocalRead

/-! A copied binder's lookup is a partition of actual lexical positions.
A repeated physical owner may be ambiguous before the split and unique
on the selected branch afterwards. -/
namespace S8S10.PortOrigin.NativeLamBinderPartition
open NativeLamFramePositions (Frames)
open NativeLamDynamicFrames (Valid Choice Pairing)
open NativeLamCopyPorts (lambdaCopy)
open NativeBalancedFanRead (positions rawRead)
open NativeRetainedFanNames (labelKey)

abbrev oldPositions (f : Frame) (frames : Frames) :=
  positions (frames.map Prod.fst) f.positiveId

abbrev branchPositions (f : Frame) (frames : Frames) (b : Bool) :=
  positions (frames.map Prod.snd) (f.before.nextId+b.toNat)

private theorem at_position (project : α → Nat) {frames : List α} :
    index ∈ positions (frames.map project) owner ↔
    ∃ pair, frames[index]? = some pair ∧ project pair = owner := by
  simp only [positions,List.zipIdx_map,List.filterMap_map,List.mem_filterMap]
  constructor
  · rintro ⟨⟨pair,j⟩,hit,test⟩
    change (if project pair = owner then some j else none) = some index at test
    by_cases ownerEq : project pair = owner
    · simp only [if_pos ownerEq,Option.some.injEq] at test
      subst j
      exact ⟨pair,List.mk_mem_zipIdx_iff_getElem?.mp hit,ownerEq⟩
    · simp [ownerEq] at test
  · rintro ⟨pair,hit,ownerEq⟩
    exact ⟨(pair,index),List.mk_mem_zipIdx_iff_getElem?.mpr hit,by simp [ownerEq]⟩

private theorem branch_old (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames) {b : Bool} (hit : index ∈ branchPositions f frames b) :
    index ∈ oldPositions f frames := by
  obtain ⟨⟨old,new⟩,found,eq⟩ := (at_position Prod.snd).mp hit
  have pair := valid (old,new) (List.mem_iff_getElem?.mpr ⟨index,found⟩)
  cases pair with
  | kept live _ _ => exact (NativeLamDynamicFrames.resident_ne_copy edge act live b eq).elim
  | copied c => exact (at_position Prod.fst).mpr ⟨_,found,rfl⟩

/-- Every old queried index goes to one of the actual new copies, and
no other index can appear in the new query. -/
theorem partition (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames) :
    index ∈ oldPositions f frames ↔
    index ∈ branchPositions f frames false ∨ index ∈ branchPositions f frames true := by
  constructor
  · intro hit
    obtain ⟨⟨old,new⟩,found,eq⟩ := (at_position Prod.fst).mp hit
    have pair := valid (old,new) (List.mem_iff_getElem?.mpr ⟨index,found⟩)
    cases pair with
    | kept _ hp _ => exact (hp eq).elim
    | copied b =>
      have atBranch : index ∈ branchPositions f frames b := (at_position Prod.snd).mpr ⟨_,found,rfl⟩
      cases b
      · exact .inl atBranch
      · exact .inr atBranch
  · rintro (left|right)
    · exact branch_old edge act valid left
    · exact branch_old edge act valid right

/-- A lexical occurrence belongs to only one branch, even when the
same old physical lambda is visited at other lexical depths. -/
theorem branch_disjoint (left : index ∈ branchPositions f frames false)
    (right : index ∈ branchPositions f frames true) : False := by
  obtain ⟨p,hl,el⟩ := (at_position Prod.snd).mp left
  obtain ⟨q,hr,er⟩ := (at_position Prod.snd).mp right
  have same := Option.some.inj (hl.symm.trans hr)
  subst q
  change p.2 = f.before.nextId at el
  change p.2 = f.before.nextId+1 at er
  omega

private theorem choice_of_hit
    (old : oldPositions f frames = [i]) (hit : i ∈ branchPositions f frames b) :
    Choice f frames b := by
  intro pair member owner
  obtain ⟨j,lookup⟩ := List.mem_iff_getElem?.mp member
  have oldMem : j ∈ oldPositions f frames := (at_position Prod.fst).mpr ⟨pair,lookup,owner⟩
  have eq : j = i := by simpa [old] using oldMem
  subst j
  obtain ⟨other,found,sel⟩ := (at_position Prod.snd).mp hit
  have same := Option.some.inj (lookup.symm.trans found)
  exact (congrArg Prod.snd same).trans sel

/-- If the old lookup was a singleton, a selected branch either gives
that very index or no occurrence. It never reads a different index. -/
theorem singleton_choice (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (valid : Valid r f frames) (old : oldPositions f frames = [i]) :
    branchPositions f frames b = if Choice f frames b then [i] else [] := by
  split
  · rename_i chosen
    exact (NativeLamFramePositions.positions_eq
      (NativeLamDynamicFrames.copied_query edge act valid chosen)).symm.trans old
  · rename_i wrong
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hit
    have back := branch_old edge act valid hit
    have eq : j = i := by simpa [old] using back
    subst j
    exact wrong (choice_of_hit old hit)

/-- At the actual installed binder seam, the branch must choose the
unique old frame. With the other bit the raw read fails, rather
than succeeding at some other de Bruijn index. -/
theorem installed_choice (closed : t.Closed)
    (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (act : f.action = lambdaCopy)
    (entry : Readback.mate u.net e = some (.port (f.before.nextId+2) 0))
    (valid : Valid r f frames) (old : oldPositions f frames = [i])
    (b : Bool) (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) (fuel : Nat) :
    rawRead u.net (labelKey u) (fuel+2) (frames.map Prod.snd)
        (FanContext.push (labelKey r f.negativeId .dupNeg) b ctx) e =
      if Choice f frames b then some (.var i) else none := by
  rw [NativeLamCopyLocalRead.binder_read closed pre edge act entry]
  change (match branchPositions f frames b with | [j] => some (Term.var j) | _ => none) = _
  rw [singleton_choice edge act valid old]
  by_cases choice : Choice f frames b <;> simp [choice]

end S8S10.PortOrigin.NativeLamBinderPartition
