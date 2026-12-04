import S8S10.OrdinaryPrefixFanWords
import S8S10.SourcePrefixReplay

namespace S8S10.OrdinaryPrefixFanWords

open Schedule (Trace Steps Terminal)
open FixedReference (state WF)
open PortOrigin (HistoryOracle.LiveFan)

/-- Project the exact native actions, retaining the actual choice at each
    fan even when a history-dependent oracle uses both choices. -/
theorem project (wf : WF r) (path : Trace (RefFire o) fs r v) :
    Trace Edge (fs.map Frame.action) (state r wf) (state v (FixedReference.wellFormed_trace wf path)) := by
  induction path with
  | nil => exact .nil
  | @cons s f u _ _ fire _ ih =>
    have localBit : ∃ bit, RefFire (FixedReference.oracle bit) s f u := by
      cases fire with | fire active rule => exact ⟨_,RefFire.fire active rule⟩
    obtain ⟨bit,fixed⟩ := localBit
    exact .cons ⟨bit,FixedReference.project wf fixed⟩ (ih (FixedReference.wellFormed wf fire))

/-- Requirements on the action script are local to this finite interval. -/
private def Follows (o : Oracle) (base : Nat) (as_ : List Action) :=
  ∀ i bit, (as_[i]?).bind Action.pairing = some bit →
    ∀ r : RefState, r.past.length = base + i → ∀ p n, o r p n = bit

private theorem replayWith (run : Trace Edge as_ s target) (wf : WF r) (same : state r wf = s)
    (input : Follows o r.past.length as_) :
    ∃ fs v, Trace (RefFire o) fs r v ∧ fs.map Frame.action = as_ ∧ graphOf v.net = target.val := by
  induction run generalizing r with
  | nil => exact ⟨[],r,.nil,rfl,congrArg Subtype.val same⟩
  | @cons s a x xs target edge tail ih =>
    obtain ⟨bit,step⟩ := edge
    obtain ⟨f,u,fixed,act,net⟩ := FixedReference.replay wf (same.symm ▸ step)
    have fire : RefFire o r f u := PortOrigin.SourcePrefixReplay.switch_step fixed (by
      intro b hit
      exact input 0 b (by simpa [← act] using hit) r (by simp) _ _)
    have past : u.past.length = r.past.length + 1 := by cases fire; rfl
    have next : Follows o u.past.length xs := by
      intro j b found v len p n
      exact input (j+1) b (by simpa using found) v (by omega) p n
    obtain ⟨fs,v,more,labels,z⟩ := ih (FixedReference.wellFormed wf fire) (Subtype.ext net) next
    exact ⟨f :: fs,v,.cons fire more,by simp [labels,act],z⟩

theorem replay (run : Trace Edge as_ (state r wf) target) :
    ∃ o fs v, Trace (RefFire o) fs r v ∧ fs.map Frame.action = as_ ∧ graphOf v.net = target.val := by
  let o : Oracle := fun v _ _ => ((as_[v.past.length-r.past.length]?).bind Action.pairing).getD false
  exact ⟨o,replayWith run wf rfl (fun i b atStep v len _ _ => by simp [o,len,atStep])⟩

theorem native_iff (wf : WF r) :
    Admits (state r wf) bits ↔ ∃ o fs v, Trace (RefFire o) fs r v ∧ word (fs.map Frame.action) = bits := by
  constructor
  · rintro ⟨_,_,path,rfl⟩
    obtain ⟨o,fs,v,native,labels,_⟩ := replay path
    exact ⟨o,fs,v,native,congrArg word labels⟩
  · rintro ⟨o,fs,v,path,rfl⟩
    exact ⟨_,_,project wf path,rfl⟩

/-- A waiting pair reached without any previous fan choices can accept
    either structural patch. No claim of source validity enters this test. -/
def FirstExposure (r : RefState) : Prop :=
  ∃ fs v p n, (∀ o, Trace (RefFire o) fs r v) ∧ Ordinary (fs.map Frame.action) ∧
    PortOrigin.HistoryOracle.LiveFan v p n

private theorem first_of_hit (path : Trace (RefFire o) fs r v)
    (hit : ∃ f ∈ fs, f.action.pairing.isSome = true) : FirstExposure r := by
  induction path with
  | nil => obtain ⟨_,bad,_⟩ := hit; cases bad
  | @cons r f u fs v step tail ih =>
    cases sel : f.action.pairing with
    | some b =>
      refine ⟨[],r,f.positiveId,f.negativeId,fun _ => .nil,?_,PortOrigin.SourcePrefixReplay.fan_active step sel⟩
      intro a mem
      cases mem
    | none =>
      have later : ∃ g ∈ fs, g.action.pairing.isSome = true := by
        obtain ⟨g,mem,h⟩ := hit
        rcases List.mem_cons.mp mem with eq | inTail
        · subst g; simp [sel] at h
        · exact ⟨g,inTail,h⟩
      obtain ⟨gs,z,p,n,pre,plain,live⟩ := ih later
      refine ⟨f :: gs,z,p,n,fun q => .cons (FixedReference.switch_nonfan step sel q) (pre q),?_,live⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact sel
      · exact plain a m

theorem first_iff (wf : WF r) (b : Bool) : FirstExposure r ↔ Admits (state r wf) [b] := by
  constructor
  · rintro ⟨fs,u,p,n,pre,plain,live⟩
    let o := FixedReference.oracle b
    obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl b)
    let f := frameOf o u p n .dupPos .dupNeg
    have fire : RefFire o u f _ := RefFire.fire live rule
    apply (native_iff wf).mpr
    refine ⟨o,fs ++ [f],_,(pre o).append (.cons fire .nil),?_⟩
    have empty : word (fs.map Frame.action) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro bit mem
      obtain ⟨_,h,found⟩ := List.mem_filterMap.mp mem
      rw [plain _ h] at found
      contradiction
    simp only [List.map_append,word,List.filterMap_append] at empty ⊢
    rw [empty]; rfl
  · intro accepted
    obtain ⟨_,fs,_,native,wordEq⟩ := (native_iff wf).mp accepted
    apply first_of_hit native
    have mem : b ∈ word (fs.map Frame.action) := wordEq ▸ List.mem_cons_self
    obtain ⟨a,inPath,pick⟩ := List.mem_filterMap.mp mem
    obtain ⟨f,atF,rfl⟩ := List.mem_map.mp inPath
    exact ⟨f,atF,by simp [pick]⟩

end S8S10.OrdinaryPrefixFanWords
