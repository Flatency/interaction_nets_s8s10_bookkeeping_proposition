import S8S10.NativeKeyedOldSyntaxCopy

namespace S8S10.PortOrigin.NativeSyntaxFreshFrames
open Compiler (SyntaxAt)

/-- Insert unused physical frames after `depth` local binders. -/
def shift (depth count idx : Nat) : Nat := if idx < depth then idx else count+idx

private theorem lift_shift (depth count : Nat) :
    Term.liftRename (shift depth count) = shift (depth+1) count := by
  funext idx
  cases idx with
  | zero => simp [Term.liftRename,shift]
  | succ idx =>
    by_cases h : idx < depth
    · simp [Term.liftRename,shift,h,show idx+1<depth+1 by omega]
    · simp [Term.liftRename,shift,h,show ¬idx+1<depth+1 by omega] <;> omega

private theorem insert_lookup {pre tail extra : List Nat}
    (hit : (pre++tail)[idx]? = some owner) :
    (pre++extra++tail)[shift pre.length extra.length idx]? = some owner := by
  by_cases small : idx < pre.length
  · rw [List.getElem?_append_left small] at hit
    simp only [shift,if_pos small]
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left small]
    exact hit
  · have ge : pre.length ≤ idx := by omega
    rw [List.getElem?_append_right ge] at hit
    simp only [shift,if_neg small]
    rw [List.getElem?_append_right (by simp; omega)]
    have sub : extra.length+idx-(pre++extra).length = idx-pre.length := by simp; omega
    rw [sub]
    exact hit

private theorem insert_nodup {pre tail extra : List Nat}
    (old : (pre++tail).Nodup) (new : extra.Nodup)
    (away : ∀ v ∈ pre++tail, v ∉ extra) : (pre++extra++tail).Nodup := by
  have joined : ((pre++tail)++extra).Nodup := List.nodup_append.mpr
    ⟨old,new,fun x hx y hy eq => away x hx (eq.symm ▸ hy)⟩
  have perm : (pre++(extra++tail)).Perm (pre++(tail++extra)) :=
    List.perm_append_comm.append_left pre
  have nd := perm.nodup_iff.mpr (by simpa only [List.append_assoc] using joined)
  simpa only [List.append_assoc] using nd

/-- Fresh allocated owner IDs can be inserted into the old lexical
certificate, with the exact de Bruijn renaming. They need not be resident
in the old graph: only existing variable owners are queried. Freshness is
proved against every nested binder by the graph allocation bound. -/
theorem insert_fresh (tree : SyntaxAt g (pre++tail) e t)
    (old : ∀ v ∈ pre++tail, v < g.nextId)
    (fresh : ∀ v ∈ extra, g.nextId ≤ v) (distinct : extra.Nodup) :
    SyntaxAt g (pre++extra++tail) e (t.rename (shift pre.length extra.length)) := by
  induction t generalizing pre tail e with
  | var idx =>
    cases tree with
    | var nd lookup tag bound =>
      have away : ∀ v ∈ pre++tail, v ∉ extra := by
        intro v mem add
        have := old v mem
        have := fresh v add
        omega
      exact .var (insert_nodup nd distinct away) (insert_lookup lookup) tag bound
  | lam body ih =>
    cases tree with
    | lam tag wire sub =>
      rename_i id
      simp only [Term.rename,lift_shift]
      apply SyntaxAt.lam tag wire
      have low : ∀ v ∈ id :: (pre++tail), v < g.nextId := by
        intro v mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact g.lt_nextId_of_mem tag
        · exact old v rest
      simpa only [List.cons_append,List.length_cons] using
        ih (pre := id :: pre) sub low
  | app fn arg left right =>
    cases tree with
    | app tag wire f a => exact .app tag wire (left f old) (right a old)
    | lapp tag wire f a => exact .lapp tag wire (left f old) (right a old)

/-- Insert the actual newly allocated lambda owner, then transport the
old compiler certificate through the real copy. The inserted frame is
fresh by allocation, including against every nested old binder. -/
theorem fire_with_copy_frame (wf : r.net.WellFormed nativeSignature bd)
    (step : RefFire o r f s) (rule : f.action.positive = .lam ∧ f.action.negative = .dupNeg)
    (tree : SyntaxAt r.net (pre++tail) e t)
    (entry : e.away f.positiveId f.negativeId) (scope : f.positiveId ∉ pre++tail)
    (old : ∀ v ∈ pre++tail, v < r.net.nextId) (b : Bool) :
    SyntaxAt s.net (pre++[f.before.nextId+b.toNat]++tail) e
      (t.rename (shift pre.length 1)) := by
  have base : f.before = r.net := by cases step; rfl
  have node : (f.positiveId,Tag.lam) ∈ r.net.nodes := by
    cases step with
    | @fire p n a tag rhs live selected =>
      obtain ⟨rfl,rfl⟩ := rule
      exact live.2.1
  have low := r.net.lt_nextId_of_mem node
  have fresh : ∀ v ∈ [f.before.nextId+b.toNat], r.net.nextId ≤ v := by
    intro v mem
    cases List.mem_singleton.mp mem
    rw [base]
    omega
  have inserted := insert_fresh tree old fresh (by simp)
  apply NativeKeyedOldSyntaxCopy.fire_syntax wf step rule inserted entry
  intro mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact scope (List.mem_append_left _ mem)
    · have high := fresh f.positiveId mem
      omega
  · exact scope (List.mem_append_right _ mem)

end S8S10.PortOrigin.NativeSyntaxFreshFrames
