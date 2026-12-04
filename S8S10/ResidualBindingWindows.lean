import S8S10.NativeResidualRequests

namespace S8S10.PortOrigin.ResidualBindingWindows

open ResidualRequests (Descriptor depth inserted_use mem_copy Valid)
open GroupedRequestOrigins (History)
open Development (Mark Marked inst)
open RepeatedSource (markAt)

/-- Selecting a subgroup of the same binder's use interval filters an
    existing population at the substitution depth belonging to that binder. -/
theorem restrict_marks (parent object : History) (uses group : List Source.Addr)
    (sub : ∀ p ∈ group, p ∈ uses) (m : Mark) :
    m ∈ (History.copy parent group object).marks ↔
      m ∈ (History.copy parent uses object).marks ∧ ∃ p ∈ group, m.copies[depth parent]? = some p := by
  constructor
  · intro h
    obtain ⟨o,ho,p,hp,b,hb,rfl⟩ := (mem_copy ..).mp h
    exact ⟨(mem_copy ..).mpr ⟨o,ho,p,sub p hp,b,hb,rfl⟩,p,hp,inserted_use o ho p b⟩
  · rintro ⟨h,p,hp,index⟩
    obtain ⟨o,ho,s,hs,b,hb,rfl⟩ := (mem_copy ..).mp h
    have same := Option.some.inj ((inserted_use o ho s b).symm.trans index)
    exact (mem_copy ..).mpr ⟨o,ho,s,same ▸ hp,b,hb,rfl⟩

/-- When a child cut refines its parent segment, a row denotes exactly
    those old binder occurrences whose recorded use belongs to this child.
    This step requires no further source beta contraction. -/
theorem child_row (outer inner : Descriptor) (fork : inner.front = false) (object : History)
    (nested : inner.owner = .copy outer.owner (outer.base.left ++ outer.base.right) object)
    (side : Bool) (m : Mark) :
    m ∈ (outer.copied inner side).owner.marks ↔ m ∈ inner.owner.marks ∧
      ∃ p ∈ outer.group side, m.copies[depth outer.owner]? = some p := by
  have sub : ∀ p ∈ outer.group side, p ∈ outer.base.left ++ outer.base.right := by
    cases side
    · exact fun _ hp => List.mem_append_left _ hp
    · exact fun _ hp => List.mem_append_right _ hp
  simpa [Descriptor.copied,fork,Descriptor.objectBase,History.intervalBase,nested] using
    restrict_marks outer.owner object _ _ sub m

/-- A marked beta step supplies a witness for exactly the row named by the
    actual source use. The tested mark is read *after* capture-avoiding
    substitution, at an arbitrary address inside the inserted argument. -/
theorem inst_row (outer inner : Descriptor) (valid : Valid t outer) (fork : inner.front = false)
    (independent : outer.objectBase inner = inner.owner)
    (body arg : Marked) (v p : Source.Addr) (use old o : Mark)
    (variableAt : Source.subtermAt body.erase v = some (.var (v.count .body)))
    (atUse : markAt body v = some use) (atObject : markAt arg p = some old)
    (owner : o ∈ outer.owner.marks) (context : use.copies = o.copies)
    (obj : old ∈ inner.owner.marks) (side : Bool) (branch : use.origin ∈ outer.group side) :
    ∃ m, markAt (inst body arg) (v ++ p) = some m ∧ m ∈ (outer.copied inner side).owner.marks ∧
      m ∉ (outer.copied inner (!side)).owner.marks := by
  have found := Development.mark_after_inst body arg v p use variableAt atUse
  rw [atObject] at found
  let m := Lineage.inserted use old
  have belongs : m ∈ (outer.copied inner side).owner.marks := by
    simp only [Descriptor.copied,fork,Bool.false_eq_true,if_false,independent]
    apply (mem_copy ..).mpr
    exact ⟨o,owner,use.origin,branch,old,obj,by cases use; simp_all [m,Lineage.inserted]⟩
  refine ⟨m,found,belongs,?_⟩
  have apart := ResidualRequests.disjoint_marks valid.lexical inner
  cases side <;> simp only [Bool.not_true,Bool.not_false,Descriptor.copied,fork,Bool.false_eq_true,if_false] at *
  · exact apart m belongs
  · exact fun cross => apart m cross belongs

def rowContains (u : RefState) (f : Frame) (side : Bool) (m : Mark) : Prop :=
  ∃ d, ResidualRequests.requestAt u (f.before.nextId + (if side then 1 else 0)) = some d ∧
    m ∈ d.owner.marks

/-- Relate the *actual* two negative grid outputs to a source beta event
    supplied by its input subterms and occurrence addresses. No post-step
    source mark, output descriptor or physical key is supplied by the caller. -/
theorem source_step_at_comm (closed : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (edge : RefFire o r f u) (comm : f.action.pairing = some false) :
    ∃ outer inner, ResidualRequests.requestAt r f.positiveId = some outer ∧
      ResidualRequests.requestAt r f.negativeId = some inner ∧
      (inner.front = false → outer.objectBase inner = inner.owner →
      ∀ (body arg : Marked) (v p : Source.Addr) (use old owner : Mark) (side : Bool),
        Source.subtermAt body.erase v = some (.var (v.count .body)) →
        markAt body v = some use → markAt arg p = some old →
        owner ∈ outer.owner.marks → use.copies = owner.copies →
        old ∈ inner.owner.marks → use.origin ∈ outer.group side →
        ∃ m, markAt (inst body arg) (v ++ p) = some m ∧ rowContains u f side m ∧
          ¬ rowContains u f (!side) m) := by
  obtain ⟨outer,inner,hp,hn,rows,_⟩ := NativeResidualRequests.comm_rows closed pre edge comm
  refine ⟨outer,inner,hp,hn,?_⟩
  intro fork independent body arg v p use old owner side atVar atUse atObj inOwner ctx inObj inGroup
  obtain ⟨m,seen,yes,no⟩ := inst_row outer inner (ResidualRequests.requestAt_valid closed pre hp)
    fork independent body arg v p use old owner atVar atUse atObj inOwner ctx inObj side inGroup
  refine ⟨m,seen,⟨_,(rows side).2,yes⟩,?_⟩
  rintro ⟨d,hit,mem⟩
  rw [(rows (!side)).2] at hit
  exact no (Option.some.inj hit ▸ mem)

end S8S10.PortOrigin.ResidualBindingWindows
