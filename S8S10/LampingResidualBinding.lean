import S8S10.LampingWirePreimages
import Lamping.Lambda.ArgumentResidualScope

namespace S8S10.PortOrigin.LampingResidualBinding

open Lamping Lambda.Labelled
open LampingWirePreimages (Binds)

/-- In a single beta, two residuals of the same occurrence cannot both
    enclose the same leaf unless they are the same residual. This also
    covers a retained/context occurrence and an arbitrary open argument. -/
theorem one_enclosing_copy (left : BetaNodePreimage body arg site x old)
    (right : BetaNodePreimage body arg site y old) (lx : x <+: v) (ly : y <+: v) : x = y := by
  rcases left.coordinates with ⟨rfl,out⟩ | ⟨p,_,rfl,ep,_⟩ | ⟨q,p,_,occ,rfl,ep,_⟩
  · rcases right.coordinates with ⟨eq,_⟩ | ⟨r,_,_,er,_⟩ | ⟨k,r,_,_,_,er,_⟩
    · exact eq.symm
    · exact (out ⟨_,by rw [er,List.append_assoc]⟩).elim
    · exact (out ⟨_,by rw [er,List.append_assoc]⟩).elim
  · rcases right.coordinates with ⟨rfl,out⟩ | ⟨r,_,rfl,er,_⟩ | ⟨k,r,_,_,_,er,_⟩
    · exact (out ⟨_,by rw [ep,List.append_assoc]⟩).elim
    · exact congrArg (site ++ ·) (List.append_cancel_left (ep.symm.trans er))
    · have bad := List.append_cancel_left (show site ++ (.fn :: .body :: p) = site ++ (.arg :: r) by
        simpa [List.append_assoc] using ep.symm.trans er)
      cases bad
  · rcases right.coordinates with ⟨rfl,out⟩ | ⟨r,_,_,er,_⟩ | ⟨k,r,_,other,rfl,er,_⟩
    · exact (out ⟨_,by rw [ep,List.append_assoc]⟩).elim
    · have bad := List.append_cancel_left (show site ++ (.arg :: p) = site ++ (.fn :: .body :: r) by
        simpa [List.append_assoc] using ep.symm.trans er)
      cases bad
    · have pr := List.append_cancel_left (ep.symm.trans er)
      have l : site ++ q <+: v := (List.prefix_append ..).trans lx
      have h : site ++ k <+: v := (List.prefix_append ..).trans ly
      have equal : q = k := by
        rcases List.prefix_or_prefix_of_prefix l h with qr | rq
        · apply Lambda.variable_prefix_eq occ other
          obtain ⟨tail,e⟩ := qr
          exact ⟨tail,List.append_cancel_left (as := site) (by simpa [List.append_assoc] using e.symm)⟩
        · apply Eq.symm
          apply Lambda.variable_prefix_eq other occ
          obtain ⟨tail,e⟩ := rq
          exact ⟨tail,List.append_cancel_left (as := site) (by simpa [List.append_assoc] using e.symm)⟩
      rw [equal,pr]

theorem unique_owner (h : Binds t v b) (k : Binds t v c) : b = c := by
  obtain ⟨a,z,body,q,av,bb,split⟩ := h
  obtain ⟨a',z',body',q',av',bc,split'⟩ := k
  let x : SyntaxIncidence.ProperPosition t := ⟨b,.inr ⟨_,_,bb⟩⟩
  let y : SyntaxIncidence.ProperPosition t := ⟨c,.inr ⟨_,_,bc⟩⟩
  have one : SyntaxIncidence.Target t v (some x) := .inr ⟨_,_,_,_,q,av,bb,split,rfl⟩
  have two : SyntaxIncidence.Target t v (some y) := .inr ⟨_,_,_,_,q',av',bc,split',rfl⟩
  exact congrArg Subtype.val (Option.some.inj (SyntaxIncidence.Target.unique one two))

private theorem encloses (bound : Binds term v b) : b <+: v := by
  obtain ⟨_,_,_,q,_,_,split⟩ := bound
  exact ⟨.body :: q,split.symm⟩

/-- The candidate owner is selected by its old occurrence and the
    scope of this copy. No de Bruijn index is tested by this selection. -/
theorem step_iff (step : StepAt site src dst) (closed : Lambda.Closed src.erase)
    (redex : src.subterm site = some (.app β (.lam α body) arg))
    (leaf : BetaNodePreimage body arg site v oldV) (binder : BetaNodePreimage body arg site b oldB)
    (atV : dst.subterm v = some (.var stamp index)) :
    Binds dst v b ↔ Binds src oldV oldB ∧ b <+: v := by
  obtain ⟨owner,q,c,lam,split,atLam,_,_,depth⟩ :=
    LTerm.closed_variable_binder (step.betaAt.beta.scoped closed) atV
  have actual : Binds dst v owner := ⟨stamp,c,lam,q,depth ▸ atV,atLam,split⟩
  obtain ⟨old,origin⟩ := step.beta_node_preimage redex atLam
  have original := LampingWirePreimages.step_binds step redex leaf origin actual
  constructor
  · intro h
    exact ⟨LampingWirePreimages.step_binds step redex leaf binder h,encloses h⟩
  · rintro ⟨prior,inside⟩
    cases unique_owner prior original
    exact one_enclosing_copy origin binder (encloses actual) inside ▸ actual

/-- The history records only the two occurrence preimages and enclosure at
    each successor. There is no final lexical binding or fan answer field. -/
inductive Tracks : {ps : List Lambda.Path} → {src dst : LTerm} → History ps src dst →
    Lambda.Path → Lambda.Path → Lambda.Path → Lambda.Path → Prop where
  | nil (t : LTerm) (v b : Lambda.Path) : Tracks (.nil t) v b v b
  | cons {step : StepAt site src mid} {rest : History ps mid dst}
      (redex : src.subterm site = some (.app β (.lam α body) arg))
      (leaf : BetaNodePreimage body arg site mv ov) (binder : BetaNodePreimage body arg site mb ob)
      (scope : mb <+: mv) (tail : Tracks rest mv mb v b) : Tracks (.cons step rest) ov ob v b

theorem Tracks.leaf_origin {hist : History ps src dst} (track : Tracks hist ov ob v b) :
    BetaNodeHistoryPreimage hist v ov := by
  induction track with
  | nil => exact .nil _ _
  | cons redex leaf binder scope tail ih =>
    exact .one (step := by assumption) redex leaf ih

theorem Tracks.sound {hist : History ps src dst} (trace : Tracks hist ov ob v b)
    (closed : Lambda.Closed src.erase) (bound : Binds src ov ob) (atV : dst.subterm v = some (.var stamp index)) :
    Binds dst v b := by
  induction trace with
  | nil => exact bound
  | cons redex leaf binder scope tail ih =>
    rename_i step rest
    obtain ⟨node,atOld,_,tag⟩ := tail.leaf_origin.lastAtom_constructor atV
    cases node with
    | lam | app => contradiction
    | var => exact ih (step.betaAt.beta.scoped closed) ((step_iff step closed redex leaf binder atOld).mpr ⟨bound,scope⟩) atV

theorem tracks_iff (hist : History ps src dst) (closed : Lambda.Closed src.erase)
    (atV : dst.subterm v = some (.var stamp index)) :
    Binds dst v b ↔ ∃ ov ob, Binds src ov ob ∧ Tracks hist ov ob v b := by
  refine ⟨fun bound => ?_,fun ⟨_,_,bound,trace⟩ => trace.sound closed bound atV⟩
  induction hist with
  | nil => exact ⟨v,b,bound,.nil _ _ _⟩
  | cons step rest ih =>
    obtain ⟨mv,mb,middle,tail⟩ := ih (step.betaAt.beta.scoped closed) atV bound
    obtain ⟨_,_,_,_,av,ab,_⟩ := (show Binds _ _ _ from middle)
    obtain ⟨_,_,_,_,redex,_⟩ := step.head_lookups
    obtain ⟨ov,leaf⟩ := step.beta_node_preimage redex av
    obtain ⟨ob,binder⟩ := step.beta_node_preimage redex ab
    exact ⟨ov,ob,LampingWirePreimages.step_binds step redex leaf binder middle,
      .cons (step := step) redex leaf binder (encloses middle) tail⟩

/-- Only the variable constructor is inspected at the final leaf. Ownership
    is tested on the source and propagated through copy coordinates. -/
def fromSource {src dst : LTerm} (hist : History ps src dst) (v b : Source.Addr) : Prop :=
  (∃ stamp k, dst.subterm (v.map LampingProjection.direction) = some (.var stamp k)) ∧
  ∃ ov ob, Binds src ov ob ∧ Tracks hist ov ob (v.map LampingProjection.direction) (b.map LampingProjection.direction)

theorem fromSource_iff (hist : History ps src dst) (closed : Lambda.Closed src.erase)
    (endAt : dst.erase = LampingProjection.encode t) :
    fromSource hist v b ↔ Source.binderAt t v = some b := by
  rw [← LampingWirePreimages.binds_iff endAt]
  constructor
  · rintro ⟨⟨_,_,leaf⟩,old⟩
    exact (tracks_iff hist closed leaf).mpr old
  · intro h
    obtain ⟨a,_,_,q,leaf,_,_⟩ := (show Binds _ _ _ from h)
    exact ⟨⟨a,_,leaf⟩,(tracks_iff hist closed leaf).mp h⟩

/-- Identifying just the unlabelled reduct suffices for lexical ownership.
    The histories may differ in length, labels, and contraction order. -/
theorem histories_agree (left : History ps src dst) (right : History qs other last)
    (cl : Lambda.Closed src.erase) (cr : Lambda.Closed other.erase)
    (el : dst.erase = LampingProjection.encode t) (er : last.erase = LampingProjection.encode t) :
    fromSource left v b ↔ fromSource right v b :=
  (fromSource_iff left cl el).trans (fromSource_iff right cr er).symm

end S8S10.PortOrigin.LampingResidualBinding
