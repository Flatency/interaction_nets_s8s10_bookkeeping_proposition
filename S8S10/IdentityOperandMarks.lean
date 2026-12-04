import S8S10.CompiledForkBeta
import S8S10.PortOriginLineage
import S8S10.LexicalWireMarks

namespace S8S10.PortOrigin.IdentityOperandMarks

open Source (Addr)
open Development (Mark Marked Image inst liftImage)
open FiniteSourceHistory (initial step run)
open RepeatedSource (markAt)
open CompiledForkBeta (stamp)

abbrev applied (t : Term) := Term.app (.lam (.var 0)) t

/-- Original address of the single variable of the wrapper identity. -/
def identityUse : Addr := [.fn,.body]

/-- Each copied use contributes its whole transformed history and then its
    transformed origin. Thus the wrapper address separates consecutive uses. -/
def trail (xs : List Addr) : List Addr := xs.flatMap fun p => [identityUse,Branch.arg :: p]

def encode (m : Mark) : Mark := ⟨.arg :: m.origin,trail m.copies ++ [identityUse]⟩

theorem inserted (use obj : Mark) :
    encode (Lineage.inserted use obj) = Lineage.inserted (encode use) (encode obj) := by
  simp [encode,Lineage.inserted,trail,List.flatMap_append,List.append_assoc]

/-- Drop only the wrapper's contribution and remove the argument prefix from
    the retained use addresses. This is a left inverse on the image of encode. -/
def decode (m : Mark) : Mark :=
  ⟨m.origin.drop 1,m.copies.filterMap fun | .arg :: p => some p | _ => none⟩

theorem decode_encode (m : Mark) : decode (encode m) = m := by
  obtain ⟨p,xs⟩ := m
  have restore (l : List Addr) :
      (trail l).filterMap (fun | .arg :: q => some q | _ => none) = l := by
    induction l with
    | nil => rfl
    | cons x l ih => simpa [trail,identityUse] using congrArg (x :: ·) ih
  simp [decode,encode,identityUse,List.filterMap_append,restore]

theorem encode_injective : Function.Injective encode := fun _ _ h =>
  (decode_encode _).symm.trans ((congrArg decode h).trans (decode_encode _))

def mapMarks (f : Mark → Mark) : Marked → Marked
  | .var m k => .var (f m) k
  | .lam m b => .lam (f m) (mapMarks f b)
  | .app m g a => .app (f m) (mapMarks f g) (mapMarks f a)

abbrev lift := mapMarks encode

theorem unlift (s : Marked) : mapMarks decode (lift s) = s := by
  induction s <;> simp_all [lift,mapMarks,decode_encode]

theorem erase (s : Marked) : (lift s).erase = s.erase := by
  induction s <;> simp_all [lift,mapMarks,Marked.erase]

theorem at_path (s : Marked) (p : Addr) : markAt (lift s) p = (markAt s p).map encode := by
  induction s generalizing p with
  | var => cases p with | nil => rfl | cons d _ => cases d <;> rfl
  | lam _ b ih => cases p with | nil => rfl | cons d _ => cases d <;> first | rfl | exact ih _
  | app _ f a hf ha => cases p with | nil => rfl | cons d _ => cases d <;> first | rfl | exact hf _ | exact ha _

theorem mark_iff (s : Marked) (p : Addr) (m : Mark) : markAt (lift s) p = some (encode m) ↔ markAt s p = some m := by
  rw [at_path]
  cases found : markAt s p <;> simp [encode_injective.eq_iff]

private theorem push (s : Marked) (tags : List Addr) : lift (s.push tags) = (lift s).push (trail tags) := by
  have eq (m : Mark) : encode ⟨m.origin,tags ++ m.copies⟩ = ⟨(encode m).origin,trail tags ++ (encode m).copies⟩ := by
    simp [encode,trail,List.flatMap_append,List.append_assoc]
  induction s with
  | var m k => exact congrArg (Marked.var · k) (eq m)
  | lam m b ih =>
    have e := congr (congrArg Marked.lam (eq m)) ih
    exact e
  | app m f a hf ha =>
    have e := congr (congr (congrArg Marked.app (eq m)) hf) ha
    exact e

private theorem rename (s : Marked) (ρ : Nat → Nat) : lift (s.rename ρ) = (lift s).rename ρ := by
  induction s generalizing ρ <;> simp_all [lift,mapMarks,Marked.rename]

private def image : Image → Image
  | .index k => .index k
  | .actual a => .actual (lift a)

private theorem lift_image (σ : Nat → Image) : (fun k => image (liftImage σ k)) = liftImage (fun j => image (σ j)) := by
  funext k
  cases k with
  | zero => rfl
  | succ k => cases h : σ k <;> simp [image,liftImage,h,rename]

private theorem subst (s : Marked) (σ : Nat → Image) : lift (s.subst σ) = (lift s).subst (fun k => image (σ k)) := by
  induction s generalizing σ with
  | var m k =>
    cases h : σ k with
    | index => simp [Marked.subst,lift,mapMarks,h,image]
    | actual a =>
      change lift (match σ k with | .index j => Marked.var m j | .actual a => a.push _) = _
      simp only [h,push]
      change (lift a).push (trail (m.copies ++ [m.origin])) =
        (match image (σ k) with | .index j => Marked.var (encode m) j | .actual obj => obj.push _)
      simp [h,image,trail,encode,List.flatMap_append,List.append_assoc]
  | lam m b ih => exact congrArg (Marked.lam (encode m)) ((ih (liftImage σ)).trans (congrArg (lift b).subst (lift_image σ)))
  | app m f a hf ha =>
    have e := congr (congrArg (Marked.app (encode m)) (hf σ)) (ha σ)
    exact e

theorem inst_eq (b a : Marked) : lift (inst b a) = inst (lift b) (lift a) := by
  unfold inst
  rw [subst]
  apply congrArg (lift b).subst
  funext k
  cases k <;> rfl

theorem step_eq (s : Marked) (p : Addr) : step (lift s) p = (step s p).map lift := by
  induction s generalizing p with
  | var m k => cases p with | nil => rfl | cons d _ => cases d <;> rfl
  | lam m b ih =>
    cases p with
    | nil => rfl
    | cons d p =>
      cases d <;> try rfl
      change step (.lam (encode m) (lift b)) (.body :: p) = _
      rw [FiniteSourceHistory.step_body,FiniteSourceHistory.step_body,ih]
      cases step b p <;> rfl
  | app m f a hf ha =>
    cases p with
    | nil => cases f with
             | var | app => rfl
             | lam _ b => exact congrArg some (inst_eq b a).symm
    | cons d p =>
      cases d with
      | body => cases f <;> rfl
      | fn =>
        change step (.app (encode m) (lift f) (lift a)) (.fn :: p) = _
        rw [FiniteSourceHistory.step_fn,FiniteSourceHistory.step_fn,hf]
        cases step f p <;> rfl
      | arg =>
        change step (.app (encode m) (lift f) (lift a)) (.arg :: p) = _
        rw [FiniteSourceHistory.step_arg,FiniteSourceHistory.step_arg,ha]
        cases step a p <;> rfl

theorem run_eq (s : Marked) (xs : List Addr) : run (lift s) xs = (run s xs).map lift := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih => rw [run,run,step_eq]; cases h : step s p <;> first | rfl | exact ih _

private theorem stamped (t : Term) : initial t = stamp [] t := by
  have hit := CompiledForkBeta.initial_subtree t []
  simpa [RepeatedLocalHistory.subtree,Source.subtermAt] using hit

private theorem stamp_arg (t : Term) (p : Addr) : (stamp (.arg :: p) t).push [identityUse] = lift (stamp p t) := by
  induction t generalizing p with
  | var => rfl
  | lam _ ih => exact congrArg (Marked.lam (encode ⟨p,[]⟩)) (ih (p ++ [Branch.body]))
  | app _ _ hf ha =>
    have e := congr (congrArg (Marked.app (encode ⟨p,[]⟩)) (hf (p ++ [Branch.fn]))) (ha (p ++ [Branch.arg]))
    exact e

theorem root_beta (t : Term) : step (initial (applied t)) [] = some (lift (initial t)) := by
  rw [stamped,stamped]
  exact congrArg some (stamp_arg t [])

theorem wrapped_run (t : Term) (xs : List Addr) :
    run (initial (applied t)) ([] :: xs) = (run (initial t) xs).map lift := by
  rw [run,root_beta]
  exact run_eq _ _

theorem run_iff (t : Term) (xs : List Addr) (s : Marked) :
    run (initial (applied t)) ([] :: xs) = some (lift s) ↔ run (initial t) xs = some s := by
  rw [wrapped_run]
  have inj : Function.Injective lift := fun x y e => (unlift x).symm.trans ((congrArg (mapMarks decode) e).trans (unlift y))
  cases h : run (initial t) xs <;> simp [inj.eq_iff]

/-- Observe the two ends of one real de Bruijn wire. Both endpoint marks
    are carried together, including any ancestry added by later beta steps. -/
theorem wire (path : run (initial t) xs = some s) (edge : Source.binderAt s.erase v = some b) :
    run (initial (applied t)) ([] :: xs) = some (lift s) ∧ Source.binderAt (lift s).erase v = some b ∧
    ∃ vm bm, markAt s v = some vm ∧ markAt s b = some bm ∧
      markAt (lift s) v = some (encode vm) ∧ markAt (lift s) b = some (encode bm) := by
  obtain ⟨varMark,bindMark⟩ := LexicalWireMarks.total s edge
  obtain ⟨vm,vg⟩ := Option.isSome_iff_exists.mp varMark
  obtain ⟨bm,bg⟩ := Option.isSome_iff_exists.mp bindMark
  exact ⟨(run_iff ..).mpr path,erase s ▸ edge,vm,bm,vg,bg,(mark_iff ..).mpr vg,(mark_iff ..).mpr bg⟩

end S8S10.PortOrigin.IdentityOperandMarks
