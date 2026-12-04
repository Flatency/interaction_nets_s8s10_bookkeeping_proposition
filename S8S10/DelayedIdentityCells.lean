import S8S10.IdentityOperandCells
import S8S10.SourceHistoryPrefix

namespace S8S10.PortOrigin.DelayedIdentityCells

open Source (Addr binderAt)
open Development (Mark Marked Image inst liftImage)
open FiniteSourceHistory (initial step run)
open IdentityOperandMarks (applied identityUse mapMarks)
local notation "unmark" => IdentityOperandMarks.decode
open IdentityOperandCells (Candidates wire cell read report choice mapPair mapCells)
open RepeatedSource (markAt)
open CompiledForkBeta (stamp)

abbrev strip := mapMarks unmark

private def tags (xs : List Addr) : List Addr :=
  xs.filterMap fun | .arg :: p => some p | _ => none

private def ArgMark (m : Mark) : Prop := ∃ p, m.origin = .arg :: p

private def Good : Marked → Prop
  | .var m _ => ArgMark m
  | .lam m b => ArgMark m ∧ Good b
  | .app m f a => ArgMark m ∧ Good f ∧ Good a

private theorem good_push (s : Marked) (h : Good s) (xs : List Addr) : Good (s.push xs) := by
  induction s with
  | var => exact h
  | lam _ _ ih => exact ⟨h.1,ih h.2⟩
  | app _ _ _ hf ha => exact ⟨h.1,hf h.2.1,ha h.2.2⟩

private theorem good_rename (s : Marked) (h : Good s) (ρ : Nat → Nat) : Good (s.rename ρ) := by
  induction s generalizing ρ <;> simp_all [Marked.rename, Good]

private theorem push (s : Marked) (xs : List Addr) : strip (s.push xs) = (strip s).push (tags xs) := by
  have eq (m : Mark) : unmark ⟨m.origin,xs ++ m.copies⟩ = ⟨(unmark m).origin,tags xs ++ (unmark m).copies⟩ := by
    simp [tags,IdentityOperandMarks.decode,List.filterMap_append] <;> rfl
  induction s with
  | var m k => exact congrArg (Marked.var · k) (eq m)
  | lam m b ih =>
    have e := congr (congrArg Marked.lam (eq m)) ih
    exact e
  | app m f a hf ha =>
    have e := congr (congr (congrArg Marked.app (eq m)) hf) ha
    exact e

private theorem rename (s : Marked) (ρ : Nat → Nat) : strip (s.rename ρ) = (strip s).rename ρ := by
  induction s generalizing ρ <;> simp_all [strip,mapMarks,Marked.rename]

private def image : Image → Image
  | .index k => .index k
  | .actual a => .actual (strip a)

private def GoodImage : Image → Prop
  | .index _ => True
  | .actual a => Good a

private theorem lift_good (σ : Nat → Image) (h : ∀ k, GoodImage (σ k)) (k : Nat) : GoodImage (liftImage σ k) := by
  cases k with
  | zero => trivial
  | succ k =>
    specialize h k
    cases e : σ k with
    | index n => simp [liftImage,e,GoodImage]
    | actual a => rw [e] at h; simp [liftImage,e,GoodImage,good_rename a h]

private theorem lift_image (σ : Nat → Image) : (fun k => image (liftImage σ k)) = liftImage (fun j => image (σ j)) := by
  funext k
  cases k with
  | zero => rfl
  | succ k => cases h : σ k <;> simp [image,liftImage,h,rename]

private theorem good_subst (s : Marked) (g : Good s) (σ : Nat → Image) (imgs : ∀ k, GoodImage (σ k)) :
    Good (s.subst σ) := by
  induction s generalizing σ with
  | var m k =>
    specialize imgs k
    cases e : σ k with
    | index n => simpa [Marked.subst,e,Good] using g
    | actual a => rw [e] at imgs; simpa [Marked.subst,e] using good_push a imgs _
  | lam m b ih => exact ⟨g.1,ih g.2 _ (lift_good _ imgs)⟩
  | app m f a hf ha => exact ⟨g.1,hf g.2.1 _ imgs,ha g.2.2 _ imgs⟩

private theorem subst (s : Marked) (g : Good s) (σ : Nat → Image) :
    strip (s.subst σ) = (strip s).subst (fun k => image (σ k)) := by
  induction s generalizing σ with
  | var m k =>
    obtain ⟨p,orig⟩ := g
    cases h : σ k with
    | index => simp [Marked.subst,strip,mapMarks,h,image]
    | actual a =>
      change strip (match σ k with | .index j => Marked.var m j | .actual a => a.push _) = _
      simp only [h,push]
      change (strip a).push (tags (m.copies ++ [m.origin])) =
        (match image (σ k) with | .index j => Marked.var (unmark m) j | .actual obj => obj.push _)
      simp [h,image,tags,IdentityOperandMarks.decode,List.filterMap_append,orig] <;> rfl
  | lam m b ih => exact congrArg (Marked.lam (unmark m)) ((ih g.2 (liftImage σ)).trans (congrArg (strip b).subst (lift_image σ)))
  | app m f a hf ha =>
    have e := congr (congrArg (Marked.app (unmark m)) (hf g.2.1 σ)) (ha g.2.2 σ)
    exact e

private theorem inst_eq (b a : Marked) (gb : Good b) : strip (inst b a) = inst (strip b) (strip a) := by
  unfold inst
  rw [subst _ gb]
  apply congrArg (strip b).subst
  funext k
  cases k <;> rfl

private theorem inst_good (b a : Marked) (gb : Good b) (ga : Good a) : Good (inst b a) := by
  apply good_subst b gb
  intro k
  cases k <;> first | exact ga | trivial

private theorem step_eq (s : Marked) (g : Good s) (p : Addr) :
    step (strip s) p = (step s p).map strip := by
  induction s generalizing p with
  | var m k => cases p with | nil => rfl | cons d _ => cases d <;> rfl
  | lam m b ih =>
    cases p with
    | nil => rfl
    | cons d p =>
      cases d <;> try rfl
      change step (.lam (unmark m) (strip b)) (.body :: p) = _
      rw [FiniteSourceHistory.step_body,FiniteSourceHistory.step_body,ih g.2]
      cases step b p <;> rfl
  | app m f a hf ha =>
    cases p with
    | nil => cases f with
             | var | app => rfl
             | lam _ b => exact congrArg some (inst_eq b a g.2.1.2).symm
    | cons d p =>
      cases d with
      | body => cases f <;> rfl
      | fn =>
        change step (.app (unmark m) (strip f) (strip a)) (.fn :: p) = _
        rw [FiniteSourceHistory.step_fn,FiniteSourceHistory.step_fn,hf g.2.1]
        cases step f p <;> rfl
      | arg =>
        change step (.app (unmark m) (strip f) (strip a)) (.arg :: p) = _
        rw [FiniteSourceHistory.step_arg,FiniteSourceHistory.step_arg,ha g.2.2]
        cases step a p <;> rfl

private theorem step_good (s : Marked) (g : Good s) (p : Addr) (hit : step s p = some u) : Good u := by
  induction s generalizing p u with
  | var m k => cases p with | nil => cases hit | cons d _ => cases d <;> cases hit
  | lam m b ih =>
    cases p with
    | nil => cases hit
    | cons d p =>
      cases d <;> try cases hit
      rw [FiniteSourceHistory.step_body,Option.map_eq_some_iff] at hit
      obtain ⟨x,hx,rfl⟩ := hit
      exact ⟨g.1,ih g.2 _ hx⟩
  | app m f a hf ha =>
    cases p with
    | nil => cases f with
             | var | app => cases hit
             | lam _ b => cases hit; exact inst_good b a g.2.1.2 g.2.2
    | cons d p =>
      cases d with
      | body => cases f <;> cases hit
      | fn =>
        rw [FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at hit
        obtain ⟨x,hx,rfl⟩ := hit
        exact ⟨g.1,hf g.2.1 _ hx,g.2.2⟩
      | arg =>
        rw [FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at hit
        obtain ⟨x,hx,rfl⟩ := hit
        exact ⟨g.1,g.2.1,ha g.2.2 _ hx⟩

private theorem run_eq (s : Marked) (g : Good s) (xs : List Addr) :
    run (strip s) xs = (run s xs).map strip := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    rw [run,run,step_eq s g]
    cases hit : step s p with
    | none => rfl
    | some u => exact ih u (step_good s g p hit)

private theorem run_good (s : Marked) (g : Good s) (xs : List Addr) (hit : run s xs = some u) : Good u := by
  induction xs generalizing s with
  | nil => cases hit; exact g
  | cons p xs ih =>
    obtain ⟨v,hv,hu⟩ := Option.bind_eq_some_iff.mp hit
    exact ih v (step_good s g p hv) hu

private def head (u : Marked) : Marked :=
  .app ⟨[],[]⟩ (.lam ⟨[.fn],[]⟩ (.var ⟨identityUse,[]⟩ 0)) u

private theorem inside (u : Marked) (xs : List Addr) :
    run (head u) (xs.map (Branch.arg :: ·)) = (run u xs).map head := by
  induction xs generalizing u with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons,run]
    change (step (.app _ _ u) (.arg :: p)).bind _ = _
    rw [FiniteSourceHistory.step_arg]
    cases h : step u p with
    | none => rfl
    | some v => exact ih v

private theorem stamped (t : Term) : initial t = stamp [] t := by
  have hit := CompiledForkBeta.initial_subtree t []
  simpa [RepeatedLocalHistory.subtree,Source.subtermAt] using hit

private theorem stamp_good (t : Term) (p : Addr) : Good (stamp (.arg :: p) t) := by
  induction t generalizing p with
  | var => exact ⟨p,rfl⟩
  | lam _ ih => exact ⟨⟨p,rfl⟩,ih (p ++ [Branch.body])⟩
  | app _ _ hf ha => exact ⟨⟨p,rfl⟩,hf (p ++ [Branch.fn]),ha (p ++ [Branch.arg])⟩

private theorem stamp_eq (t : Term) (p : Addr) : strip (stamp (.arg :: p) t) = stamp p t := by
  induction t generalizing p with
  | var => rfl
  | lam _ ih => exact congrArg (Marked.lam ⟨p,[]⟩) (ih (p ++ [Branch.body]))
  | app _ _ hf ha =>
    have e := congr (congrArg (Marked.app ⟨p,[]⟩) (hf (p ++ [Branch.fn]))) (ha (p ++ [Branch.arg]))
    exact e

private theorem ignore_wrapper (u : Marked) : strip (u.push [identityUse]) = strip u := by
  rw [push]
  have nil_push (s : Marked) : s.push [] = s := by
    induction s <;> simp_all [Marked.push] <;> rfl
  exact nil_push _

/-- Reduce inside the operand, fire the enclosing identity, then continue at the root. -/
def schedule (before after : List Addr) : List Addr :=
  before.map (Branch.arg :: ·) ++ [] :: after

theorem decoded_run (t : Term) (before after : List Addr) :
    (run (initial (applied t)) (schedule before after)).map strip = run (initial t) (before ++ after) := by
  rw [stamped,stamped]
  change (run (head (stamp [.arg] t)) _).map strip = _
  rw [schedule,FiniteSourceHistory.run_append,inside,FiniteSourceHistory.run_append]
  have pre := run_eq (stamp [.arg] t) (stamp_good t []) before
  rw [stamp_eq] at pre
  rw [pre]
  cases h : run (stamp [.arg] t) before with
  | none => rfl
  | some v =>
    change (run (v.push [identityUse]) after).map strip = run (strip v) after
    have hv := run_good _ (stamp_good t []) _ h
    rw [←run_eq _ (good_push v hv _) _,ignore_wrapper]

private theorem erase_strip (s : Marked) : (strip s).erase = s.erase := by
  induction s <;> simp_all [strip,mapMarks,Marked.erase]

private theorem mark_strip (s : Marked) (p : Addr) :
    markAt (strip s) p = (markAt s p).map unmark := by
  induction s generalizing p with
  | var => cases p with | nil => rfl | cons d _ => cases d <;> rfl
  | lam _ b ih => cases p with | nil => rfl | cons d _ => cases d <;> first | rfl | exact ih _
  | app _ f a hf ha => cases p with | nil => rfl | cons d _ => cases d <;> first | rfl | exact hf _ | exact ha _

private theorem wire_strip (s : Marked) (p : Addr) :
    wire (strip s) p = (wire s p).map (mapPair unmark) := by
  simp only [wire,erase_strip,mark_strip]
  cases h : binderAt s.erase p with
  | none => rfl
  | some b => simp only [Option.bind_eq_bind,Option.bind_some]; cases markAt s p <;> cases markAt s b <;> rfl

private theorem cell_strip (s : Marked) (ps : List Addr) :
    cell (strip s) ps = (cell s ps).map (List.map (mapPair unmark)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold cell at *
    simp only [List.mapM_cons,wire_strip,ih]
    cases wire s p <;> cases List.mapM (wire s) ps <;> rfl

private theorem read_strip (s : Marked) (ps : Candidates) :
    read (strip s) ps = mapCells unmark (read s ps) :=
  funext fun i => funext fun j => cell_strip s (ps i j)

/-- Project every variable and binder mark of the wrapped four-port report
    back into the operand. Empty cells and failed reads are preserved too. -/
theorem decoded_report (t : Term) (before after : List Addr) (ps : Candidates) :
    (report (applied t) (schedule before after) ps).map (mapCells unmark) =
      report t (before ++ after) ps := by
  unfold report
  rw [←decoded_run t before after]
  cases run (initial (applied t)) (schedule before after) <;> simp [read_strip]

theorem choice_eq (t : Term) (before after : List Addr) (ps : Candidates) :
    choice (applied t) (schedule before after) ps = choice t (before ++ after) ps := by
  unfold choice
  rw [←decoded_report t before after ps]
  cases report (applied t) (schedule before after) ps <;> simp [IdentityOperandCells.select_mapCells]

/-- Each enclosing identity may fire at its own cut in the entire inner script.
    In particular the outer identity can fire before or after the inner one. -/
inductive Wrapping : Term → List Addr → Term → List Addr → Nat → Prop where
  | refl : Wrapping t xs t xs 0
  | wrap (inside : Wrapping t xs u (before ++ after) n) :
      Wrapping t xs (applied u) (schedule before after) (n + 1)

/-- Forget one enclosing identity at a time, from outside in. -/
def project : Nat → FanJointWitness.Cells → FanJointWitness.Cells
  | 0 => id
  | n + 1 => project n ∘ mapCells unmark

theorem wrapping_report (w : Wrapping t xs u ys n) (ps : Candidates) :
    (report u ys ps).map (project n) = report t xs ps := by
  induction w with
  | refl => simp [project]
  | @wrap _ pre post n inside ih =>
    rw [←ih,←decoded_report _ pre post]
    simp [project,Option.map_map]

theorem wrapping_choice (w : Wrapping t xs u ys n) (ps : Candidates) :
    choice u ys ps = choice t xs ps := by
  induction w with
  | refl => rfl
  | wrap _ ih => exact (choice_eq ..).trans ih

/-- The closed term I (I I) distinguishes a root-first and a root-last script
    on both raw endpoint histories. Both scripts leave a single bound variable. -/
theorem order_changes_raw_histories :
    ∃ t : Term, t.Closed ∧
      let observe := fun xs => (run (initial t) xs).bind (fun s => wire s [.body])
      let outer := identityUse
      let inner := Branch.arg :: identityUse
      let useAddr :=  [Branch.arg,.arg,.body]
      let binder := [Branch.arg,.arg]
      observe [[],[]] = some (⟨useAddr,[outer,inner,outer]⟩,⟨binder,[outer,inner,outer]⟩) ∧
      observe [[.arg],[]] = some (⟨useAddr,[outer,inner]⟩,⟨binder,[outer,inner]⟩) := by
  exact ⟨applied (applied (.lam (.var 0))), by simp [Term.Closed,Term.Scoped], rfl, rfl⟩

/-- A diagonal candidate makes the difference visible directly in the four-cell report. -/
theorem raw_reports_differ :
    let t := applied (applied (.lam (.var 0)))
    let ps : Candidates := fun i j => if i = j then [[.body]] else []
    report t [[],[]] ps ≠ report t [[.arg],[]] ps := by
  intro t ps e
  have cellEq := congrArg (fun r : Option FanJointWitness.Cells => r.bind fun cells => cells false false) e
  cases cellEq

/-- Addresses separate at the two children of an application, possibly under a context. -/
inductive Apart : Addr → Addr → Prop where
  | arms (p q : Addr) : Apart (.fn :: p) (.arg :: q)
  | symm : Apart p q → Apart q p
  | under (d : Branch) : Apart p q → Apart (d :: p) (d :: q)

private def frame (s : Marked) (d : Branch) : Option (Marked × (Marked → Marked)) :=
  match s,d with
  | .lam m b,.body => some (b,.lam m)
  | .app m f a,.fn => some (f,fun u => .app m u a)
  | .app m f a,.arg => some (a,.app m f)
  | _,_ => none

private theorem step_frame (s : Marked) (d : Branch) (p : Addr) :
    step s (d :: p) = (frame s d).bind fun z => (step z.1 p).map z.2 := by
  cases s with
  | var => cases d <;> rfl
  | lam => cases d <;> first | rfl | apply FiniteSourceHistory.step_body
  | app _ f a =>
    cases d with
    | body => cases f <;> rfl
    | fn => apply FiniteSourceHistory.step_fn
    | arg => apply FiniteSourceHistory.step_arg

private theorem frame_put (h : frame s d = some (child,put)) (u : Marked) :
    frame (put u) d = some (u,put) := by
  cases s <;> cases d <;> cases h <;> rfl

private theorem run_under (s : Marked) (d : Branch) (p : Addr) (ps : List Addr) :
    run s ((p :: ps).map (d :: ·)) = (frame s d).bind fun z => (run z.1 (p :: ps)).map z.2 := by
  induction ps generalizing s p with
  | nil =>
    simp only [List.map_cons,List.map_nil,run,step_frame]
    cases frame s d with
    | none => rfl
    | some z => simp
  | cons q qs ih =>
    change (step s (d :: p)).bind (fun v => run v ((q :: qs).map (d :: ·))) = _
    rw [step_frame]
    cases e : frame s d with
    | none => rfl
    | some z =>
      obtain ⟨child,put⟩ := z
      simp only [Option.bind_some]
      rw [show run child (p :: q :: qs) = (step child p).bind (fun v => run v (q :: qs)) from rfl]
      cases h : step child p with
      | none => rfl
      | some v =>
        change run (put v) ((q :: qs).map (d :: ·)) = (run v (q :: qs)).map put
        rw [ih,frame_put e]
        rfl

private theorem arms (s : Marked) (p q : Addr) :
    run s [.fn :: p,.arg :: q] = run s [.arg :: q,.fn :: p] := by
  cases s with
  | var | lam => rfl
  | app m f a =>
    simp only [run,FiniteSourceHistory.step_fn,FiniteSourceHistory.step_arg]
    cases ef : step f p <;> cases ea : step a q <;>
      simp [FiniteSourceHistory.step_arg,FiniteSourceHistory.step_fn,ef,ea]

theorem apart_swap (s : Marked) (independent : Apart p q) :
    run s [p,q] = run s [q,p] := by
  induction independent generalizing s with
  | arms => apply arms
  | symm _ ih => exact (ih _).symm
  | @under p q d _ ih =>
    change run s ([p,q].map (d :: ·)) = run s ([q,p].map (d :: ·))
    rw [run_under,run_under]
    cases frame s d with
    | none => rfl
    | some z => exact congrArg (Option.map z.2) (ih z.1)

/-- The generators here compare only syntax-tree addresses. -/
inductive Swaps : List Addr → List Addr → Prop where
  | refl : Swaps xs xs
  | swap (independent : Apart p q) (pre post : List Addr) :
      Swaps (pre ++ [p,q] ++ post) (pre ++ [q,p] ++ post)
  | trans : Swaps xs ys → Swaps ys zs → Swaps xs zs

theorem swaps_run (h : Swaps xs ys) (s : Marked) : run s xs = run s ys := by
  induction h generalizing s with
  | refl => rfl
  | swap ind pre post =>
    simp only [FiniteSourceHistory.run_append]
    cases run s pre with
    | none => rfl
    | some v => simp [apart_swap v ind]
  | trans _ _ ih₁ ih₂ => exact (ih₁ s).trans (ih₂ s)

/-- Independently delayed wrappers and finitely many disjoint source beta
    swaps yield exactly the same projected four cells, including their marks. -/
theorem schedules_report (left : Wrapping t xs u ys n) (right : Wrapping t xs' v zs k)
    (independent : Swaps xs xs') (ps : Candidates) :
    (report u ys ps).map (project n) = (report v zs ps).map (project k) := by
  rw [wrapping_report left,wrapping_report right]
  unfold report
  rw [swaps_run independent]

end S8S10.PortOrigin.DelayedIdentityCells
