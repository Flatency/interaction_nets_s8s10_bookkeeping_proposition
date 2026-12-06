import S8S10.NativeKeyedScopedPublicBeta
import S8S10.NativeAnnLastWitness
import S8S10.NativeKeyedCopiedOperandSafe
import S8S10.NativeKeyedScopedAlignment
import S8S10.NativeKeyedOperandReentry

namespace S8S10.PortOrigin.NativeKeyedInsertedScopeRegression

open NativeAnnLastWitness (oracle advance)
open NativeBalancedFanRead (rawRead rawMove)
open NativeRetainedFanNames (labelKey)
open NativeKeyedBodyHeads (Descends)
open SourceTableSemantics (Fires)
open Schedule (Trace Steps)

-- Start from the proved copied operand and put both uses under a new
-- binder w, making the cut's de Bruijn shift nonzero.
private def argument : Term := .lam (.app (.lam (.lam (.app (.var 1) (.var 1)))) (.var 0))
private def source : Term := .lam (.app (.lam (.app (.app (.var 1) (.var 0)) (.var 0))) argument)
private def middle : Term := .lam (.app (.app (.var 0) argument) argument)
private def r0 := refInit (fun _ => true) source
private def f0 := frameOf oracle r0 3 2 .lam .app
private def r1 := advance r0 3 2 .lam .app
private def f1 := frameOf oracle r1 7 6 .lam .dupNeg
private def r2 := advance r1 7 6 .lam .dupNeg
private def f2 := frameOf oracle r2 9 8 .lam .app
private def r3 := advance r2 9 8 .lam .app
private abbrev key := labelKey r2
private abbrev mv := rawMove r2.net key
private def origin : LampingReadbackConstruction.ForkKey :=
  .input (.site [.body,.fn] (.fork []))
private def branch (b : Bool) : FanContext.Context (Option LampingReadbackConstruction.ForkKey) :=
  FanContext.push (some origin) b (fun _ => [])

private theorem closed : source.Closed := by
  simp [source,argument,Term.Closed,Term.Scoped]

private theorem fire0 : RefFire oracle r0 f0 r1 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem fire1 : RefFire oracle r1 f1 r2 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem fire2 : RefFire oracle r2 f2 r3 := by
  apply RefFire.fire <;> first | rfl | (unfold ActiveAt Net.HasWire; decide +kernel)
private theorem nonidentity : ¬ r2.net.HasWire (.port 9 1) (.port 9 2) := by
  unfold Net.HasWire
  decide +kernel
private theorem wf1 : r1.net.WellFormed nativeSignature [.neg] :=
  reference_compiled_wellFormed closed (show Trace (RefFire oracle) [f0] r0 r1 from .cons fire0 .nil).steps
private theorem wf2 : r2.net.WellFormed nativeSignature [.neg] := fire1.wellFormed wf1

private theorem old_root : rawRead r2.net key 32 [] (fun _ => []) (.pin 0) = some middle := by decide +kernel

private theorem public_edge (fire : RefFire oracle r f s) (none_ : f.action.pairing = none) :
    Fires R source r f s := SourceTableSemantics.of_justified fire
  (by intro _ hit; rw [none_] at hit; cases hit)

private abbrev env (b : Bool) := [14+b.toNat,1]
private abbrev cut (b c : Bool) := FanContext.push (key 13 .dupNeg) c (branch b)
private abbrev cutEnv (b : Bool) := 10 :: env b

private theorem copy : ActiveAt nativeSignature r1.net 7 6 .lam .dupNeg := by
  unfold ActiveAt Net.HasWire
  decide +kernel
private theorem use : r1.net.HasWire (.port 8 1) (.port 7 1) := by
  unfold Net.HasWire
  decide +kernel
private theorem live : ActiveAt nativeSignature r2.net 9 8 .lam .app := by
  unfold ActiveAt Net.HasWire
  decide +kernel
private theorem old_operand (b : Bool) :
    rawRead r2.net key 2 (env b) (branch b) (.port 8 1) = some (.var 0) := by
  cases b <;> decide +kernel

private def chosenAux (b : Bool) : Endpoint := .port 16 (b.toNat+1)
private abbrev Points := NativeRelationalRead.Point (Option LampingReadbackConstruction.ForkKey)
private def entrance (b : Bool) (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    Points := ⟨env b,(.port 8 1,ctx)⟩
private def followArg (b : Bool) (ctx : FanContext.Context (Option LampingReadbackConstruction.ForkKey)) :
    Points := ⟨env b,(chosenAux b,(mv (.port 8 1) ctx).2)⟩
private inductive PathPair (b c : Bool) : Points → Points → Prop where
  | enter : PathPair b c (entrance b (branch b)) (entrance b (cut b c))
  | follow : PathPair b c (followArg b (branch b)) (followArg b (cut b c))

/-- A small paired traversal on the actual old argument. It checks the
selected lambda owner from the real positive fan and common outer scope. -/
private theorem alignment (b c : Bool) : NativeRelationalRead.Alignment mv mv (PathPair b c) := by
  intro p q pair
  cases pair with
  | enter =>
    refine ⟨0,0,_,_,.nil,.nil,.follow (e := chosenAux b) (f := chosenAux b) ?_ ?_ (PathPair.follow (b := b) (c := c))⟩
    · cases b <;> rfl
    · cases b <;> cases c <;> rfl
  | follow =>
    refine ⟨0,0,_,_,.nil,.nil,.binder (i := 14+b.toNat) (j := 14+b.toNat)
      (c := (followArg b (branch b)).cursor.2) (d := (followArg b (cut b c)).cursor.2) ?_ ?_ rfl⟩
    · cases b <;> rfl
    · cases b <;> cases c <;> rfl

/-- This actual operand takes just the fan hop and a binder leaf, so
the selected APP is not counted at any fuel. -/
theorem no_operand_return (b c : Bool) (fuel : Nat) :
    NativeKeyedBetaFrontier.count r2.net key 8 fuel (cut b c) (.port 8 1) = 0 := by
  rcases fuel with _|_|k <;> cases b <;> cases c <;> rfl

/-- No target de Bruijn read is computed. The paired traversal gives
the old caller-scope read; the actual queried binder lies in that outer
scope, and excludes the retained inner lambda. -/
theorem scoped_cut (b c : Bool) :
    NativeKeyedBetaBody.ScopedOperand r2.net key 9 8 (env b) (.var 0) [10] (cut b c) := by
  apply NativeKeyedScopedAlignment.insert_scope (alignment b c) (PathPair.enter (b := b) (c := c)) (old_operand b)
  intro fuel argument
  have fresh : 9 ∉ env b := by cases b <;> decide
  refine ⟨(NativeKeyedOperandReentry.safe_iff_count_zero wf2 live fresh argument).mpr
    (no_operand_return b c fuel),?_⟩
  intro owner asked collision
  have outer := NativeKeyedSyntaxCut.copied_queries_outer (key := key) wf1 copy use rfl argument asked
  have notLocal : 10 ∉ env b := by cases b <;> decide
  have same : owner = 10 := List.mem_singleton.mp collision
  exact notLocal (same ▸ outer)

private theorem body_move (b : Bool) :
    mv (.port 10 2) (branch b) = (.application (.port 11 0) (.port 11 1),branch b) := by rfl

private theorem left_move (b : Bool) :
    mv (.port 11 0) (branch b) = (.follow (.port 13 0),cut b false) := by rfl

private theorem right_move (b : Bool) :
    mv (.port 11 1) (branch b) = (.follow (.port 13 0),cut b true) := by rfl

private theorem final_move (b c : Bool) :
    mv (.port 13 0) (cut b c) = (.binder 9,cut b c) := by rfl

private theorem after_cut
    (p : Descends mv (10::9::env b) (cut b c) (.port 13 0) Γ ctx e) :
    Γ = 10::9::env b ∧ ctx = cut b c ∧ e = .port 13 0 := by
  cases p with
  | here => exact ⟨rfl,rfl,rfl⟩
  | lam step _ => rw [final_move] at step; cases step
  | fn step _ => rw [final_move] at step; cases step
  | arg step _ => rw [final_move] at step; cases step
  | follow step _ => rw [final_move] at step; cases step

private theorem after_branch (c : Bool)
    (p : Descends mv (10::9::env b) (branch b) (.port 11 (if c then 1 else 0)) Γ ctx e) :
    (Γ = 10::9::env b ∧ ctx = branch b ∧ e = .port 11 (if c then 1 else 0)) ∨
    (Γ = 10::9::env b ∧ ctx = cut b c ∧ e = .port 13 0) := by
  have actual : mv (.port 11 (if c then 1 else 0)) (branch b) = (.follow (.port 13 0), cut b c) :=
    by cases c <;> rfl
  cases p with
  | here => exact .inl ⟨rfl,rfl,rfl⟩
  | lam step _ => rw [actual] at step; cases step
  | fn step _ => rw [actual] at step; cases step
  | arg step _ => rw [actual] at step; cases step
  | follow step rest =>
    rw [actual] at step
    obtain ⟨h,rfl⟩ := Prod.mk.inj step
    have := Readback.View.follow.inj h
    subst_vars
    exact .inr (after_cut rest)

private theorem app_paths
    (p : Descends mv (10::9::env b) (branch b) (.port 10 2) Γ ctx e) :
    Γ = 10::9::env b ∧
      ((ctx = branch b ∧ (e = .port 10 2 ∨ e = .port 11 0 ∨ e = .port 11 1)) ∨
       ∃ c, ctx = cut b c ∧ e = .port 13 0) := by
  cases p with
  | here => exact ⟨rfl,.inl ⟨rfl,.inl rfl⟩⟩
  | lam step _ => rw [body_move] at step; cases step
  | follow step _ => rw [body_move] at step; cases step
  | fn step rest =>
    rw [body_move] at step
    obtain ⟨h,rfl⟩ := Prod.mk.inj step
    obtain ⟨rfl,rfl⟩ := Readback.View.application.inj h
    rcases after_branch false rest with ⟨g,s,out⟩|⟨g,s,out⟩
    · exact ⟨g,.inl ⟨s,.inr (.inl out)⟩⟩
    · exact ⟨g,.inr ⟨false,s,out⟩⟩
  | arg step rest =>
    rw [body_move] at step
    obtain ⟨h,rfl⟩ := Prod.mk.inj step
    obtain ⟨rfl,rfl⟩ := Readback.View.application.inj h
    rcases after_branch true rest with ⟨g,s,out⟩|⟨g,s,out⟩
    · exact ⟨g,.inl ⟨s,.inr (.inr out)⟩⟩
    · exact ⟨g,.inr ⟨true,s,out⟩⟩


private theorem lam_move (b : Bool) :
    mv (.port 9 2) (branch b) = (.abstraction 10,branch b) := rfl

private theorem body_paths
    (p : Descends mv (9::env b) (branch b) (.port 9 2) Γ ctx e) :
    (Γ = 9::env b ∧ ctx = branch b ∧ e = .port 9 2) ∨
    (Γ = 10::9::env b ∧
      ((ctx = branch b ∧ (e = .port 10 2 ∨ e = .port 11 0 ∨ e = .port 11 1)) ∨
       ∃ c, ctx = cut b c ∧ e = .port 13 0)) := by
  cases p with
  | here => exact .inl ⟨rfl,rfl,rfl⟩
  | fn step _ | arg step _ | follow step _ => rw [lam_move] at step; cases step
  | lam step tail =>
    rw [lam_move] at step
    cases step
    exact .inr (app_paths tail)

private theorem sites (b : Bool)
    (read : rawRead r2.net key argFuel (env b) (branch b) (.port 8 1) = some a) :
    NativeKeyedScopedBeta.Sites r2.net key 9 8 (env b) (branch b) body a := by
  constructor
  · intro _ _ _ path result
    rcases body_paths path with ⟨_,_,rfl⟩|⟨_,⟨_,rfl|rfl|rfl⟩|⟨_,_,rfl⟩⟩ <;> cases result
  · intro locals ctx e path cutAt
    have same := NativeKeyedOrdinaryRead.decode_unique read (old_operand b)
    subst a
    rcases body_paths path with ⟨_,rfl,rfl⟩|⟨lex,⟨rfl,rfl|rfl|rfl⟩|⟨c,rfl,rfl⟩⟩
    · cases cutAt
    · cases cutAt
    · cases cutAt
    · cases cutAt
    · have scopes : locals ++ (9::env b) = [10] ++ (9::env b) := lex
      have localScope := List.append_cancel_right scopes
      subst locals
      exact scoped_cut b c

private theorem frontier :
    NativeKeyedBetaFrontier.FrontierBy r2.net key 9 8
      (NativeKeyedScopedBeta.AtApp r2 9 8) 32 [] (fun _ => []) (.pin 0) := by
  have actual (b : Bool) (k : Nat) (q : Endpoint) :
      NativeKeyedScopedBeta.AtApp r2 9 8 (k+1) (env b) (branch b) q :=
    ⟨by cases b <;> decide,fun _ _ _ op => sites b op⟩
  repeat' first
    | exact actual false 24 (.port 17 0)
    | exact actual true 25 (.port 17 0)
    | (change _ ∧ _; constructor)
    | rfl
    | exact True.intro
    | decide +kernel

/-- Two root occurrences of the physical redex, both substituting an
open operand under a retained binder. The variable index shifts from
zero to one at all four physical-path observations. -/
theorem counted_development :
    ∃ u k, Steps Term.Beta 2 middle u ∧ rawRead r3.net (labelKey r3) k [] (fun _ => []) (.pin 0) = some u := by
  have result := NativeKeyedScopedBeta.root_from_frontier wf2 fire2 rfl nonidentity old_root frontier
  have count : NativeKeyedBetaFrontier.count r2.net key 8 32 (fun _ => []) (.pin 0) = 2 := by decide +kernel
  rw [show f2.negativeId = 8 from rfl,count] at result
  exact result

/-- Original public firing. The proof requires no pairing report and
does not assume any scoped read in the actual installed graph. -/
theorem public_certificate (R : SourceTableSemantics.Reader) :
    Trace (Fires R source) [f0,f1,f2] r0 r3 ∧ NativeKeyedRootCertificate.Cert source r3 := by
  have pre : Trace (Fires R source) [f0,f1] r0 r2 :=
    .cons (public_edge fire0 rfl) (.cons (public_edge fire1 rfl) .nil)
  have edge : Fires R source r2 f2 r3 := public_edge fire2 rfl
  have beta : Term.Beta source middle := .body (.contract _ _)
  have cert : NativeKeyedRootCertificate.Cert source r2 :=
    ⟨1,middle,.cons beta .nil,⟨32,old_root⟩⟩
  exact ⟨pre.append (.cons edge .nil),
    NativeKeyedScopedPublicBeta.certificate closed pre edge rfl nonidentity cert old_root frontier⟩

private def outerSource := FiniteSourceHistory.run (FiniteSourceHistory.initial source) [[.body]]
private def sourceMid := outerSource.get (by decide +kernel)
private def actualSites : List Source.Addr :=
  NativeKeyedBetaFrontier.addresses r2.net key 8 32 (fun _ => []) (.pin 0)

theorem addressed_frontier : actualSites = [[.body,.fn,.arg,.body],[.body,.arg,.body]] := by
  decide +kernel

theorem physical_input_origin :
    NativeRetainedFanNames.record r2 8 .app =
      some (.input (.site [.body,.arg,.body] .syntax)) := by decide +kernel

/-- The marked state has two distinct addresses for the very same original
APP syntax occurrence. This check does not claim general producer equality. -/
theorem source_site_origins (p : Source.Addr) (seen : p ∈ actualSites) :
    (RepeatedSource.markAt sourceMid p).map Development.Mark.origin =
      some [.body,.arg,.body] := by
  rw [addressed_frontier] at seen
  rcases (show p = [.body,.fn,.arg,.body] ∨ p = [.body,.arg,.body] from by simpa using seen) with rfl|rfl
  all_goals decide +kernel

/-- Exact source replay from the original marking, coupled to the actual
physically installed read produced by the shared β proof. -/
theorem marked_development (R : SourceTableSemantics.Reader) :
    ∃ w fuel, FiniteSourceHistory.run (FiniteSourceHistory.initial source) ([.body] :: actualSites) = some w ∧
      rawRead r3.net (labelKey r3) fuel [] (fun _ => []) (.pin 0) = some w.erase := by
  have pre : Trace (Fires R source) [f0,f1] r0 r2 :=
    .cons (public_edge fire0 rfl) (.cons (public_edge fire1 rfl) .nil)
  have edge : Fires R source r2 f2 r3 := public_edge fire2 rfl
  have first : outerSource = some sourceMid := (Option.some_get _).symm
  have oldErase : sourceMid.erase = middle := by decide +kernel
  exact NativeKeyedScopedPublicBeta.marked_certificate closed pre edge rfl nonidentity
    first (by rw [oldErase]; exact old_root) frontier

end S8S10.PortOrigin.NativeKeyedInsertedScopeRegression
