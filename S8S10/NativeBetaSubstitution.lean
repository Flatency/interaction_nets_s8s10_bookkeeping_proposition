import S8S10.NativeBetaSubstitutionRead

namespace S8S10.PortOrigin.NativeBetaSubstitution

open DemandTransparentRead (ReadsAt)
open DemandSkeletonRead (socket)
open FiniteSourceHistory (initial step)
open Development (Marked)
open LampingProjection (encode)
open Lamping

private theorem contextual (w : Firing) (s : Marked) (z : Fragment w.input w.placement s.erase) (p : List Branch)
    (anchor : z.index.read (p,.syntax) = some (w.ap,kind))
    (head : z.index.read (p ++ [.fn],.syntax) = some (w.fn,.lam)) (legal : step s p = some next)
    (safe : w.Binders z.env) (src : Firing.Sink w.output e) (loc : w.Located e z.entry) :
    ReadsAt w.output (z.env.map w.resid) e next.erase := by
  let reg := FanNativeWires.Regular.of_wellFormed w.wf
  induction s generalizing e p next with
  | var mark i => cases anchor
  | lam mark b child =>
    cases p with
    | nil => cases head
    | cons d p =>
      cases d with
      | fn | arg => cases anchor
      | body =>
        let body := z.body reg
        have atApp : body.index.read (p,.syntax) = some (w.ap,kind) := anchor
        have atLam : body.index.read (p ++ [.fn],.syntax) = some (w.fn,.lam) := head
        have lo1 : z.lo+1 ≤ w.ap := (Fragment.site_range _ body reg p atApp).1
        have lo2 : z.lo+1 ≤ w.fn := (Fragment.site_range _ body reg _ atLam).1
        have away : w.Away z.lo := ⟨Nat.ne_of_lt lo2,Nat.ne_of_lt lo1⟩
        rw [FiniteSourceHistory.step_body,Option.map_eq_some_iff] at legal
        obtain ⟨reduct,turn,rfl⟩ := legal
        apply w.abstraction src (loc.along z.lambda_header.2) z.lambda_header.1 away
        exact fun q neg moved => child body p atApp atLam turn (safe.cons z.lambda_header.1 away) neg moved
  | app mark f a left right =>
    cases p with
    | nil =>
      cases f with
      | var => cases head
      | app => cases legal
      | lam m b =>
        have here : z.lo = w.ap := congrArg Prod.fst (Option.some.inj anchor)
        have own : (z.left reg).lo = w.fn := congrArg Prod.fst (Option.some.inj head)
        cases legal
        rw [Development.erase_inst]
        exact w.redex z reg own here safe src loc
    | cons d p =>
      cases d with
      | body => cases anchor
      | fn =>
        let parent := z.left reg
        have atApp : parent.index.read (p,.syntax) = some (w.ap,kind) := anchor
        have atLam : parent.index.read (p ++ [.fn],.syntax) = some (w.fn,.lam) := head
        obtain ⟨lo0,hi0⟩ := Fragment.site_range _ parent reg p atApp
        obtain ⟨lo1,hi1⟩ := Fragment.site_range _ parent reg _ atLam
        have early : z.lo < parent.lo := Nat.lt_succ_self _
        have away : w.Away z.lo := by unfold Firing.Away; omega
        have rightSafe : w.Free (z.right reg) := by
          intro n start _
          change parent.hi ≤ n at start
          unfold Firing.Away
          omega
        rw [FiniteSourceHistory.step_fn,Option.map_eq_some_iff] at legal
        obtain ⟨reduct,turn,rfl⟩ := legal
        apply w.application src (z.result_socket ▸ loc.along z.head_live.2) z.head_live.1 z.app_kind away
        · intro q neg moved
          rw [← z.callee_socket] at moved
          exact left parent p atApp atLam turn safe neg moved
        · intro q neg moved
          rw [← z.operand_socket] at moved
          exact w.unchanged (z.right reg) safe rightSafe neg moved
      | arg =>
        let sub := z.right reg
        have atApp : sub.index.read (p,.syntax) = some (w.ap,kind) := anchor
        have atLam : sub.index.read (p ++ [.fn],.syntax) = some (w.fn,.lam) := head
        have lo0 := (Fragment.site_range _ sub reg p atApp).1
        have lo1 := (Fragment.site_range _ sub reg _ atLam).1
        have starts : z.lo+1 ≤ sub.lo := (z.left reg).bounds
        have away : w.Away z.lo := by unfold Firing.Away; omega
        have leftSafe : w.Free (z.left reg) := by
          intro n _ stop
          change n < sub.lo at stop
          unfold Firing.Away
          omega
        rw [FiniteSourceHistory.step_arg,Option.map_eq_some_iff] at legal
        obtain ⟨reduct,turn,rfl⟩ := legal
        apply w.application src (z.result_socket ▸ loc.along z.head_live.2) z.head_live.1 z.app_kind away
        · intro q neg moved
          rw [← z.callee_socket] at moved
          exact w.unchanged (z.left reg) safe leftSafe neg moved
        · intro q neg moved
          rw [← z.operand_socket] at moved
          exact right sub p atApp atLam turn safe neg moved

private theorem lifted (w : Firing) (z : Fragment w.input w.placement t) (s : Marked) (p : List Branch)
    (erase : s.erase = t) (anchor : z.index.read (p,.syntax) = some (w.ap,kind))
    (head : z.index.read (p ++ [.fn],.syntax) = some (w.fn,.lam)) (legal : step s p = some next)
    (safe : w.Binders z.env) (src : Firing.Sink w.output e) (loc : w.Located e z.entry) :
    ReadsAt w.output (z.env.map w.resid) e next.erase := by
  subst t
  exact contextual w s z p anchor head legal safe src loc

/-- On an arbitrary schedule the first physical beta performs the indicated
    capture-avoiding source substitution in its entire context. Native root
    readback and the actual Lamping graph give the same reduct. -/
theorem first_beta_readback (closed : t.Closed) (pre : Schedule.Trace (RefFire o) fs (refInit A t) r)
    (free : ∀ f ∈ fs, f.action ≠ ⟨.lam,.app,none⟩) (fire : RefFire o r f u) (beta : f.action = ⟨.lam,.app,none⟩) :
    ∃ p tag reduct, CompiledSiteNames.seed A t (DemandSkeletonCuts.names r.past f.negativeId) tag = some (.site p .syntax) ∧
      CompiledSiteNames.resolve A t (.site (p ++ [.fn]) .syntax) = some (DemandSkeletonCuts.names r.past f.positiveId,.lam) ∧
      step (initial t) p = some reduct ∧
      (∀ v, DemandTransparentRead.ReadsRoot u.net v ↔ v = reduct.erase) ∧
      ∃ (graph : AG.ActualNet (AG.Boundary (encode t))) (schemas : List AG.Schema),
        LampingProjection.FirstExposure (encode t) (p.map LampingProjection.direction) graph schemas ∧
        AG.GraphTrace (AG.ActualNet.initial (encode t)) graph schemas ∧ AG.Matches graph.net (.inl ()) (encode reduct.erase) := by
  obtain ⟨p,tag,b,x,reduct,graph,schemas,key,owner,_,turn,exposed,trace,matching,_,_⟩ :=
    NativeStandardSemanticCorrespondence.first_physical_site closed pre free fire beta
  let w : Firing := ⟨t,A,r,f,u,o,fs,closed,pre,free,fire,beta⟩
  let z := Fragment.base A t closed
  have safe : w.Binders z.env := by change w.Binders []; simp [Firing.Binders]
  have all := lifted w z (initial t) p (FiniteSourceHistory.initial_erase t) (CompiledSiteNames.seed_resolves key)
    owner turn safe (.inl rfl) w.root
  have read : DemandTransparentRead.ReadsRoot u.net reduct.erase := by
    simpa only [z,Fragment.base,List.map_nil,w,Firing.output] using all
  exact ⟨p,tag,reduct,key,owner,turn,fun v => ⟨fun h => h.unique read,fun e => e ▸ read⟩,
    graph,schemas,exposed,trace,matching⟩

end S8S10.PortOrigin.NativeBetaSubstitution
