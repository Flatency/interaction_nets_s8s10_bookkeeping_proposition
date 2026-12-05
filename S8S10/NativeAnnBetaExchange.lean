import S8S10.NativeDemandGraphRead
import S8S10.NativeResidualBetaIdentity
import S8S10.LineageOrders
import S8S10.ContractSquare
import S8S10.NativeKeyedOrdinaryAgreement
import S8S10.NativeAnnLayerAdapter

/-! Proof-side early ANN for source-justified beta corridors. No endpoint
readback is assumed: each beta is a direct identity only after the waiting
ANN is installed. Its number of unfolded source contractions is inferred. -/
namespace S8S10.PortOrigin.NativeAnnBetaExchange
open Lineage Lineage.Orders

def ann (p n : Nat) : Site := ⟨p,n,.dupPos,.dupNeg⟩
def beta (i j : Nat) : Site := ⟨i,j,.lam,.app⟩

theorem ann_ready (live : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true) : (ann p n).Ready I r :=
  ⟨live,fun _ => ⟨true,selected⟩⟩

theorem beta_ready (live : ActiveAt nativeSignature r.net i j .lam .app) :
    (beta i j).Ready I r := ⟨live,by intro h; cases h.1⟩

/-- The same source-report interface supplies both orders, including the
same answer, action and RHS at the waiting site. Only the wire comparison
is delegated to the existing physical square theorem. -/
theorem square (wf : r.net.WellFormed nativeSignature bd)
    (hx : x.Ready I r) (hy : y.Ready I r) (apart : DisjointPair x.p x.n y.p y.n) :
    Ordered I r x y ∧ Ordered I r y x ∧
    graphOf (y.after I (x.after I r)).net = graphOf (x.after I (y.after I r)).net := by
  obtain ⟨xy,yx⟩ := disjoint_orders hx hy apart
  refine ⟨xy,yx,?_⟩
  let px : ResidualAllocation.PairPatch Tag := ⟨x.p,x.n,x.a,x.b,x.rhs I r⟩
  let py : ResidualAllocation.PairPatch Tag := ⟨y.p,y.n,y.a,y.b,y.rhs I r⟩
  have same := ContractSquare.commutes nativeSignature bd r.net px py wf hx.active hy.active apart
    (nativeRhs_valid _ _ _ _ (x.selected hx)) (nativeRhs_valid _ _ _ _ (y.selected hy))
  change graphOf (contract nativeSignature _ y.p y.n y.a y.b _) =
    graphOf (contract nativeSignature _ x.p x.n x.a x.b _)
  rw [xy.sameRhs,yx.sameRhs]
  exact same

private theorem beta_apart_ann (wf : r.net.WellFormed nativeSignature bd)
    (hb : (beta i j).Ready I r) (ha : (ann p n).Ready I r) : DisjointPair i j p n := by
  apply disjoint_of_distinct wf hb ha
  intro eq
  have impossible := congrArg Site.a eq
  cases impossible

private theorem wellformed {r : RefState} {x : Site} (wf : r.net.WellFormed nativeSignature bd)
    (h : x.Ready I r) : (x.after I r).net.WellFormed nativeSignature bd :=
  contract_wellFormed wf h.active (nativeRhs_valid _ _ _ _ (x.selected h))

/-- A reusable single rung. The old graph, source-selected ANN and one local
wire in its installed patch determine every successful ordinary endpoint.
The original beta need not have a directly wired binder/body. -/
theorem one (wf : r.net.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature r.net i j .lam .app)
    (waiting : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true)
    (identity : ((ann p n).after I r).net.HasWire (.port i 1) (.port i 2))
    (read : DemandTransparentRead.ReadsRoot ((ann p n).after I r).net v) :
    ∃ w count, Schedule.Steps Term.Beta count v w ∧
      DemandTransparentRead.ReadsRoot ((ann p n).after I ((beta i j).after I r)).net w := by
  have hb := beta_ready (I := I) live
  have ha := ann_ready waiting selected
  obtain ⟨_,ab,eq⟩ := square wf hb ha (beta_apart_ann wf hb ha)
  obtain ⟨fuel,seen⟩ := read
  have action : ((beta i j).frame I ((ann p n).after I r)).action = ⟨.lam,.app,none⟩ := rfl
  obtain ⟨w,count,_,steps,got⟩ := NativeResidualBeta.identity_at (wellformed wf ha)
    ab.secondFire action identity (e := .pin 0) (by trivial) seen
  exact ⟨w,count,steps,fuel,(DemandTransparentRead.root_graph eq fuel).trans got⟩

/-- A checkable old-graph sufficient condition for the identity side
condition. The lambda body and binder enter the same branch of the waiting
ANN. Installing that ANN joins the two ports by the actual splice theorem. -/
theorem branch_identity (wf : r.net.WellFormed nativeSignature [.neg])
    (waiting : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true)
    (body : r.net.HasWire (.port i 2) (.port n (NativeAnnCorridor.slot b)))
    (binder : r.net.HasWire (.port p (NativeAnnCorridor.slot b)) (.port i 1))
    (away : i ≠ p ∧ i ≠ n) :
    ((ann p n).after I r).net.HasWire (.port i 1) (.port i 2) := by
  have wire := NativeAnnSplice.direct wf waiting body binder away away
    (by simp : Endpoint.port i 2 ≠ .port i 1)
  have patch : (ann p n).rhs I r = NativeAnnSplice.patch := by
    simp only [Site.rhs,ann,oracle,selected,Option.getD_some,NativeAnnSplice.native_patch]
  change (contract nativeSignature r.net p n .dupPos .dupNeg ((ann p n).rhs I r)).HasWire _ _
  rw [patch]
  exact wire.symm

/-- A finite structural corridor. Tests are old active pairs and a single
binder/body wire after early ANN; no source term or target reading occurs
in the certificate. The same ANN and source input remain fixed throughout. -/
inductive Corridor (I : Input) (p n : Nat) : RefState → RefState → Nat → Prop where
  | nil : Corridor I p n r r 0
  | step (live : ActiveAt nativeSignature r.net i j .lam .app)
      (identity : ((ann p n).after I r).net.HasWire (.port i 1) (.port i 2))
      (tail : Corridor I p n ((beta i j).after I r) s k) : Corridor I p n r s (k+1)

/-- Build one structural rung entirely from the old graph's active pairs
and two auxiliary wires, without evaluating the installed reader. -/
theorem branch_step (wf : r.net.WellFormed nativeSignature [.neg])
    (live : ActiveAt nativeSignature r.net i j .lam .app)
    (waiting : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true)
    (body : r.net.HasWire (.port i 2) (.port n (NativeAnnCorridor.slot b)))
    (binder : r.net.HasWire (.port p (NativeAnnCorridor.slot b)) (.port i 1))
    (tail : Corridor I p n ((beta i j).after I r) s k) : Corridor I p n r s (k+1) := by
  have apart := beta_apart_ann wf (beta_ready (I := I) live) (ann_ready waiting selected)
  exact .step live (branch_identity wf waiting selected body binder ⟨apart.1.symm,apart.2.2.1.symm⟩) tail

/-- Finitely many physical betas may yield any inferred number of logical
betas (including zero or multiple visits to one APP). ANN is moved only in
the proof; the returned endpoint is the actual beta-then-ANN endpoint. -/
theorem corridor (path : Corridor I p n r s k)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (waiting : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true)
    (read : DemandTransparentRead.ReadsRoot ((ann p n).after I r).net v) :
    ActiveAt nativeSignature s.net p n .dupPos .dupNeg ∧
    answer I s p n = some true ∧
    Schedule.Steps (Justified I) k r s ∧
    ∃ w count, Schedule.Steps Term.Beta count v w ∧ DemandTransparentRead.ReadsRoot ((ann p n).after I s).net w := by
  induction path generalizing v with
  | nil => exact ⟨waiting,selected,.nil,v,0,.nil,read⟩
  | step live identity tail ih =>
    have hb := beta_ready (I := I) live
    have ha := ann_ready waiting selected
    have order := ordered_of_disjoint hb ha (beta_apart_ann wf hb ha)
    have choose := (order.sameAnswer ⟨rfl,rfl⟩).trans selected
    obtain ⟨v',m,head,seen⟩ := one wf live waiting selected identity read
    obtain ⟨active,chosen,run,w,count,steps,got⟩ := ih (wellformed wf hb) order.secondReady.active choose seen
    exact ⟨active,chosen,.cons (Site.justified hb) run,w,m+count,
      NativeResidualBeta.append_steps head steps,got⟩

/-- The beta corridor never consumes the waiting fans. This exposes the
existing source-history waiting theorem, rather than postulating that a
history-sensitive oracle commutes. -/
theorem delay (path : Corridor I p n r s k)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (waiting : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true) :
    Schedule.Steps (OtherStep (oracle I) p n) k r s := by
  induction path with
  | nil => exact .nil
  | step live _ _ ih =>
    have hb := beta_ready (I := I) live
    have ha := ann_ready waiting selected
    have apart := beta_apart_ann wf hb ha
    have order := ordered_of_disjoint hb ha apart
    exact .cons ⟨_,Site.fire hb,apart⟩ (ih (wellformed wf hb) order.secondReady.active
      ((order.sameAnswer ⟨rfl,rfl⟩).trans selected))

/-- Exact source-port reports, including request/target/copy ancestry and
side, are unchanged on both arms. This is the Lineage report interface,
not a claimed CompleteKeyReference or cross-control-path simulation. -/
theorem reports (path : Corridor I p n r s k)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (waiting : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true) :
    ActiveAt nativeSignature s.net p n .dupPos .dupNeg ∧
    answer I s p n = answer I r p n ∧
    ∀ b, atPort I ⟨s⟩ p b = atPort I ⟨r⟩ p b ∧ atPort I ⟨s⟩ n b = atPort I ⟨r⟩ n b :=
  Lineage.waiting (delay path wf waiting selected) waiting

/-- An actual retained-key pre-read determines the source term. The only
readability side condition is existence of an ordinary read after early
ANN, without prescribing its value. The output is inferred at the real
ANN-last endpoint; no target read or target term is supplied. -/
theorem keyed_corridor (path : Corridor I p n r s k)
    (wf : r.net.WellFormed nativeSignature [.neg])
    (waiting : ActiveAt nativeSignature r.net p n .dupPos .dupNeg)
    (selected : answer I r p n = some true)
    (same : NativeRetainedFanNames.labelKey r p .dupPos =
      NativeRetainedFanNames.labelKey r n .dupNeg)
    (readable : ∃ v, DemandTransparentRead.ReadsRoot ((ann p n).after I r).net v)
    (seen : ∃ fuel, NativeBalancedFanRead.rawRead r.net (NativeRetainedFanNames.labelKey r)
      fuel [] ctx (.pin 0) = some t) :
    Schedule.Steps (Justified I) k r s ∧ Justified I s ((ann p n).after I s) ∧
    ∃ w count, Schedule.Steps Term.Beta count t w ∧
      DemandTransparentRead.ReadsRoot ((ann p n).after I s).net w := by
  have ha := ann_ready waiting selected
  have action : ((ann p n).frame I r).action = actionOf .dupPos .dupNeg true := by
    simp only [Site.frame,frameOf,ann,oracle,selected,Option.getD_some]
  obtain ⟨fuel,keyed⟩ := (NativeAnnLayerAdapter.fire_actual_root_equiv wf (Site.fire ha)
    action same ctx).mp seen
  obtain ⟨v,k,ordinary⟩ := readable
  have eq := NativeBalancedFanRead.agrees (NativeRetainedFanNames.labelKey ((ann p n).after I r))
    ordinary keyed
  subst v
  obtain ⟨active,chosen,run,output⟩ := corridor path wf waiting selected ⟨k,ordinary⟩
  exact ⟨run,Site.justified (ann_ready active chosen),output⟩

end S8S10.PortOrigin.NativeAnnBetaExchange
