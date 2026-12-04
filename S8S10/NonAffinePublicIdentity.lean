import S8S10.NonAffineIdentityReadback
import S8S10.FiniteCoverageExample
import S8S10.FinitePublicCoverage

namespace S8S10.PortOrigin.NonAffinePublicIdentity

open IncompatibleSourceWindows (source closed)
open FrontCopyFanHistory (compareRequests)
open FrontCopyMachine (implementation)
open NonAffineIdentityReadback (length initial lambdaCopy)
open PublicPrefixReplay (Observers)
open Schedule (Steps Trace Terminal MaximalRun)

/-- The two oracles admit exactly the same suffixes, including the recorded
    frames and the endpoint, after any reachable structural prefix. -/
def Replays (A : Placement) (o : Oracle) : Prop :=
  ∀ {k r fs u}, Steps (RefStep compareRequests) k (refInit A source) r →
    (Trace (RefFire compareRequests) fs r u ↔ Trace (RefFire o) fs r u)

private theorem base_hit (v : Observers) (pre : Steps (RefStep compareRequests) k (refInit A source) r)
    (live : HistoryOracle.LiveFan r p n) : PublicPrefixReplay.base v r p n = some (compareRequests r p n) := by
  rw [PublicPrefixReplay.base_eq v FiniteCoverageExample.observers closed pre]
  exact (FiniteCoverageExample.placement_coverage A).2 pre live

theorem coverage (q : SourcePrefixReplay.Lookup) (v : Observers) (A : Placement) :
    SourceWindowExtension.Covers q v A source := by
  intro k r p n pre live miss
  rw [base_hit v pre live] at miss
  contradiction

/-- Every choice of fallback, source observers and sound supplementary
    lookup preserves the structural reference history in both directions. -/
theorem extended (sound : SourceWindowExtension.Sound q) (v : Observers) (rem : Paired) (A : Placement) :
    Replays A (SourceWindowExtension.reference q v rem) :=
  fun pre => FinitePublicCoverage.trace_iff sound closed (coverage q v A) pre rem

/-- The earlier public reference already covers this input, even before any
    supplementary source lookup is added. -/
theorem publicReplay (v : Observers) (rem : Paired) (A : Placement) :
    Replays A (PublicPrefixReplay.reference v rem) := by
  have agree {k r p n} (pre : Steps (RefStep compareRequests) k (refInit A source) r)
      (live : HistoryOracle.LiveFan r p n) : PublicPrefixReplay.reference v rem r p n = compareRequests r p n := by
    classical
    rw [PublicPrefixReplay.at_fan v rem closed pre live]
    simp [SourcePrefixReplay.semantic,base_hit v pre live]
  intro k r fs u pre
  constructor
  · intro tr
    exact OracleTransport.trace tr pre (fun path _ _ live => agree path live)
  · intro tr
    induction tr generalizing k with
    | nil => exact .nil
    | cons edge _ ih =>
      have one := OracleTransport.fire edge compareRequests (fun _ _ live => (agree pre live).symm)
      exact .cons one (ih (pre.snoc ⟨_,one⟩))

theorem Replays.steps (equiv : Replays A o) :
    Steps (RefStep compareRequests) k (refInit A source) r ↔ Steps (RefStep o) k (refInit A source) r := by
  have same {fs : List Frame} := @equiv 0 (refInit A source) fs r .nil
  constructor <;> intro pre <;> obtain ⟨fs,tr,rfl⟩ := pre.labels
  · exact (same.mp tr).steps
  · exact (same.mpr tr).steps

/-- A public run can neither diverge nor terminate at a different source
    answer. Its output still contains the lambda-copy event in its history. -/
theorem native_maximal (equiv : Replays A o) (schedule : MaximalRun (RefStep o) (refInit A source) out) :
    ∃ r, out = some (length A,r) ∧ lambdaCopy ∈ r.past.map Frame.action ∧
      ∀ v, AmbientCopySpec.reference.denotes r v ↔ source.NormalFormOf v := by
  cases schedule with
  | finite path halt =>
    exact NonAffineIdentityReadback.native_maximal (.finite (equiv.steps.mpr path)
      ((ref_terminal_iff _ _).mpr ((ref_terminal_iff _ _).mp halt)))
  | infinite diverges =>
    obtain ⟨_,path⟩ := diverges.prefixOfLength 16
    have bound := (FiniteCoverageExample.placement_coverage A).1 (equiv.steps.mpr path)
    omega

/-- The placement-dependent length is exactly the least successful fuel
    of the public driver, so the maximal-schedule conclusion has a witness. -/
theorem driver_iff (equiv : Replays A o) (fuel : Nat) :
    (ReferenceDriver.finish? o fuel (refInit A source)).isSome = true ↔ length A ≤ fuel := by
  constructor
  · intro success
    obtain ⟨r,done_⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨⟨k,bound,path⟩,stop⟩ := ReferenceDriver.sound done_
    obtain ⟨_,same,_,_⟩ := native_maximal equiv (.finite path stop)
    exact (Prod.mk.inj (Option.some.inj same)).1 ▸ bound
  · intro enough
    obtain ⟨r,done_,_⟩ := NonAffineIdentityReadback.driver A
    obtain ⟨⟨k,_,path⟩,stop⟩ := ReferenceDriver.sound done_
    obtain ⟨_,same,_,_⟩ := NonAffineIdentityReadback.native_maximal (.finite path stop)
    have eq := (Prod.mk.inj (Option.some.inj same)).1
    apply Option.isSome_iff_exists.mpr
    exact ReferenceDriver.finish_of_bound fun _ _ pre =>
      Nat.le_trans (NativeDriverBound.prefix_le_halt closed path stop (equiv.steps.mpr pre)) (eq ▸ enough)

/-- Lift any physical suffix to an actual public frame sequence. The charge
    list and endpoint graph refer to the specified physical schedule. -/
theorem physical_prefix (equiv : Replays A o) (pre : Steps (RefStep o) k (refInit A source) r)
    (tr : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode r)) g) :
    ∃ fs u, Trace (RefFire o) fs r u ∧ cs = fs.map GroupedReferenceProjection.charge ∧
      graphOf (FrontCopyReplay.decode u) = g ∧
      ∀ v, AmbientCopySpec.physical g v ↔ AmbientCopySpec.reference.denotes u v := by
  have structural := equiv.steps.mpr pre
  obtain ⟨fs,u,path,paid,same,_⟩ := FrontCopyPrefixRead.lift closed structural tr
  exact ⟨fs,u,(equiv structural).mp path,paid,same,fun _ => same ▸ Iff.rfl⟩

/-- Conversely, realize each public frame at its actual decoded physical
    graph. The full charge sequence includes one entry for every frame. -/
theorem public_to_physical (equiv : Replays A o) (pre : Steps (RefStep o) k (refInit A source) r)
    (tr : Trace (RefFire o) fs r u) :
    Trace (Fire FrontCopyMachine.machine) (fs.map GroupedReferenceProjection.charge)
      (graphOf (FrontCopyReplay.decode r)) (graphOf (FrontCopyReplay.decode u)) := by
  have reachable := equiv.steps.mpr pre
  have native := (equiv reachable).mpr tr
  clear pre tr
  induction native generalizing k with
  | nil => exact .nil
  | cons edge _ ih =>
    obtain ⟨_,path,_⟩ := reachable.labels
    obtain ⟨_,g,_,_,rel⟩ := FrontCopyFanRefinement.refinement.replayTrace path
      (FrontCopyFanRefinement.refinement.initial A source closed)
    have physical := FrontCopyReplay.native_step ((FrontCopyFanRefinement.fire_iff closed reachable).mp edge)
      (FrontCopyAvailability.enabled_total g _ rel.1.2)
    exact .cons physical (ih (reachable.snoc ⟨_,edge⟩))

/-- Work includes all physical interactions, including those away from the
    root. The number of charges agrees with the public length at any halt. -/
theorem physical_work (path : Trace (LiveFire implementation) cs (initial A) h) (halt : Terminal (RunStep implementation) h) :
    Cost.work (managerCount (implementation.initial A source)) cs = length A ∧
      cs.length = length A ∧ lambdaCopy ∈ cs.filterMap Charge.commit ∧
      ∀ v, AmbientCopySpec.physical h.val v ↔ source.NormalFormOf v := by
  obtain ⟨u,done_,_⟩ := NonAffineIdentityReadback.driver A
  obtain ⟨⟨k,_,native⟩,stop⟩ := ReferenceDriver.sound done_
  obtain ⟨r,eq,_,_⟩ := NonAffineIdentityReadback.native_maximal (.finite native stop)
  have size := (Prod.mk.inj (Option.some.inj eq)).1
  obtain ⟨g,out,reads⟩ := NonAffineIdentityReadback.physical_maximal (.finite path.steps halt)
  obtain ⟨len,rfl⟩ := Prod.mk.inj (Option.some.inj out)
  exact ⟨(FrontCopyFanRefinement.work_eq_reference closed native stop path halt).trans size,len,
    NonAffineIdentityReadback.physical_copies path halt,reads⟩

end S8S10.PortOrigin.NonAffinePublicIdentity
