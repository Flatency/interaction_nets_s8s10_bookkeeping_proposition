import S8S10.SourceReadAdequacy

namespace S8S10.PortOrigin.SourceReadTotality

open Schedule (Trace Steps)
open SourceReadMachine (Fires Justifies)
open FrontCopyFanHistory (compareRequests)

/-- Coverage stated wholly on the source-defined transition relation.
    The witness does not specify a bit, a search budget, or a local BK key. -/
def Total (A : Placement) (t : Term) := ∀ {fs r p n},
  Trace (Fires t) fs (refInit A t) r → HistoryOracle.LiveFan r p n →
    ∃ xs rows, SourceBindingAgreement.Read t r p n xs rows

private theorem choose (read : SourceBindingAgreement.Read t r p n xs rows) :
    ∃ b, BindingChoice.select rows = some b := by
  obtain ⟨_,_,atSource⟩ := read
  exact ⟨_,atSource.select⟩

/-- The scheduler can choose every current native active pair. The frame
    must consume precisely those principals with those tags. -/
def Enabled (A : Placement) (t : Term) : Prop := ∀ {fs r i j a b},
  Trace (Fires t) fs (refInit A t) r → ActiveAt nativeSignature r.net i j a b →
  ∃ bit u, Fires t r (frameOf (fun _ _ _ => bit) r i j a b) u

/-- Source coverage is exactly absence of a scheduling restriction on
    active pairs. This equivalence itself uses no candidate machine. -/
theorem enabled_iff : Enabled A t ↔ Total A t := by
  constructor
  · intro all fs r p n path live
    obtain ⟨bit,_,_,why⟩ := all path live
    obtain ⟨xs,rows,read,_⟩ := why bit (by simp [frameOf,actionOf])
    exact ⟨xs,rows,read⟩
  · intro all fs r i j a b path active
    by_cases fan : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fan
      obtain ⟨xs,rows,read⟩ := all path active
      obtain ⟨bit,choice⟩ := choose read
      obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp (nativeRhs_total .dupPos .dupNeg rfl rfl bit)
      refine ⟨bit,_,SourceReadMachine.of_justified (RefFire.fire (oracle := fun _ _ _ => bit) active rule) ?_⟩
      intro d atFan
      obtain rfl : bit = d := by simpa [frameOf,actionOf] using atFan
      exact ⟨xs,rows,read,choice⟩
    · obtain ⟨rhs,rule⟩ := Option.isSome_iff_exists.mp
        (nativeRhs_total a b active.2.2.2.1 active.2.2.2.2.1 false)
      refine ⟨false,_,SourceReadMachine.of_justified (RefFire.fire (oracle := fun _ _ _ => false) active rule) ?_⟩
      intro d atFan
      simp [frameOf,actionOf,fan] at atFan

private theorem bit_of (edge : RefFire o r f u) (h : f.action.pairing = some b) :
    o r f.positiveId f.negativeId = b := by
  cases edge with
  | fire active patch =>
    simp only [frameOf,actionOf] at h ⊢
    split at h <;> cases h <;> rfl

private theorem from_native (ct : t.Closed) (total : Total A t)
    (path : Trace (RefFire compareRequests) fs r u)
    (prior : Trace (Fires t) hs (refInit A t) r) : Trace (Fires t) fs r u := by
  induction path generalizing hs with
  | nil => exact .nil
  | cons edge _ ih =>
    have pre := ((SourceReadMachine.explained_iff ct (.nil (s := refInit A t))).mp prior).1.steps
    have strict := SourceReadMachine.of_justified edge (t := t) (by
      intro b fan
      obtain ⟨xs,rows,read⟩ := total prior (SourcePrefixReplay.fan_active edge fan)
      obtain ⟨c,selected⟩ := choose read
      have yes : Justifies t _ _ _ c := ⟨xs,rows,read,selected⟩
      exact ((SourceReadMachine.agrees ct pre yes).symm.trans (bit_of edge fan)) ▸ yes)
    exact .cons strict (ih (prior.append (.cons strict .nil)))

theorem trace_iff (ct : t.Closed) (total : Total A t) :
    Trace (Fires t) fs (refInit A t) u ↔ Trace (RefFire compareRequests) fs (refInit A t) u :=
  ⟨fun src => ((SourceReadMachine.explained_iff ct (.nil (s := refInit A t))).mp src).1,
    fun path => from_native ct total path .nil⟩

/-- Pointwise coverage may use a different finite budget at each reachable
    redex. Checking it on the implementation is equivalent to the purely
    source-side condition above, including when the net never halts. -/
theorem pointwise_iff (ct : t.Closed) : Total A t ↔
    NativeUniformBudget.Pointwise SingleIdentityScheduleAudit.lookup compareRequests (refInit A t) := by
  constructor
  · intro total k r p n pre live
    obtain ⟨fs,path,_⟩ := pre.labels
    obtain ⟨xs,rows,read⟩ := total ((trace_iff ct total).mpr path) live
    obtain ⟨c,pick⟩ := choose read
    have selected := SourceReadMachine.agrees ct pre ⟨xs,rows,read,pick⟩
    exact ⟨xs.length,(SourceReadMachine.bounded_iff ct pre).mpr
      ⟨xs,rows,Nat.le_refl _,read,pick.trans (congrArg some selected).symm⟩⟩
  · intro all fs r p n path live
    have pre := ((SourceReadMachine.explained_iff ct (.nil (s := refInit A t))).mp path).1.steps
    obtain ⟨m,hit⟩ := all pre live
    obtain ⟨xs,rows,_,read,_⟩ := (SourceReadMachine.bounded_iff ct pre).mp hit
    exact ⟨xs,rows,read⟩

theorem total_of_halt (ct : t.Closed) (src : Trace (Fires t) fs (refInit A t) u)
    (stopped : ReferenceCertificate.stopped u.net = true) : Total A t := by
  obtain ⟨m,covered⟩ := SourceReadMachine.uniform_of_halt ct src
    ((ReferenceCertificate.stopped_iff compareRequests u).mp stopped)
  exact (pointwise_iff ct).mpr (fun pre live => ⟨m,covered pre live⟩)

private theorem steps_iff (ct : t.Closed) (total : Total A t) :
    Steps (SourceReadJoin.Step t) k (refInit A t) r ↔ Steps (RefStep compareRequests) k (refInit A t) r := by
  constructor
  · intro h; obtain ⟨fs,path,len⟩ := h.labels
    exact len ▸ ((trace_iff ct total).mp path).steps
  · intro h; obtain ⟨fs,path,len⟩ := h.labels
    exact len ▸ ((trace_iff ct total).mpr path).steps

private theorem step_iff (ct : t.Closed) (total : Total A t)
    (pre : Steps (RefStep compareRequests) k (refInit A t) r) :
    SourceReadJoin.Step t r u ↔ RefStep compareRequests r u := by
  constructor
  · rintro ⟨f,e⟩; exact ⟨f,SourceReadMachine.native ct pre e⟩
  · rintro ⟨f,e⟩
    obtain ⟨fs,path,_⟩ := pre.labels
    have src := from_native ct total (.cons e .nil) ((trace_iff ct total).mpr path)
    cases src with
    | cons head tail => cases tail; exact ⟨f,head⟩

private theorem visited {S : Type} {s : S} {f : Nat → S} {R : S → S → Prop} (start : f 0 = s)
    (edge : ∀ i, R (f i) (f (i+1))) (i : Nat) : Steps R i s (f i) := by
  induction i with
  | zero => rw [start]; exact .nil
  | succ j ih => exact ih.snoc (edge j)

/-- The same state stream realizes an infinite schedule on both sides.
    It can starve some enabled redex forever. -/
theorem stream_iff {f : Nat → RefState} (ct : t.Closed) (total : Total A t) (start : f 0 = refInit A t) :
    (∀ i : Nat, SourceReadJoin.Step t (f i) (f (i+1))) ↔
    ∀ i : Nat, RefStep compareRequests (f i) (f (i+1)) := by
  constructor
  · intro all i
    exact (step_iff ct total ((steps_iff ct total).mp (visited start all i))).mp (all i)
  · intro all i
    exact (step_iff ct total (visited start all i)).mpr (all i)

theorem maximal_iff (ct : t.Closed) (total : Total A t) :
    Schedule.MaximalRun (SourceReadJoin.Step t) (refInit A t) out ↔
    Schedule.MaximalRun (RefStep compareRequests) (refInit A t) out := by
  constructor
  · intro run
    cases run with
    | finite path stop =>
      have p := (steps_iff ct total).mp path
      exact .finite p (fun u step => stop u ((step_iff ct total p).mpr step))
    | infinite run =>
      obtain ⟨f,start,edges⟩ := run
      exact .infinite ⟨f,start,(stream_iff ct total start).mp edges⟩
  · intro run
    cases run with
    | finite path stop =>
      exact .finite ((steps_iff ct total).mpr path) (fun u step => stop u ((step_iff ct total path).mp step))
    | infinite run =>
      obtain ⟨f,start,edges⟩ := run
      exact .infinite ⟨f,start,(stream_iff ct total start).mpr edges⟩

/-- Every charge and bounded read at an arbitrary physical observation
    point can now be recovered from a strict source run, with no termination
    or global bound assumption. -/
theorem physical_prefix (ct : t.Closed) (total : Total A t)
    (prior : Trace (Fires t) hs (refInit A t) r)
    (actual : Trace (Fire FrontCopyMachine.machine) cs (graphOf (FrontCopyReplay.decode r)) target) :
    ∃ fs u, Trace (Fires t) fs r u ∧ cs = fs.map GroupedReferenceProjection.charge ∧
      graphOf (FrontCopyReplay.decode u) = target ∧
      (∀ fuel, FrontCopyTerminal.atFuel u fuel = GroupedKeyedObservation.atFuel target fuel) ∧
      ∀ term, FrontCopyTerminal.fanObservation.denotes u term ↔ RetainedRoot.physical target term := by
  have pre := ((trace_iff ct total).mp prior).steps
  obtain ⟨fs,u,path,paid,equal,read,root⟩ := FrontCopyPrefixRead.lift ct pre actual
  exact ⟨fs,u,from_native ct total path prior,paid,equal,read,root⟩

end S8S10.PortOrigin.SourceReadTotality
