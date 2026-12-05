import S8S10.NativeReturnHeadInversion

namespace S8S10.PortOrigin.NativeReturnWireBinding

open Schedule (Trace)
open SourceTableSemantics (Fires)
open NativeInputForkBridge (Untouched)
open NativeRetainedFanNames (record)
open NativeLambdaReturnAncestry (copyAction appCopyAction)

private theorem mate_unique {g : Net Tag} (wf : g.WellFormed nativeSignature [.neg])
    (left : g.HasWire a b) (right : g.HasWire a c) : b = c := by
  simp only [Net.WellFormed,Net.wellFormedB,Bool.and_eq_true,decide_eq_true_eq] at wf
  exact unique_mate wf.1.1.2 left right

private theorem active (fire : RefFire o r f u) :
    ActiveAt nativeSignature r.net f.positiveId f.negativeId
      f.action.positive f.action.negative := by cases fire; assumption

private theorem kept_wire (fire : RefFire o r f u)
    (wire : r.net.HasWire (.port x 0) (.port y 0))
    (xp : x ≠ f.positiveId) (xn : x ≠ f.negativeId)
    (yp : y ≠ f.positiveId) (yn : y ≠ f.negativeId) :
    u.net.HasWire (.port x 0) (.port y 0) := by
  cases fire
  exact wire.elim (fun h => .inl (contract_retains_wire h ⟨xp,xn⟩ ⟨yp,yn⟩))
    (fun h => .inr (contract_retains_wire h ⟨yp,yn⟩ ⟨xp,xn⟩))

/-- A principal tether cannot be broken while its other endpoint survives.
No producer equality, source-address injectivity, or binder-survival premise. -/
theorem principal_tether (wf : r.net.WellFormed nativeSignature [.neg])
    (run : Trace (RefFire o) fs r u)
    (wire : r.net.HasWire (.port x 0) (.port y 0)) (kept : Untouched y fs) :
    Untouched x fs ∧ u.net.HasWire (.port x 0) (.port y 0) := by
  induction run with
  | nil => exact ⟨by simp [Untouched],wire⟩
  | @cons s f u fs v fire tail ih =>
    have ya := kept _ (.head _)
    have pair := (active fire).2.2.2.2.2
    have xa : x ≠ f.positiveId ∧ x ≠ f.negativeId := by
      constructor
      · intro eq
        have hit := mate_unique wf (eq ▸ wire) pair
        exact ya.2 (Endpoint.port.inj hit).1
      · intro eq
        have hit := mate_unique wf (eq ▸ wire) pair.symm
        exact ya.1 (Endpoint.port.inj hit).1
    obtain ⟨rest,last⟩ := ih (FixedReference.wellFormed wf fire)
      (kept_wire fire wire xa.1 xa.2 ya.1 ya.2)
      (fun c mem => kept c (.tail _ mem))
    refine ⟨?_,last⟩
    intro c mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact xa
    · exact rest c mem

/-- At a later actual APP consumption the surviving tether determines the
moving physical principal, not just its projected source address. -/
theorem tether_forces_moving (wf : r.net.WellFormed nativeSignature [.neg])
    (run : Trace (RefFire o) fs r s) (fire : RefFire otherOracle s c z)
    (wire : r.net.HasWire (.port x 0) (.port c.negativeId 0))
    (kept : Untouched c.negativeId fs) :
    c.positiveId = x ∧ Untouched x fs := by
  obtain ⟨saved,last⟩ := principal_tether wf run wire kept
  have same := mate_unique (FixedReference.wellFormed_trace wf run)
    (active fire).2.2.2.2.2.symm last.symm
  exact ⟨(Endpoint.port.inj same).1,saved⟩

/-- Complete parent equality follows from the literal post-lambda-copy
principal tether and survival of the passive APP. The binder's survival and
its identity as the later moving parent are conclusions. -/
theorem parent_of_tether (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (copy : f.action = copyAction)
    (between : Trace (Fires R source) gs u s)
    (appBirth : Fires R source s c z) (_appCopy : c.action = appCopyAction)
    (wire : u.net.HasWire (.port (f.before.nextId + 2) 0) (.port c.negativeId 0))
    (appKept : Untouched c.negativeId gs)
    (movingRecord : record s c.positiveId .dupPos = some moving) :
    ∃ lam request,
      record r f.positiveId .lam = some lam ∧ record r f.negativeId .dupNeg = some request ∧
      moving = .output copyAction 2 lam request ∧
      c.positiveId = f.before.nextId + 2 ∧ Untouched (f.before.nextId + 2) gs := by
  obtain ⟨lam,request,_,_,left,right,_,outputs,_⟩ :=
    NativeLambdaReturnAncestry.birth_records closed pre birth copy
  have fullPre := pre.append (.cons birth .nil)
  obtain ⟨ob,run⟩ := FiniteNativeReplay.fixed between
  obtain ⟨op,start⟩ := FiniteNativeReplay.fixed fullPre
  -- The native replay of the middle need not have the same oracle as the prefix.
  have wf := reference_compiled_wellFormed closed start.steps
  obtain ⟨bit,step⟩ := appBirth.1
  obtain ⟨id,saved⟩ := tether_forces_moving wf run step wire appKept
  have same := (NativeInputForkBridge.survives run (outputs 2 (by decide)).1 saved).2.1
  have birthRecord := (outputs 2 (by decide)).2
  change record s (f.before.nextId + 2) .dupPos = record u (f.before.nextId + 2) .dupPos at same
  change record u (f.before.nextId + 2) .dupPos = some (.output copyAction 2 lam request) at birthRecord
  rw [id,same,birthRecord] at movingRecord
  exact ⟨lam,request,left,right,(Option.some.inj movingRecord).symm,id,saved⟩

/-- Replace explicit APP non-consumption by two reads of the same complete
passive producer. Backwards producer freshness proves both the physical
identity and its survival; this is not injectivity of source addresses. -/
theorem parent_of_passive_record (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (copy : f.action = copyAction)
    (between : Trace (Fires R source) gs u s)
    (appBirth : Fires R source s c z) (appCopy : c.action = appCopyAction)
    (wire : u.net.HasWire (.port (f.before.nextId + 2) 0) (.port appId 0))
    (firstApp : record u appId .app = some app)
    (lastApp : record s c.negativeId .app = some app)
    (movingRecord : record s c.positiveId .dupPos = some moving) :
    ∃ lam request,
      record r f.positiveId .lam = some lam ∧ record r f.negativeId .dupNeg = some request ∧
      moving = .output copyAction 2 lam request ∧
      c.positiveId = f.before.nextId + 2 ∧ Untouched (f.before.nextId + 2) gs := by
  obtain ⟨id,_,saved⟩ := NativeReturnOriginRecovery.record_survival_back closed
    (pre.append (.cons birth .nil)) between firstApp lastApp
  subst appId
  exact parent_of_tether closed pre birth copy between appBirth appCopy wire saved movingRecord

/-- For an actual lambda birth followed by an actual APP firing, full parent
identity is equivalent to survival of that binder front and its final
principal connection. Both sides concern literal history, not source marks. -/
theorem parent_iff_live_tether (closed : source.Closed)
    (pre : Trace (Fires R source) fs (refInit A source) r)
    (birth : Fires R source r f u) (copy : f.action = copyAction)
    (between : Trace (Fires R source) gs u s) (appBirth : Fires R source s c z)
    (movingRecord : record s c.positiveId .dupPos = some moving) :
    ∃ lam request,
      record r f.positiveId .lam = some lam ∧ record r f.negativeId .dupNeg = some request ∧
      (moving = .output copyAction 2 lam request ↔
        Untouched (f.before.nextId + 2) gs ∧
          s.net.HasWire (.port (f.before.nextId + 2) 0) (.port c.negativeId 0)) := by
  obtain ⟨lam,request,_,_,left,right,_,outputs,_⟩ :=
    NativeLambdaReturnAncestry.birth_records closed pre birth copy
  have first : record u (f.before.nextId + 2) .dupPos = some (.output copyAction 2 lam request) :=
    (outputs 2 (by decide)).2
  have fullPre := pre.append (.cons birth .nil)
  obtain ⟨bit,step⟩ := appBirth.1
  have pair := (active step).2.2.2.2.2
  refine ⟨lam,request,left,right,?_⟩
  constructor
  · intro eq
    have last := movingRecord
    rw [eq] at last
    obtain ⟨id,_,saved⟩ := NativeReturnOriginRecovery.record_survival_back closed fullPre between first last
    exact ⟨saved,by simpa only [id] using pair⟩
  · rintro ⟨saved,wire⟩
    obtain ⟨o,prior⟩ := FiniteNativeReplay.fixed (fullPre.append between)
    have id := (Endpoint.port.inj (mate_unique
      (reference_compiled_wellFormed closed prior.steps) pair.symm wire.symm)).1
    obtain ⟨ob,run⟩ := FiniteNativeReplay.fixed between
    have kept : record s (f.before.nextId + 2) .dupPos = record u (f.before.nextId + 2) .dupPos :=
      (NativeInputForkBridge.survives run (outputs 2 (by decide)).1 saved).2.1
    rw [id,kept,first] at movingRecord
    exact (Option.some.inj movingRecord).symm

/-- A successful original socket read retains an input-constructor test
that fromKey's mark projection alone does not express. -/
theorem socket_passive_input
    (read : SocketCausality.socket g (.output a slot pos neg) b = some socket) :
    ∃ left aux bs name,
      PropagatedSocket.frontLayout a slot = some (left,aux,bs) ∧
      (if left then neg else pos) = SocketCausality.Tree.input name := by
  unfold SocketCausality.socket at read
  obtain ⟨⟨left,aux,bs⟩,layout,rest⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at rest
  split at rest <;> try contradiction
  exact ⟨left,aux,bs,_,layout,by assumption⟩

/-- Combining fromKey with both original socket reads forces the passive
APP and lambda parents to be original input constructors. It does not equate
the moving parent with a particular lambda-copy output. -/
theorem descriptor_input_heads
    (path : Trace (Fires R source) fs (refInit A source) r)
    (named : ProducerBindingTransport.key r positive negative = some k)
    (found : MultiOwnerBodyReturn.fromKey source r.initialNet k = some focus)
    (posSocket : SocketCausality.socket r.initialNet k.1 b = some ps)
    (negSocket : SocketCausality.socket r.initialNet k.2 d = some ns) :
    ∃ moving app lam request appName lamName,
      k.1 = .output appCopyAction 3 moving app ∧ k.2 = .output copyAction 3 lam request ∧
      app = .input appName ∧ lam = .input lamName := by
  obtain ⟨moving,app,lam,request,left,right⟩ :=
    NativeReturnHeadInversion.actual_heads path named found
  rw [left] at posSocket
  rw [right] at negSocket
  obtain ⟨l,aux,bs,appName,layout,ap⟩ := socket_passive_input posSocket
  obtain ⟨l',aux',bs',lamName,layout',lp⟩ := socket_passive_input negSocket
  have appLayout : PropagatedSocket.frontLayout appCopyAction 3 = some (true,1,⟨false,true⟩) := by decide
  have lamLayout : PropagatedSocket.frontLayout copyAction 3 = some (false,1,⟨false,true⟩) := by decide
  rw [appLayout] at layout
  rw [lamLayout] at layout'
  cases Option.some.inj layout
  cases Option.some.inj layout'
  exact ⟨moving,app,lam,request,appName,lamName,left,right,ap,lp⟩

end S8S10.PortOrigin.NativeReturnWireBinding
