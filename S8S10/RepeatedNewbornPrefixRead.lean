import S8S10.RepeatedNextSavedBinding

namespace S8S10.PortOrigin.RepeatedNewbornPrefixRead

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (run initial step)
open RepeatedSource (source)
open RepeatedNewbornResidualScan (visible candidates)
open RepeatedNextOriginTable (rows newbornWire)
open ExtendedSourceMachine (Read Fires)
open SourceTableCrossing (Crosses)

/-- Stop at the first prefix where both dynamic binders are visible, even if a
    later substitution in the supplied script consumes one of them. -/
def firstVisible (s : Marked) (moves : List Addr) : Option Marked :=
  if visible s then some s else
    match moves with
    | [] => none
    | a :: rest => (step s a).bind fun u => firstVisible u rest

private theorem prefix_of_found (found : firstVisible s moves = some w) :
    ∃ pre rest, moves = pre ++ rest ∧ run s pre = some w ∧ visible w = true := by
  induction moves generalizing s with
  | nil =>
    cases seen : visible s <;> simp [firstVisible,seen] at found
    exact ⟨[],[],rfl,found ▸ rfl,found ▸ seen⟩
  | cons a rest ih =>
    cases seen : visible s with
    | true =>
      simp [firstVisible,seen] at found
      exact ⟨[],_,rfl,found ▸ rfl,found ▸ seen⟩
    | false =>
      obtain ⟨u,fired,next⟩ := Option.bind_eq_some_iff.mp (by simpa [firstVisible,seen] using found)
      obtain ⟨pre,tail,rfl,ran,both⟩ := ih next
      exact ⟨a :: pre,tail,rfl,by simp [run,fired,ran],both⟩

private theorem found_of_prefix (ran : run s pre = some w) (seen : visible w = true) (tail : List Addr) :
    ∃ u, firstVisible s (pre ++ tail) = some u := by
  induction pre generalizing s with
  | nil =>
    cases Option.some.inj ran
    cases tail <;> exact ⟨w,by simp [firstVisible,seen]⟩
  | cons a rest ih =>
    cases here : visible s with
    | true => exact ⟨s,by simp [firstVisible,here]⟩
    | false =>
      obtain ⟨v,fired,later⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨u,found⟩ := ih later
      exact ⟨u,by simp [firstVisible,here,fired,found]⟩

/-- The only machine input is the producing COMM output's static use.
    Each cell checks the actual variable and its de Bruijn binder. -/
def table (moves : List Addr) (use : Bool) : Option FanJointWitness.Cells :=
  (firstVisible (initial source) moves).map fun s => IdentityOperandCells.read s (candidates s use)

theorem table_iff : table moves use = some cells ↔ RepeatedNextSavedBinding.Saved moves use cells := by
  constructor
  · intro hit
    obtain ⟨w,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨pre,rest,split,ran,seen⟩ := prefix_of_found found
    exact ⟨pre,rest,w,split,ran,seen,rfl⟩
  · rintro ⟨pre,rest,w,rfl,ran,seen,rfl⟩
    obtain ⟨u,found⟩ := found_of_prefix ran seen rest
    obtain ⟨_,_,_,earlier,both⟩ := prefix_of_found found
    simp only [table,found,Option.map_some]
    rw [RepeatedNewbornResidualScan.reachable_cells earlier both,RepeatedNewbornResidualScan.reachable_cells ran seen]

/-- At a waiting COMM output the independently chosen source history supplies
    the table before the physical step. Every quiet continuation out of its
    named successor inherits both partial and root readback from 'Crosses'. -/
theorem waiting (past : Schedule.Trace (Fires source) fs RepeatedTrace.initial r)
    (comm : ∃ f ∈ fs, f.action.pairing = some false) (live : HistoryOracle.LiveFan r p n)
    (pin : (SocketCausality.atNode r p .dupPos).bind RepeatedNewbornPin.outputUse = some use)
    (exposes : RepeatedBinderHistory.Exposes moves) :
    ∃ cells, table moves use = some cells ∧ cells = rows (newbornWire use) ∧
      (∀ d, PreservesBinding (BindingChoice.binding cells) d ↔ d = true) ∧
      ∀ d, (∃ f u, Crosses Read source r p n d f u) ↔ BindingChoice.select cells = some d := by
  have closed := RepeatedCoverageFrontier.closed
  have prior := ((SourceTableSemantics.explained_iff ExtendedSourceMachine.compatible closed
    (.nil (s := RepeatedTrace.initial))).mp past).1
  obtain ⟨xs,w,_,read,_,ports,_⟩ := RepeatedNextOriginTable.recover prior comm live
  have eq := funext (ports use pin)
  subst w
  let cells := rows (newbornWire use)
  have computed : table moves use = some cells :=
    table_iff.mpr ((RepeatedNextSavedBinding.saved_iff exposes).mpr rfl)
  have only := RepeatedEarlyMeetings.diagonal (q := cells) (w := fun i _ => newbornWire use i)
    (fun i j => by simp [cells,rows])
  have select := (BindingChoice.select_eq_some_iff cells true).mpr only
  refine ⟨cells,computed,rfl,only.2,fun d => ?_⟩
  rw [SourceTableCrossing.crosses_iff ExtendedSourceMachine.compatible closed past live]
  constructor
  · intro why
    have same := ExtendedSourceMachine.coherent live why ⟨xs,cells,read,select⟩
    exact same.symm ▸ select
  · intro decision
    exact ⟨xs,cells,read,decision⟩

/-- Pick the next fan in the physical log without testing its decision.
    Its two principals fix the table; for a newborn it can also be computed
    from any exposing source script. The reference successor is shared by
    the entire family of finite physical continuations. -/
theorem scheduled
    (path : Schedule.Trace RepeatedNextPhysicalInterval.Phys cs RepeatedNextPhysicalInterval.start target)
    (cut : RepeatedNextPhysicalInterval.locate cs = some (a,b)) :
    ∃ q h fs r f u xs w,
      Schedule.Trace (Fires source) fs RepeatedTrace.initial r ∧
      fs.map GroupedReferenceProjection.charge = a.before ++ a.event :: b.before ∧
      graphOf (FrontCopyReplay.decode r) = q ∧ RepeatedNextPhysicalInterval.Phys q b.event h ∧
      Fires source r f u ∧ GroupedReferenceProjection.charge f = b.event ∧
      graphOf (FrontCopyReplay.decode u) = h ∧ Schedule.Trace RepeatedNextPhysicalInterval.Phys b.after_ h target ∧
      RepeatedNextOriginTable.Origin r f.positiveId f.negativeId xs w ∧
      Read source r f.positiveId f.negativeId xs (rows w) ∧ (w false).2 ≠ (w true).2 ∧
      (∀ use, (SocketCausality.atNode r f.positiveId .dupPos).bind RepeatedNewbornPin.outputUse = some use →
        ∀ moves, RepeatedBinderHistory.Exposes moves → table moves use = some (rows w)) ∧
      (∀ d, PreservesBinding (BindingChoice.binding (rows w)) d ↔ d = true) ∧
      RepeatedNextPhysicalInterval.pairing b.event = some true ∧ RepeatedNextPhysicalRead.Continues u h := by
  obtain ⟨q,h,fs,r,f,u,xs,w,_,step,post,prior,fees,here,edge,paid,there,
    origin,read,distinct,saved,only,ann,suffix⟩ := RepeatedNextSavedBinding.crossing path cut
  exact ⟨q,h,fs,r,f,u,xs,w,prior,fees,here,step,edge,paid.symm,there,post,origin,read,distinct,
    fun use pin moves seen => table_iff.mpr ((saved use pin moves seen _).mpr rfl),only,ann,suffix⟩

/-- The last state of this script has already lost the first diagonal wire.
    Reading its prefix still recovers both marked bindings. -/
theorem consumed (use : Bool) :
    table RepeatedBinderHistory.defaultMoves use = some (rows (newbornWire use)) ∧
    (RepeatedNewbornResidualScan.scan source RepeatedBinderHistory.defaultMoves 0 use).bind
      (fun cells => cells false false) = some [] :=
  ⟨table_iff.mpr ((RepeatedNextSavedBinding.saved_iff RepeatedBinderHistory.defaultSeen).mpr rfl),
    RepeatedNewbornResidualScan.consumed_row use⟩

end S8S10.PortOrigin.RepeatedNewbornPrefixRead
