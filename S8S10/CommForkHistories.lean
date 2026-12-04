import S8S10.CommForkReport
import S8S10.SourceDisjointHistory

namespace S8S10.PortOrigin.CommForkHistories

open FiniteSourceHistory (initial run step)
open RepeatedLocalHistory (subtree)
open CommForkRecognition (Site Exposed site check)
open CommForkReport (table)
open CommResidualPorts (cell)
open SourceReportSchedules (Reports reader)
open ProducerBindingTransport (key)
open Lamping
open LampingProjection (AccessBinds encode)
open LampingCheckpointWires (seed)

/-- The window can occur in the middle of a legal source script. The
    lexical redex must still have its input markings, including the uses of
    both binders. No test mentions fan answers or output observations. -/
def Window (t : Term) (cut : Source.Addr) (xs : List Source.Addr) (at_ : Development.Marked) : Prop :=
  ∃ pre before tail, xs = pre ++ cut :: tail ∧ run (initial t) pre = some before ∧
    subtree before cut = subtree (initial t) cut ∧ step before cut = some at_ ∧ (run at_ tail).isSome

theorem first (fire : step (initial t) cut = some s) : Window t cut [cut] s :=
  ⟨[],initial t,[],rfl,rfl,rfl,fire,rfl⟩

theorem independent (fire : step (initial t) cut = some s)
    (legal : run (initial t) pre = some before) (away : ∀ p ∈ pre, SourceDisjointHistory.Apart p cut) :
    ∃ u, run s pre = some u ∧ Window t cut (pre ++ [cut]) u := by
  obtain ⟨u,go,late⟩ := SourceDisjointHistory.run_exchange away legal fire
  exact ⟨u,go,pre,before,[],rfl,legal,SourceDisjointHistory.run_subtree away legal,late,rfl⟩

theorem same (ok : Exposed g t a) (fire : step (initial t) a.cut = some s)
    (win : Window t a.cut xs u) : table g a.key u = table g a.key s := by
  obtain ⟨pre,before,_,_,go,kept,late,_⟩ := win
  have ran : run (initial t) (pre ++ [a.cut]) = some u := by simp [FiniteSourceHistory.run_append,go,run,late]
  obtain ⟨s',d,e,q,r,_,_,_,_,_,ev,inside,req,atArg,hp,moving,hn⟩ := CommForkReport.model ok
  cases Option.some.inj (ev.fire.symm.trans fire)
  funext i j
  rw [show table g a.key s i j = some (cell q r i j) from CommResidualBinding.total ev inside req atArg hp moving hn i j,
    table,CommResidualPorts.read_of hp moving hn]
  apply congrArg some
  apply List.filter_eq_self.mpr
  rintro ⟨x,b⟩ mem
  rw [CommResidualBinding.ordered ev.fork ev.req inside req] at mem
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp h
  obtain ⟨vx,ob,bound⟩ := CommResidualBinding.wireAt_after ev inside atArg kept late hv hw
  exact beq_iff_eq.mpr ((VariablePortReference.owner_iff ran).mpr
    ⟨_,_,vx.trans (congrArg (some ∘ Prod.fst) eq),ob.trans (congrArg (some ∘ Prod.snd) eq),bound⟩)

def reports : Reports := fun t g k xs w =>
  ∃ a u, site k = some a ∧ check g t a = true ∧ Window t a.cut xs u ∧ w = table g k u

/-- All legal windows of this producer key give the identical four lists.
    Completeness in the reverse direction also excludes vacuous agreement. -/
theorem reports_iff (named : site k = some a) (fire : step (initial t) a.cut = some s) :
    reports t g k xs w ↔ Exposed g t a ∧ (∃ u, Window t a.cut xs u) ∧ w = table g a.key s := by
  have raw := CommForkRecognition.key_of named
  constructor
  · rintro ⟨b,u,pin,ck,win,rfl⟩
    cases Option.some.inj (pin.symm.trans named)
    have ok := CommForkRecognition.check_iff.mp ck
    exact ⟨ok,⟨u,win⟩,raw ▸ same ok fire win⟩
  · rintro ⟨ok,⟨u,win⟩,rfl⟩
    exact ⟨a,u,named,CommForkRecognition.check_iff.mpr ok,win,raw ▸ (same ok fire win).symm⟩

theorem unique (one : reports t g k xs v) (two : reports t g k ys w) : v = w := by
  have h := one
  obtain ⟨a,_,named,ck,_⟩ := h
  obtain ⟨s,_,_,fire,_⟩ := CommForkReport.exposure (CommForkRecognition.check_iff.mp ck)
  exact ((reports_iff named fire).mp one).2.2.trans ((reports_iff named fire).mp two).2.2.symm

theorem selects (one : reports t g k xs v) : BindingChoice.select v = some false := by
  have h := one
  obtain ⟨a,_,named,ck,_⟩ := h
  obtain ⟨s,_,_,fire,pick,_⟩ := CommForkReport.exposure (CommForkRecognition.check_iff.mp ck)
  exact ((reports_iff named fire).mp one).2.2.symm ▸ pick

theorem justifies (hit : key r p n = some k) (named : site k = some a) (ok : Exposed r.initialNet t a) :
    SourceTableSemantics.Justifies (reader reports) t r p n b ↔ b = false := by
  constructor
  · rintro ⟨_,_,⟨_,_,h⟩,pick⟩; exact Option.some.inj (pick.symm.trans (selects h))
  · rintro rfl
    obtain ⟨s,_,_,fire,pick,_⟩ := CommForkReport.exposure ok
    exact ⟨[a.cut],_,⟨k,hit,(reports_iff named fire).mpr ⟨ok,⟨s,first fire⟩,rfl⟩⟩,pick⟩

/-- Two schedules may allocate entirely different physical node numbers.
    A match of parsed source names and producer slots suffices for every
    report, even if the two source scripts differ. -/
theorem schedules (base : r.initialNet = z.initialNet)
    (p1 : key r p n = some k) (p2 : key z p' n' = some l)
    (name1 : site k = some a) (name2 : site l = some a)
    (obs1 : reader reports t r p n xs v) (obs2 : reader reports t z p' n' ys w) : v = w := by
  obtain ⟨k',h,one⟩ := obs1
  obtain ⟨l',h',two⟩ := obs2
  cases Option.some.inj (h.symm.trans p1)
  cases Option.some.inj (h'.symm.trans p2)
  have eq := (CommForkRecognition.key_of name1).symm.trans (CommForkRecognition.key_of name2)
  exact unique one (base.symm ▸ eq.symm ▸ two)

def cross (r : RefState) (p n : Nat) := (Trace.Move.mk p n .dupPos .dupNeg).fire r

theorem commit (active : HistoryOracle.LiveFan r p n)
    (produced : key r p n = some k) (named : site k = some a) (ok : Exposed r.initialNet t a) :
    SourceTableSemantics.Fires (reader reports) t r
      (frameOf (fun _ _ _ => false) r p n .dupPos .dupNeg) (cross r p n) := by
  apply SourceTableSemantics.of_justified
    (RefFire.fire (oracle := fun _ _ _ => false) active (show nativeRhs false .dupPos .dupNeg = some _ from rfl))
  intro b pair
  exact (justifies produced named ok).mpr (Option.some.inj pair).symm

/-- One graph certifies every such source exposure on every admitted
    spine of this source redex. The graph can be chosen before any of them. -/
theorem graph (ct : t.Closed) (fire : step (initial t) cut = some s) :
    ∃ (z : AG.ActualNet (AG.Boundary (encode t))) (ss : List AG.Schema),
      AG.GraphTrace (AG.ActualNet.initial (encode t)) z ss ∧
      ∀ {a : Site} {k xs w}, site k = some a → a.cut = cut → reports t g k xs w →
        BindingChoice.select w = some false ∧ ∀ i j, ∃ ws, w i j = some ws ∧
          CommResidualPorts.auxiliary g (CommResidualPorts.out k.1 k.2 i.toNat) j = some ws ∧
          CommResidualPorts.auxiliary g (CommResidualPorts.out k.1 k.2 (2+j.toNat)) i = some ws ∧
          ∀ x b, (x,b) ∈ ws → ∀ rival, (seed s (AccessBinds z.net (.inl ())) x rival ↔ rival = b) := by
  obtain ⟨z,ss,_,tr,check_⟩ := CommForkReport.graph (g := g) ct fire
  refine ⟨z,ss,tr,?_⟩
  intro a k xs w pin sameCut evidence
  obtain ⟨ok,_,rfl⟩ := (reports_iff pin (sameCut.symm ▸ fire)).mp evidence
  obtain ⟨sel,all⟩ := check_ a ok sameCut
  rw [← CommForkRecognition.key_of pin]
  refine ⟨sel,fun i j => ?_⟩
  obtain ⟨ws,rows,access⟩ := all i j
  exact ⟨ws,rows.1,rows.2.1,rows.2.2.1,access⟩

end S8S10.PortOrigin.CommForkHistories
