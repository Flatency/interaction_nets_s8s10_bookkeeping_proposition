import S8S10.CopiedFanSourceSearch

namespace S8S10.PortOrigin.CommForkInputRead

open CommForkRecognition (Site Exposed)
open CommForkSubdivision (child)
open FiniteSourceHistory (initial step run)
open CopiedFanWindow (covers)
open CommForkReport (table)
open CommResidualPorts (candidates cell)

/-- The original uncopied compiler edge is the base case of the more
    general copied-edge decoder. Both recognizers identify the parent. -/
theorem agrees (ok : Exposed g t (child a side divider)) :
    CopiedFanReports.site g (child a side divider).key = some (a.key,side) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,moving,_⟩ := CommForkReport.model (CommForkSubdivision.parent ok)
  have wire := (Bool.and_eq_true_iff.mp ok.path).2
  have ready : ((FrozenSocketOrigins.locate g a.key.1).bind FrozenSocketOrigins.Origin.request).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨_,Option.bind_eq_some_iff.mpr ⟨_,hp,moving⟩⟩
  change CommForkWalk.joins g (.fork a.object a.spine.divider) .dupNeg (1+side.toNat) (.fork a.object divider) = true at wire
  have birth (p n c : SocketCausality.Tree) (b : Bool)
      (req : ((FrozenSocketOrigins.locate g p).bind FrozenSocketOrigins.Origin.request).isSome = true)
      (edge : CopiedFanEdge.check g b n c = true) :
      CopiedFanReports.site g (CommResidualPorts.out p n (2+b.toNat),c) = some ((p,n),b) := by
    cases b <;> simp [CommResidualPorts.out,CopiedFanReports.site,req,edge,guard]
  exact birth a.key.1 a.key.2 _ side ready wire

/-- The source beta window of an original fork spine validates all
    entries in both parent rows. Its whole ordered row survives the test. -/
theorem covered (ok : Exposed g t a) (win : CommForkHistories.Window t a.cut xs u) (side : Bool) :
    CopiedFanWindow.Window t g a.key side xs u := by
  obtain ⟨s,_,_,q,r,_,_,_,_,_,ev,inside,req,atArg,hp,moving,hn⟩ := CommForkReport.model ok
  have eq := CommForkHistories.same ok ev.fire win
  obtain ⟨pre,before,tail,len,ran,_,late,rest⟩ := win
  obtain ⟨fin,last⟩ := Option.isSome_iff_exists.mp rest
  refine ⟨pre ++ [a.cut],tail,fin,by simpa using len,by simp [FiniteSourceHistory.run_append,ran,run,late],last,?_⟩
  apply CopiedFanWindow.covers_iff.mpr
  intro i
  have raw : candidates g a.key.1 a.key.2 i side = some (cell q r i side) := by
    simp [candidates,hp,moving,hn]
  have full := (congrFun (congrFun eq i) side).trans (CommResidualBinding.total ev inside req atArg hp moving hn i side)
  change CommResidualPorts.read _ _ _ _ _ _ = _ at full
  rw [CommResidualPorts.read_of hp moving hn] at full
  exact ⟨_,raw,fun w mem => beq_iff_eq.mp (List.filter_eq_self.mp (Option.some.inj full) w mem)⟩

/-- Every old report on a successor in an original compiler spine is
    accepted unchanged by the input-loop and history reconstruction. -/
theorem extends_old (ct : t.Closed) {a : Site}
    (old : CommForkHistories.reports t g (child a side divider).key xs w) :
    CopiedFanInputRead.computed t g (child a side divider).key xs w := by
  obtain ⟨b,u,name,checked,win,eq⟩ := old
  cases Option.some.inj (name.symm.trans (CommForkRecognition.named _))
  have ok := CommForkRecognition.check_iff.mp checked
  apply (CopiedFanInputRead.computed_iff ct).mpr
  exact ⟨a.key,side,u,agrees ok,covered (CommForkSubdivision.parent ok) win side,eq⟩

theorem compatible (A : Placement) (ct : t.Closed) {a : Site}
    (old : CommForkHistories.reports t (compileRoot A t) (child a side divider).key xs v)
    (new_ : CopiedFanInputRead.fromInput t (compileRoot A t) (child a side divider).key ys w) : v = w := by
  have earlier := (CopiedFanInputRead.computed_iff ct).mp (extends_old ct old)
  have later := (CopiedFanInputRead.graph_iff ct).mp new_
  have e := earlier
  obtain ⟨par,b,_,hit,_⟩ := e
  exact ((CopiedFanWindow.reports_iff A ct hit).mp earlier).2.trans ((CopiedFanWindow.reports_iff A ct hit).mp later).2.symm

end S8S10.PortOrigin.CommForkInputRead
