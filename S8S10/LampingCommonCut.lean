import S8S10.LampingSocketAccess
import S8S10.LampingSourceRealization
import S8S10.ProducerBindingTransport

namespace S8S10.PortOrigin.LampingCommonCut

open Lamping
open LampingProjection (encode)
open PropagatedSocket (Socket wires)
open FiniteSourceHistory (initial step)
open Source (Addr)
open ProducerBindingTransport (Key key)

structure Ports where
  pos : Branches Socket
  neg : Branches Socket
  deriving DecidableEq

private def branches (g : Net Tag) (tree : SocketCausality.Tree) : Option (Branches Socket) := do
  return ⟨← SocketCausality.socket g tree false,← SocketCausality.socket g tree true⟩

def ports (g : Net Tag) (pair : Key) : Option Ports := do
  return ⟨← branches g pair.1,← branches g pair.2⟩

def Ports.commonCut (s : Ports) (t : Term) : Option Addr := do
  let cut ← LampingSocketAccess.sourceCut t s.pos.first
  guard ([s.pos.second,s.neg.first,s.neg.second].all fun pin => LampingSocketAccess.sourceCut t pin == some cut)
  return cut

def Ports.rows (s : Ports) (t : Term) (u : Development.Marked) (i j : Bool) :=
  some ((wires (initial t) u (s.pos.get i)).filter (wires (initial t) u (s.neg.get j)).contains)

/-- Recover a single initial source beta independently from the four
    auxiliary sockets. Query its actual lexical edges after substitution. -/
def query (t : Term) (g : Net Tag) (pair : Key) : Option Bool := do
  let s ← ports g pair
  let cut ← s.commonCut t
  let u ← step (initial t) cut
  BindingChoice.select (s.rows t u)

private theorem branch {b : Bool} (found : branches g tree = some pins) : SocketCausality.socket g tree b = some (pins.get b) := by
  obtain ⟨l,one,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨r,two,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  cases b <;> assumption

private theorem cuts {s : Ports} (found : s.commonCut t = some cut) (b : Bool) :
    LampingSocketAccess.sourceCut t (s.pos.get b) = some cut ∧ LampingSocketAccess.sourceCut t (s.neg.get b) = some cut := by
  obtain ⟨at_,first,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have of_guard {test : Bool} {z : Unit} (yes : (guard (test = true) : Option Unit) = some z) : test = true := by
    cases test <;> simp_all [guard]
  have ok := of_guard pass
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,beq_iff_eq] at ok
  cases b
  · exact ⟨first,ok.2.1⟩
  · exact ⟨ok.1,ok.2.2⟩

theorem native_ports (named : key r p n = some pair) (found : ports r.initialNet pair = some s) (i : Bool) :
    PropagatedSocket.socket r p .dupPos i = some (s.pos.get i) ∧
      PropagatedSocket.socket r n .dupNeg i = some (s.neg.get i) := by
  obtain ⟨l,left,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨h,right,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨pos,neg⟩ := ProducerBindingTransport.key_iff.mp named
  exact ⟨SocketCausality.direct pos (branch left),SocketCausality.direct neg (branch right)⟩

/-- Once the sockets locate a common source beta, one reachable graph
    characterizes both choices, including failure to select either. -/
theorem graph_choices (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (named : key r p n = some pair) (found : ports r.initialNet pair = some s)
    (same : s.commonCut t = some cut) (fire : step (initial t) cut = some u) :
    ∃ g : AG.ActualNet (AG.Boundary (encode t)), ∃ schemas,
      AG.GraphTrace (AG.ActualNet.initial (encode t)) g schemas ∧
      LampingProjection.FirstExposure (encode t) (cut.map LampingProjection.direction) g schemas ∧
      (∀ i, LampingSocketAccess.cutAt r p .dupPos i = some cut ∧ LampingSocketAccess.cutAt r n .dupNeg i = some cut) ∧
      ∀ d, query t r.initialNet pair = some d ↔
        ∀ e, PreservesBinding (fun i j => ∃ v b, LampingSocketAccess.Cell g.net (.inl ()) r p n (initial t) u i j v b) e ↔ e = d := by
  obtain ⟨l,hp,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨h,hn,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨pos,neg⟩ := ProducerBindingTransport.key_iff.mp named
  have left (b : Bool) := SocketCausality.direct pos (branch (b := b) hp)
  have right (b : Bool) := SocketCausality.direct neg (branch (b := b) hn)
  obtain ⟨target,schemas,exposed,path,matching⟩ := LampingProjection.realize_first ct fire
  refine ⟨target,schemas,path,exposed,fun i => ?_,?_⟩
  · simpa [LampingSocketAccess.cutAt,RefState.source_of_steps ct pre,left,right] using cuts same i
  · have matrix : PropagatedSocket.table r (initial t) u p n = (Ports.mk l h).rows t u := by
      funext i j
      simp [PropagatedSocket.table,left,right,Ports.rows]
    have ready : LampingSocketAccess.Ready r p n := fun i => by simp [left,right]
    have chosen : query t r.initialNet pair = BindingChoice.select (PropagatedSocket.table r (initial t) u p n) := by
      simp [query,found,same,fire,matrix]
    intro d
    rw [chosen,LampingSocketAccess.select_iff target.net (.inl ()) matching]
    exact and_iff_right ready

end S8S10.PortOrigin.LampingCommonCut
