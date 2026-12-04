import S8S10.LampingSocketAccess
import S8S10.LampingSourceRealization
import S8S10.OpenHistoryReplay

namespace S8S10.PortOrigin.OpenLampingSockets

open Lamping
open Source (Addr openSource originalX originalU originalY outerSite innerSite innerRedex copyY)
open LastCopyEagerContact (Contact Births)
open SocketCausality (Tree)
open PropagatedSocket (Socket)
open LampingProjection (encode)
open FrontCopyFanHistory (compareRequests)

def place : Placement := fun p => p == originalX ++ [.body]
def before := FiniteSourceHistory.initial openSource
def afterBeta := (FiniteSourceHistory.step before []).get (by decide)

/-- All leaves are compiler syntax or fork splits. Internal vertices record
    earlier interactions and their output sockets. -/
def birthsWithOuter (outer : Tree) : Births :=
  let copyBody := DynamicBinderAncestry.lamOut 3 (.input (.lambda originalY)) outer
  let request := Tree.output (actionOf .lapp .dupNeg false) 3 (.input (.application innerRedex)) copyBody
  ⟨.input (.lambda originalX),request,.input (.fork originalX (innerSite true)),
    .input (.application (originalX ++ [.body]))⟩

def births : Births := birthsWithOuter (.input (.fork originalU (outerSite true)))

def pair (c : Contact) : ProducerBindingTransport.Key := (births.pos c,births.neg c)

def port (c : Contact) (i : Bool) : Socket :=
  let app := originalX ++ [.body]
  ⟨[match c with | .bodyReturn => app | .argument => app ++ [.arg]], [outerSite i]⟩

/-- Absolute addresses in the successor of the outer beta. The inner redex
    and both occurrences of its bound variable are still present. -/
def bindings (c : Contact) (i : Bool) : List PropagatedSocket.Wire :=
  let owner := copyY i ++ [.body,.fn]
  let wire (d : Branch) : PropagatedSocket.Wire := (owner ++ [.body,d],owner)
  match c with
  | .bodyReturn => [wire .fn,wire .arg]
  | .argument => [wire .arg]

private theorem seed (c : Contact) (b : Bool) :
    SocketCausality.socket (compileRoot place openSource) (pair c).1 b = some (port c b) ∧
    SocketCausality.socket (compileRoot place openSource) (pair c).2 b = some (port c b) := by
  cases c <;> cases b <;> decide +kernel

private theorem overlap (c : Contact) (i j : Bool) :
    (PropagatedSocket.wires before afterBeta (port c i)).filter
      (PropagatedSocket.wires before afterBeta (port c j)).contains =
      (if i = j then bindings c i else []) := by
  cases c <;> cases i <;> cases j <;> decide +kernel

/-- The two named contacts really occur. Physical node IDs are confined
    to these existence witnesses. -/
theorem occurs (c : Contact) : ∃ k r p n,
    Schedule.Steps (RefStep compareRequests) k (refInit place openSource) r ∧
    HistoryOracle.LiveFan r p n ∧ ProducerBindingTransport.key r p n = some (pair c) := by
  let atStep (k : Nat) := Nat.repeat (ReferenceDriver.tick compareRequests) k (refInit place openSource)
  have at_ (k : Nat) := ReferenceDriver.repeat_prefix compareRequests k (refInit place openSource)
  cases c with
  | bodyReturn =>
    obtain ⟨k,h⟩ := at_ 13
    exact ⟨k,atStep 13,44,36,h,by decide +kernel,by decide +kernel⟩
  | argument =>
    obtain ⟨k,h⟩ := at_ 14
    exact ⟨k,atStep 14,40,43,h,by decide +kernel,by decide +kernel⟩

/-- Any prefix exposing these producers has the same four source sockets. -/
theorem ports (pre : Schedule.Steps (RefStep o) k (refInit place openSource) r)
    (named : ProducerBindingTransport.key r p n = some (pair c)) (i : Bool) :
    PropagatedSocket.socket r p .dupPos i = some (port c i) ∧
    PropagatedSocket.socket r n .dupNeg i = some (port c i) := by
  obtain ⟨pos,neg⟩ := ProducerBindingTransport.key_iff.mp named
  have base : r.initialNet = compileRoot place openSource := RefState.initialNet_steps pre
  exact ⟨SocketCausality.direct pos (base ▸ (seed c i).1),
    SocketCausality.direct neg (base ▸ (seed c i).2)⟩

theorem cuts (pre : Schedule.Steps (RefStep o) k (refInit place openSource) r)
    (named : ProducerBindingTransport.key r p n = some (pair c)) (i : Bool) :
    LampingSocketAccess.cutAt r p .dupPos i = some [] ∧
    LampingSocketAccess.cutAt r n .dupNeg i = some [] := by
  have src := RefState.source_of_steps OpenPlacementResult.closed pre
  have rootCut : LampingSocketAccess.sourceCut openSource (port c i) = some [] := by
    cases c <;> cases i <;> decide
  simp [LampingSocketAccess.cutAt,src,(ports pre named i).1,(ports pre named i).2,rootCut]

variable {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
  [Lamping.Graph.FiniteNames W] (g : Lamping.Graph.Net AG.signature N B W) (root : B)

/-- Characterizes every possible variable/owner pair, including negative
    observations, from input syntax and the generating interactions alone. -/
theorem exact_wires (matchesTerm : AG.Matches g root (encode afterBeta.erase))
    (pre : Schedule.Steps (RefStep o) k (refInit place openSource) r)
    (named : ProducerBindingTransport.key r p n = some (pair c)) (i j : Bool) (v b : Addr) :
    LampingSocketAccess.Cell g root r p n before afterBeta i j v b ↔
      i = j ∧ (v,b) ∈ bindings c i := by
  rw [LampingSocketAccess.cell_iff g root matchesTerm]
  have cell : PropagatedSocket.table r before afterBeta p n i j =
      some (if i = j then bindings c i else []) := by
    simp [PropagatedSocket.table,(ports pre named i).1,(ports pre named j).2,overlap]
  rw [cell]
  by_cases eq : i = j <;> simp [eq]

/-- One graph trace from the original term suffices for both APP ports and
    every native schedule exposing them. The caller supplies no Matches or
    pairing certificate. -/
theorem from_original :
    ∃ (target : AG.ActualNet (AG.Boundary (encode openSource))) (schemas : List AG.Schema),
      LampingProjection.FirstExposure (encode openSource) [] target schemas ∧
      AG.GraphTrace (AG.ActualNet.initial (encode openSource)) target schemas ∧
      ∀ {o k r p n c}, Schedule.Steps (RefStep o) k (refInit place openSource) r →
        ProducerBindingTransport.key r p n = some (pair c) →
        (∀ i, LampingSocketAccess.cutAt r p .dupPos i = some [] ∧
          LampingSocketAccess.cutAt r n .dupNeg i = some []) ∧
        (∀ i j v b, LampingSocketAccess.Cell target.net (.inl ()) r p n before afterBeta i j v b ↔
          i = j ∧ (v,b) ∈ bindings c i) ∧
        ∀ choice, PreservesBinding (fun i j => ∃ v b,
          LampingSocketAccess.Cell target.net (.inl ()) r p n before afterBeta i j v b) choice ↔
          choice = true := by
  have turn : FiniteSourceHistory.step before [] = some afterBeta := (Option.some_get _).symm
  obtain ⟨target,schemas,site,trace,matching⟩ := LampingProjection.realize_first OpenPlacementResult.closed turn
  refine ⟨target,schemas,site,trace,?_⟩
  intro o k r p n c pre named
  have cells := exact_wires _ _ matching pre named
  refine ⟨cuts pre named,cells,?_⟩
  have occupied (i j : Bool) : (∃ v b,
      LampingSocketAccess.Cell target.net (.inl ()) r p n before afterBeta i j v b) ↔ i = j := by
    constructor
    · rintro ⟨v,b,h⟩
      exact ((cells i j v b).mp h).1
    · rintro rfl
      let b := copyY i ++ [.body,.fn]
      refine ⟨b ++ [.body,.arg],b,(cells ..).mpr ⟨rfl,?_⟩⟩
      cases c <;> simp [bindings,b]
  intro choice
  cases choice with
  | true => simp [PreservesBinding,Patch.supports_ann,occupied]
  | false =>
    constructor
    · intro h
      exact Bool.noConfusion ((occupied false true).mp ((h false true).mp (Patch.supports_comm ..)))
    · intro h; contradiction

end S8S10.PortOrigin.OpenLampingSockets
