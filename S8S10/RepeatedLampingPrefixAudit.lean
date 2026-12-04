import S8S10.LampingPrefixSearch
import S8S10.RepeatedAllScheduleContacts

namespace S8S10.PortOrigin.LampingContactPrefixes.Repeated

open Lamping
open Source (Addr)
open LampingPrefixObservation (stage Stage Parents Cells)
open LampingPrefixSearch (requests audit)
open LampingJoinedPorts (events)
open FiniteSourceHistory (initial)

open RepeatedSource (source innerAfter inputI siteX siteF sharedInnerCut)
open RepeatedTrace (placement)
open RepeatedAllScheduleContacts (producer)
abbrev graph := compileRoot placement source
def index (call : Bool) : Fin 6 := if call then 4 else 5
def key (call : Bool) := producer (index call)

def coords (cut : Addr) : Cells (Addr × Addr) := fun i j =>
  let binder := cut ++ [if i then Branch.arg else Branch.fn]
  some (if i = j then [(binder ++ [Branch.body],binder)] else [])

def origins (call : Bool) : Cells Parents := fun i j =>
  let word := [siteF call,siteX i,siteF call]
  let var : Development.Mark := ⟨inputI ++ [Branch.body],word⟩
  let lam : Development.Mark := ⟨inputI,word⟩
  some (if i = j then [((var,lam),(var,lam))] else [])

def needed (c : Bool) : List SourceMarkWords.Word :=
  let w := [siteF c,sharedInnerCut ++ [Branch.fn]]
  [w,w]

def checkCells (c : Bool) (pair : ProducerBindingTransport.Key) (ps : List Lambda.Path) (s : Development.Marked) :=
  match events graph s pair with
  | none => true
  | some ((p,_),_) => (stage source graph pair ps).any fun (st : Stage) =>
      (p == RepeatedLocalHistory.underLambda c || p == innerAfter c) &&
      ([false,true].all fun i => [false,true].all fun j =>
        st.cells graph pair i j == coords p i j && st.parents graph pair i j == origins c i j)

theorem owners (c : Bool) : requests graph (key c) = some (needed c) := by cases c <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate (c : Bool) : audit (needed c) (checkCells c (key c)) 7 [] (initial source) = true := by
  cases c <;> decide +kernel

end S8S10.PortOrigin.LampingContactPrefixes.Repeated
