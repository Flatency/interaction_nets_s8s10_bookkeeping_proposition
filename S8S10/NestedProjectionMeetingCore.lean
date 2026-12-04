import S8S10.SourceCoverageTrace

namespace S8S10.PortOrigin.NestedProjectionMeeting

open Schedule (Steps Trace)
open Source (Addr)
open FrontCopyFanHistory (compareRequests)

def eager : Placement := fun _ => true
def projection : Term := .lam (.lam (.var 1))
def source : Term := .app (.lam (.app (.var 0) (.var 0))) projection
def initial := refInit eager source

theorem closed : source.Closed := by simp [source,projection,Term.Closed,Term.Scoped]

def marks (outer inner : Bool) : Placement := fun path => if path.isEmpty then outer else inner

theorem canonical (A : Placement) : refInit A source = refInit (marks (A []) (A [.fn,.body])) source := by
  have ok : SourcePlacementRecovery.Agrees A (marks (A []) (A [.fn,.body])) [] source :=
    ⟨rfl,⟨rfl,trivial,trivial⟩,trivial⟩
  simp only [refInit,compileRoot,rootFragment,SourcePlacementRecovery.emit_eq _ _ _ _ ok]

def exposure : List PortOrigin.Trace.Move :=
  [⟨2,1,.lam,.app⟩,⟨5,4,.lam,.dupNeg⟩,⟨8,3,.lam,.app⟩,⟨6,11,.lam,.dupNeg⟩,
   ⟨12,0,.lam,.nfrcNeg⟩]

def encounter := PortOrigin.Trace.runScript initial exposure

theorem reached (o : Oracle) : Steps (RefStep o) 5 initial encounter :=
  PortOrigin.Trace.script_reachable o initial exposure (by decide +kernel)

def input (r : RefState) : Lineage.Input := ⟨source,.port 0 0,r.initialNet,[]⟩
def use (b : Bool) : Addr := [.fn,.body,if b then .arg else .fn]
def port (binder : Bool) (b : Bool) : Lineage.Port :=
  ⟨⟨if binder then [.arg] else [.arg,.body],[]⟩,if binder then .binder else .body,⟨use b,[]⟩⟩

def wire (b : Bool) : SourceWindowBinding.Wire := ⟨⟨[.arg],[use b]⟩,[.body,.body],[]⟩

/-- Select both copies from the result of the actual root beta. The paths
    name the operands of the contractum; the read resolves their de Bruijn
    indices and checks the producer at each native auxiliary socket. -/
def refs : List ReferenceWindows.WindowAt := [⟨0,[.fn]⟩,⟨0,[.arg]⟩]

def table (moves : List Addr) (r : RefState) (p n : Nat) (i j : Bool) := do
  let pos ← Lineage.atPort (input r) ⟨r⟩ p i
  let neg ← Lineage.atPort (input r) ⟨r⟩ n j
  ReferenceWindows.readGroups r moves refs [pos] [neg]

def portsMatch (r : RefState) (p n : Nat) :=
  [false,true].all fun b => Lineage.atPort (input r) ⟨r⟩ p b == some (port true b) &&
    Lineage.atPort (input r) ⟨r⟩ n b == some (port false b)

def inspect (r : RefState) (m : PortOrigin.Trace.Move) : Bool :=
  !(m.a == .dupPos && m.b == .dupNeg) || (portsMatch r m.i m.j && compareRequests r m.i m.j)

def fire (r : RefState) (m : PortOrigin.Trace.Move) : RefState :=
  ⟨contract nativeSignature r.net m.i m.j m.a m.b ((nativeRhs true m.a m.b).getD default),
    frameOf (fun _ _ _ => true) r m.i m.j m.a m.b :: r.past⟩

def audit : Nat → RefState → Bool
  | 0,r => (First.moves r.net).isEmpty
  | k+1,r => (First.moves r.net).all fun m => inspect r m && audit k (fire r m)

/-- Reassemble the original bounded audit after checking its complete move list.
The move-list equality rules out omitted active pairs; each inspected edge and
all depth-k child audits are checked independently. -/
theorem audit_of_moves (ms : List PortOrigin.Trace.Move)
    (hm : First.moves r.net = ms)
    (hi : ms.all (inspect r) = true)
    (ha : ms.all (fun m => audit k (fire r m)) = true) : audit (k+1) r = true := by
  simp only [audit, hm, List.all_eq_true, Bool.and_eq_true_iff] at *
  exact fun m h => ⟨hi m h, ha m h⟩

end S8S10.PortOrigin.NestedProjectionMeeting
