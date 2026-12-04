import S8S10.GroupedThreeUseRuns
import S8S10.GroupedCopyHistory
import S8S10.WindowMeetingExamples
import S8S10.RepeatedFullRuns

namespace S8S10.PortOrigin.GroupedRegression

open GroupedRequestMachine (Node Record machine init erase)
open GroupedRequestOrigins (History Request Label)
open GroupedThreeUseRuns (replay fireAt)
open RepeatedInterleavings (PrefixOrder orders pos neg script)

def repeatedStart := init RepeatedTrace.placement RepeatedSource.source

def label (g : Net Node) (id : Nat) : Record := do
  let .core _ record ← g.nodes.lookup id | none
  record

def atPort (g : Net Node) (id : Nat) (branch : Bool) :=
  Label.ports (label g id) branch

def request (g : Net Node) (id : Nat) := (label g id).bind Label.request

def callOwner (call : Bool) : History :=
  .copy (.source [.fn]) [RepeatedSource.siteF call] (.source (RepeatedSource.sharedInnerCut ++ [.fn]))

def repeatedRequest (call : Bool) : Request :=
  ⟨callOwner call,RepeatedSource.siteX true,⟨[RepeatedSource.siteX false],[RepeatedSource.siteX true]⟩⟩

def simple (c : Charge) (d : Bool) : Bool := c == ⟨some (actionOf .dupPos .dupNeg d),0⟩

private def meets (order : PrefixOrder) (w : List Bool) (g : Net Node) (call : Bool) : Bool :=
  let p := pos order w call
  let n := neg order w call
  (request g p == some (repeatedRequest call)) && (request g n == some (repeatedRequest call)) &&
    [false,true].all (fun j => atPort g p j == some [RepeatedMeetings.expected .binder call j] &&
      atPort g n j == some [RepeatedMeetings.expected .body call j]) &&
    (fireAt g p n).any (fun (c,_) => simple c true)

private def earlier (cs : List Charge) :=
  cs.filterMap fun c => c.commit.bind Action.pairing

def checks (order : PrefixOrder) (w : List Bool) : Bool :=
  match replay repeatedStart (script order w) with
  | none => false
  | some (cs,g) => earlier cs == [true,false,true,true] &&
      [false,true].all (meets order w g)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certificate (order : PrefixOrder) : orders.all (checks order) = true := by
  obtain ⟨calls,copies⟩ := order
  cases calls <;> cases copies <;> decide +kernel


def Fires (g : Net Node) (p n : Nat) (bit : Bool) : Prop :=
  ∃ h, fireAt g p n = some (⟨some (actionOf .dupPos .dupNeg bit),0⟩,h) ∧
    Fire machine (graphOf g) ⟨some (actionOf .dupPos .dupNeg bit),0⟩ (graphOf h)

private theorem fires_of_check (checked : (fireAt g p n).any (fun (c,_) => simple c bit) = true) :
    Fires g p n bit := by
  obtain ⟨⟨c,u⟩,fired,ok⟩ := (Option.any_eq_true _ _).mp checked
  have charge : c = ⟨some (actionOf .dupPos .dupNeg bit),0⟩ := beq_iff_eq.mp ok
  have one : replay g [(p,n)] = some ([c],u) := by simp [replay,fired]
  obtain ⟨trace,_⟩ := GroupedThreeUseRuns.replay_trace one
  cases trace with
  | cons edge tail =>
    cases tail
    exact ⟨_,charge ▸ fired,charge ▸ edge.physical⟩

def reading (t : Term) (saved : Option (List Development.Marked)) (g : Net Node) (p n : Nat) (i j : Bool) := do
  SourceWindowBinding.readGroups t (← saved) (← atPort g p i) (← atPort g n j)

theorem dynamic_owners (call : Bool) :
    (repeatedRequest call).cut = (repeatedRequest (!call)).cut ∧
    (repeatedRequest call).owner ≠ (repeatedRequest (!call)).owner ∧
    (callOwner call).marks = [⟨RepeatedSource.sharedInnerCut ++ [.fn],[RepeatedSource.siteF call]⟩] := by
  cases call <;> decide

structure CallsAt (order : PrefixOrder) (w : List Bool) (g : Net Node) : Prop where
  requests : ∀ call, request g (pos order w call) = some (repeatedRequest call) ∧
    request g (neg order w call) = some (repeatedRequest call)
  ports : ∀ call j, atPort g (pos order w call) j = some [RepeatedMeetings.expected .binder call j] ∧
    atPort g (neg order w call) j = some [RepeatedMeetings.expected .body call j]
  fires : ∀ call, Fires g (pos order w call) (neg order w call) true

/-- Compare both parent labels inside the executed physical state. Replacing one
    by its sibling's label keeps the static cut and changes the candidate decision. -/
theorem CallsAt.cross_call (h : CallsAt order w g) (call : Bool) :
    GroupedRequestOrigins.decision .dupPos .dupNeg (label g (pos order w call))
      (label g (neg order w (!call))) = some false := by
  obtain ⟨lp,_⟩ := h.requests call
  obtain ⟨_,ln⟩ := h.requests (!call)
  change (label g _).bind Label.request = _ at lp ln
  simp [GroupedRequestOrigins.decision,lp,ln,(dynamic_owners call).2.1]

/-- The same physical endpoints answer arbitrary legal exposing source
    histories, including when the source observation belongs to the sibling call. -/
theorem CallsAt.read (h : CallsAt order w g) (seen : RepeatedHistoryMeeting.Seen moves call part)
    (pc nc i j : Bool) :
    reading RepeatedSource.source (some [part]) g (pos order w pc) (neg order w nc) i j =
      some (if call == pc && call == nc && i == j then [WindowMeetingExamples.repeatedWire call i] else []) := by
  simpa [reading,(h.ports pc i).1,(h.ports nc j).2,SourceWindowBinding.readGroups_singleton] using
    WindowMeetingExamples.repeated_read_calls seen pc nc i j

private theorem checked_run (ok : checks order w = true) :
    ∃ cs g, replay repeatedStart (script order w) = some (cs,g) ∧
      Schedule.Trace (Fire machine) cs (graphOf repeatedStart) (graphOf g) ∧
      earlier cs = [true,false,true,true] ∧ CallsAt order w g := by
  cases h : replay repeatedStart (script order w) with
  | none => simp [checks,h] at ok
  | some run =>
    obtain ⟨cs,g⟩ := run
    simp only [checks,h,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
    have mem (b : Bool) : b ∈ [false,true] := by cases b <;> decide
    have calls (i : Bool) := ok.2 i (mem i)
    simp only [meets,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at calls
    exact ⟨cs,g,rfl,GroupedThreeUseRuns.trace_physical (GroupedThreeUseRuns.replay_trace h).1,ok.1,
      fun i => (calls i).1.1, fun i j => (calls i).1.2 j (mem j), fun i => fires_of_check (calls i).2⟩

/-- Four physical prefix orders times twenty legal interleavings. The labels,
    four earlier choices, and the two final choices all come from the grouped
    local machine executing the supplied addresses. -/
theorem repeated_runs (order : PrefixOrder) (w : List Bool) (len : w.length = 6) (right : w.count true = 3) :
    ∃ cs g, replay repeatedStart (script order w) = some (cs,g) ∧
      Schedule.Trace (Fire machine) cs (graphOf repeatedStart) (graphOf g) ∧
      earlier cs = [true,false,true,true] ∧ CallsAt order w g :=
  checked_run (List.all_eq_true.mp (certificate order) w ((RepeatedInterleavings.mem_orders w).mpr ⟨len,right⟩))

/-- Endpoint used only after a successful physical replay is certified. -/
private def finish (start : Net Node) (sites : List (Nat × Nat)) :=
  ((replay start sites).map Prod.snd).getD start

private theorem finish_run {start : Net Node} {sites : List (Nat × Nat)} (h : (replay start sites).isSome = true) :
    ∃ cs, replay start sites = some (cs,finish start sites) ∧
      Schedule.Trace (Fire machine) cs (graphOf start) (graphOf (finish start sites)) := by
  obtain ⟨⟨cs,g⟩,hit⟩ := Option.isSome_iff_exists.mp h
  simp only [finish,hit,Option.map_some,Option.getD_some]
  exact ⟨cs,rfl,GroupedThreeUseRuns.trace_physical (GroupedThreeUseRuns.replay_trace hit).1⟩

def binderSites (order : PrefixOrder) := (RepeatedInterleavings.prefixMoves order).take 9
def binderPos (order : PrefixOrder) : Nat := if order.copyActualFirst then 32 else 28
def binderState (order : PrefixOrder) := finish repeatedStart (binderSites order)

/-- Read the source use with its binder's call history from one request branch. -/
def useMarks (g : Net Node) (id : Nat) (b : Bool) : Option (List Development.Mark) := do
  let q ← request g id
  return q.owner.marks.flatMap fun o => (q.uses.get b).map fun u => ⟨u,o.copies⟩

private def binderCheck (o : PrefixOrder) :=
  let g := binderState o
  (replay repeatedStart (binderSites o)).isSome &&
    [false,true].all (fun b => useMarks g (binderPos o) b == some [RepeatedBinderHistory.positive b] &&
      useMarks g 15 b == some [RepeatedBinderHistory.negative b]) &&
    (fireAt g (binderPos o) 15).any (fun (c,_) => simple c false)

set_option maxRecDepth 30000 in
private theorem binder_checked (order : PrefixOrder) : binderCheck order = true := by
  obtain ⟨a,b⟩ := order
  cases a <;> cases b <;> decide +kernel

def binderReading (moves : List Source.Addr) (g : Net Node) (p n : Nat) (i j : Bool) := do
  let [u] ← useMarks g p i | none
  let [v] ← useMarks g n j | none
  RepeatedBinderHistory.wires moves u v

theorem repeated_comm (o : PrefixOrder) (seen : RepeatedBinderHistory.Exposes moves) :
    (∃ cs, replay repeatedStart (binderSites o) = some (cs,binderState o) ∧
      Schedule.Trace (Fire machine) cs (graphOf repeatedStart) (graphOf (binderState o))) ∧
    Fires (binderState o) (binderPos o) 15 false ∧
    ∀ i j, binderReading moves (binderState o) (binderPos o) 15 i j =
      some [RepeatedBinderHistory.expected i j] := by
  have ok := binder_checked o
  simp only [binderCheck,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  have mem (b : Bool) : b ∈ [false,true] := by cases b <;> decide
  exact ⟨finish_run ok.1.1,fires_of_check ok.2,fun i j => by
    simpa [binderReading,(ok.1.2 i (mem i)).1,(ok.1.2 j (mem j)).2] using
      RepeatedBinderHistory.source_wires seen i j⟩

def openStart := init Source.openPlace Source.openSource

def openSites (reversed : Bool) : List (Nat × Nat) :=
  [(1,0),(2,14),(9,8)] ++ (if reversed then [(12,11),(7,6)] else [(7,6),(12,11)])

def openState (rev : Bool) := finish openStart (openSites rev)
def openPos (rev : Bool) : Nat := if rev then 22 else 18
def openNeg (rev : Bool) : Nat := if rev then 19 else 23

private def openCheck (rev : Bool) :=
  let g := openState rev
  (replay openStart (openSites rev)).isSome &&
    [false,true].all (fun b => atPort g (openPos rev) b == some [OpenFrontPorts.positive b] &&
      atPort g (openNeg rev) b == some [OpenFrontPorts.negative b]) &&
    (fireAt g (openPos rev) (openNeg rev)).any (fun (c,_) => simple c false)

set_option maxRecDepth 30000 in
private theorem open_checked (rev : Bool) : openCheck rev = true := by cases rev <;> decide +kernel

/-- Both orders of the last two independent λ copies expose an actual COMM
    with the same four lexical wires, for every exposing finite source history. -/
theorem open_comm (rev : Bool) (seen : OpenLocalHistory.Exposes moves) :
    (∃ cs, replay openStart (openSites rev) = some (cs,openState rev) ∧
      Schedule.Trace (Fire machine) cs (graphOf openStart) (graphOf (openState rev))) ∧
    Fires (openState rev) (openPos rev) (openNeg rev) false ∧
    ∀ i j, reading Source.openSource (WindowMeetingExamples.openWindows moves)
      (openState rev) (openPos rev) (openNeg rev) i j = some [WindowMeetingExamples.openWire i j] := by
  have ok := open_checked rev
  simp only [openCheck,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  have mem (b : Bool) : b ∈ [false,true] := by cases b <;> decide
  refine ⟨finish_run ok.1.1,fires_of_check ok.2,?_⟩
  intro i j
  have wire := WindowMeetingExamples.open_read seen i j
  cases h : WindowMeetingExamples.openWindows moves with
  | none => simp [h,SourceWindowBinding.read] at wire
  | some ws =>
    simpa [reading,h,(ok.1.2 i (mem i)).1,(ok.1.2 j (mem j)).2,
      SourceWindowBinding.readGroups_singleton] using wire

end S8S10.PortOrigin.GroupedRegression
