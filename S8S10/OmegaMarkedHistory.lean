import S8S10.OmegaMarkedWireCheck
import S8S10.LampingReportAudit
import S8S10.OmegaLampingProducerPorts

namespace S8S10.PortOrigin.OmegaMarkedHistory

open Source (Addr)
open Lamping
open LampingProjection (encode)
open ReferenceExamples (omega)
open LampingResidualCutReader (combined)
open OmegaLampingProducerPorts (state)
open LampingSourceTableReader (Window markings script)
open FiniteSourceHistory (initial run)
open OmegaMarkedWireCheck (use owner)

/-- Representatives of producer pairs on eager and conservative translations of Ω. -/
inductive Contact | first | second | frozen (operand : Bool) deriving DecidableEq

private def graph : Contact → RefState
  | .first => SpreadCopyOmega.encounter
  | .second => OmegaDynamicSpec.frontier true
  | .frozen _ => OmegaPrefixReplay.conservative 22

private def ids : Contact → Nat × Nat
  | .first => (10,7)
  | .second => (18,13)
  | .frozen true => (49,42)
  | .frozen false => (48,43)

private def named (s : Contact) := ProducerBindingTransport.key (graph s) (ids s).1 (ids s).2
def producer (s : Contact) := (named s).get (by cases s with
  | frozen b => cases b <;> decide +kernel
  | _ => decide +kernel)

def generation : Contact → Nat | .first => 0 | .second => 1 | .frozen _ => 2
def steps (s : Contact) : List Addr := List.replicate (generation s + 1) []
private def prior (s : Contact) := (OmegaLampingProducerPorts.history (generation s)).derivation.paths
private def net (s : Contact) := (graph s).initialNet
private def stage? (s : Contact) := LampingRebasedHistory.resume omega [] (prior s) (net s) (producer s)
private def stage (s : Contact) := (stage? s).get (by cases s with
  | frozen b => cases b <;> decide +kernel
  | _ => decide +kernel)
def image (s : Contact) := (run (initial omega) (steps s)).get (by cases s with
  | frozen b => cases b <;> decide +kernel
  | _ => decide +kernel)

/-- In a crossing the row chooses the binder and the column chooses the body use.
    The later frozen pair requires the same binder on both sides. -/
def cells (s : Contact) (i j : Bool) : Option (List (Addr × Addr)) := some (match s with
  | .frozen operand => if i = j then [(use i operand,owner i)] else []
  | _ => [(use i j,owner i)])

def fullRows (s : Contact) := markings (image s) (cells s)

/-- Two consecutive crossings have identical unmarked coordinates. Even the
    original variable and lambda addresses coincide. The copy histories grow
    from one entry to three at both ends of every wire. -/
theorem distinct_copies (i j : Bool) :
    let origins := fun (w : Development.Mark × Development.Mark) =>
      (w.1.origin,w.1.copies.length,w.2.origin,w.2.copies.length)
    (image .first).erase = omega ∧ (image .second).erase = omega ∧
    cells .first i j = cells .second i j ∧
    ((fullRows .first i j).map (List.map origins) =
      some [([.arg,.body,OmegaMarkedWireCheck.side j],1,[.arg],1)]) ∧
    ((fullRows .second i j).map (List.map origins) =
      some [([.arg,.body,OmegaMarkedWireCheck.side j],3,[.arg],3)]) := by
  cases i <;> cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem valid (s : Contact) : LampingContactAudit.Legal omega ([] ++ prior s) :=
  ⟨_,_,OmegaLampingProducerPorts.complete _,rfl⟩

private theorem source (s : Contact) : combined omega (graph s) (ids s).1 (ids s).2 (steps s) (fullRows s) := by
  left; left
  refine ⟨producer s,[],prior s,stage s,[],[],(stage s).cells (net s) (producer s),omega,false,image s,
    (Option.some_get _).symm,valid s,.producers (Option.some_get _).symm ?_,?_,?_,(Option.some_get _).symm,?_,?_⟩
  · cases s with
    | frozen b => cases b <;> decide +kernel
    | _ => decide +kernel
  · cases s with
    | frozen b => cases b <;> decide +kernel
    | _ => decide +kernel
  · cases s with
    | frozen b => cases b <;> decide +kernel
    | _ => decide +kernel
  · cases s with
    | frozen b => cases b <;> decide +kernel
    | _ => decide +kernel
  · have eq : (stage s).cells (net s) (producer s) = cells s := by
      funext i j
      cases s with
      | frozen b => cases b <;> cases i <;> cases j <;> decide +kernel
      | _ => cases i <;> cases j <;> decide +kernel
    rw [eq]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem consistent (s : Contact) :
    LampingRebasedHistory.auditHistory omega (net s) (producer s) (generation s + 2)
      (LampingReportAudit.check omega (net s) (producer s) (steps s) (cells s)) = true := by
  cases s with
  | frozen b => cases b <;> decide +kernel
  | _ => decide +kernel

private theorem at_base (s : Contact) :
    combined omega (graph s) (ids s).1 (ids s).2 ps rows ↔ ps = steps s ∧ rows = fullRows s := by
  constructor
  · apply LampingReportAudit.exact_at (pair := producer s) (z := image s) (Option.some_get _).symm _ (consistent s)
      (Option.some_get _).symm
    cases s with
    | frozen b => cases b <;> decide +kernel
    | _ => decide +kernel
  · rintro ⟨rfl,rfl⟩; exact source s

def placement : Contact → Placement | .frozen _ => allLAPP | _ => fun _ => true

private theorem reached (s : Contact) : ∃ l, Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) l
    (refInit (placement s) omega) (graph s) := by
  cases s with
  | first => exact ⟨_,SpreadCopyOmega.reached _⟩
  | second => exact (OmegaDynamicSpec.examples true).1
  | frozen _ => exact ⟨_,(OmegaPrefixReplay.conservative_trace 22).steps⟩

/-- Quantify arbitrary native prefixes and unbounded source scripts. Matching
    the two producers fixes the whole dynamic report, before either choice is tested. -/
theorem reports (s : Contact) (pre : Schedule.Steps (RefStep o) k (refInit (placement s) omega) r)
    (name : ProducerBindingTransport.key r p n = some (producer s)) :
    combined omega r p n ps rows ↔ ps = steps s ∧ rows = fullRows s := by
  obtain ⟨_,origin⟩ := reached s
  rw [← LampingResidualCutReader.same_tables origin pre ⟨_,(Option.some_get _).symm,name⟩]
  exact at_base s

def choice : Contact → Bool | .frozen _ => true | _ => false

theorem justifies (s : Contact) (pre : Schedule.Steps (RefStep o) k (refInit (placement s) omega) r)
    (name : ProducerBindingTransport.key r p n = some (producer s)) :
    SourceTableSemantics.Justifies combined omega r p n b ↔ b = choice s := by
  have picks : BindingChoice.select (fullRows s) = some (choice s) := by
    cases s with
    | frozen d => cases d <;> decide +kernel
    | _ => decide +kernel
  constructor
  · rintro ⟨_,_,view,sel⟩
    obtain ⟨_,rfl⟩ := (reports s pre name).mp view
    exact Option.some.inj (sel.symm.trans picks)
  · rintro rfl
    exact ⟨_,_,(reports s pre name).mpr ⟨rfl,rfl⟩,picks⟩

/-- Both temporal orders at generation one meet the same producer pair. -/
theorem second_orders (early : Bool) :
    let r := OmegaDynamicSpec.frontier early
    let p := if early then 18 else 20
    combined omega r p 13 ps rows ↔ ps = steps .second ∧ rows = fullRows .second := by
  obtain ⟨l,pre⟩ := (OmegaDynamicSpec.examples early).1
  exact reports .second pre (by cases early <;> decide +kernel)

private def closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]

private def scripts := (List.range 3).map fun k => (OmegaLampingProducerPorts.history k).derivation.paths

private theorem scripts_legal : ∀ ps ∈ scripts, LampingContactAudit.Legal omega ps := by
  intro ps mem
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨_,_,OmegaLampingProducerPorts.complete _,rfl⟩

private theorem realize_prefix (pre : Schedule.Steps (RefStep o) k (refInit A omega) r)
    (ok : (TraceSourceJoin.contacts [] r.past.reverse).all (LampingReportAudit.supports omega scripts) = true) :
    Schedule.Trace (SourceTableSemantics.Fires combined omega) r.past.reverse (refInit A omega) r := by
  obtain ⟨fs,path,_⟩ := pre.labels
  have eq : r.past = fs.reverse := by simpa [refInit] using FixedReference.past_of_trace path
  rw [eq,List.reverse_reverse]
  exact LampingReportAudit.accepts_trace closed scripts_legal path (by simpa [refInit,eq] using ok)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem strict_prefix (s : Contact) :
    Schedule.Trace (SourceTableSemantics.Fires combined omega) (graph s).past.reverse
      (refInit (placement s) omega) (graph s) := by
  obtain ⟨_,pre⟩ := reached s
  apply realize_prefix pre
  cases s with
  | frozen b => cases b <;> decide +kernel
  | _ => decide +kernel

set_option maxRecDepth 65536 in
theorem strict_second_order (early : Bool) :
    Schedule.Trace (SourceTableSemantics.Fires combined omega) (OmegaDynamicSpec.frontier early).past.reverse
      (refInit (placement .second) omega) (OmegaDynamicSpec.frontier early) := by
  obtain ⟨_,pre⟩ := (OmegaDynamicSpec.examples early).1
  exact realize_prefix pre (by cases early <;> decide +kernel)

/-- Each class has a live witness on a prefix accepted by the checked
    source semantics, including every earlier fan commitment. -/
theorem occurs (s : Contact) : ∃ fs r p n,
    Schedule.Trace (SourceTableSemantics.Fires (LampingMarkedWireCheck.withCheck combined) omega)
      fs (refInit (placement s) omega) r ∧
    HistoryOracle.LiveFan r p n ∧ ProducerBindingTransport.key r p n = some (producer s) ∧
    ∀ ps rows, combined omega r p n ps rows ↔ ps = steps s ∧ rows = fullRows s := by
  refine ⟨_,graph s,(ids s).1,(ids s).2,(LampingMarkedWireCheck.traces closed).mpr (strict_prefix s),?_,
    (Option.some_get _).symm,fun _ _ => at_base s⟩
  cases s with
  | frozen b => cases b <;> decide +kernel
  | _ => decide +kernel

/-- For any generation, the two producer patterns already interpreted by the
    upstream replay admit all port/owner probes on a common continuation.
    The named patterns need not exhaust the native contacts at that generation. -/
theorem generation_probes (k : Nat) :
    ∃ graph, LampingProducerPorts.Replay (OmegaLampingProducerPorts.history (k+1)) graph ∧
      ∀ path : List (LampingBindingLoss.Move (AG.Boundary (encode omega))), LampingBindingLoss.Legal graph path →
        ∃ fs : List (LampingBindingLoss.Frame (AG.Boundary (encode omega))), LampingBindingLoss.moves fs = path ∧
          LampingBindingLoss.Aligned graph (.inl ()) (LampingBindingLoss.checkpoint omega) fs ∧
          ∀ {A o l r p n}, Schedule.Steps (RefStep o) l (refInit A omega) r → OmegaLampingProducerPorts.Named r p n k →
            ∃ x y, SocketCausality.atNode r p .dupPos = some x ∧ SocketCausality.atNode r n .dupNeg = some y ∧
            ∀ i j v b bit, LampingProducerPorts.observe r p n (state k) i j v b = some bit ↔
              ∃ left right, LampingProducerPorts.positive r.initialNet (state (k+1)) x i = some left ∧
                LampingProducerPorts.negative r.initialNet (state k) (state (k+1)) y j = some right ∧
                (bit = true ↔ left.admits (state k) (state (k+1)) v b = true ∧
                  right.admits (state k) (state (k+1)) v b = true ∧
                  LampingBindingLoss.Recorded (.inl ()) [(v,b)] graph (LampingBindingLoss.checkpoint omega) fs) := by
  obtain ⟨g,replay,sites⟩ := OmegaLampingProducerPorts.at_generation k
  refine ⟨g,replay,fun path leg => ?_⟩
  obtain ⟨fs,moves,aligned,all⟩ := LampingMarkedWireCheck.replay_queries closed replay leg
  refine ⟨fs,moves,aligned,?_⟩
  intro A o l r p n pre site
  obtain ⟨x,y,px,ny,_,ports⟩ := sites pre site
  exact ⟨x,y,px,ny,fun i j v b bit => by rw [all v b]; exact ports i j v b bit⟩

end S8S10.PortOrigin.OmegaMarkedHistory
