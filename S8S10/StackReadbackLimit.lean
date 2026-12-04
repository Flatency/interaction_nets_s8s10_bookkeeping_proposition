import S8S10.FanStackDepth
import S8S10.LastSplitRead
import S8S10.SharedResultCertificate

namespace S8S10.PortOrigin.StackReadbackLimit

open FanStackDepth (feasible)
open Readback (mate label view)
open Schedule (Trace MaximalRun)
open FrontCopySoundnessTest (source placement closed normalForm)
open FrontCopyFanHistory (compareRequests)

private theorem transport {g h : Net Tag} (f : Nat → Nat)
    (wire : ∀ e, mate h (renameEndpoint f e) = (mate g e).map (renameEndpoint f))
    (tag : ∀ n, label h (f n) = label g n) (depth budget e) :
    feasible h depth budget (renameEndpoint f e) = feasible g depth budget e := by
  induction depth generalizing budget e with
  | zero => rfl
  | succ d ih =>
    simp only [feasible,Readback.view_transport wire tag]
    cases view g e with
    | binder => rfl
    | application l r => simp only [Readback.View.rename,ih]
    | abstraction n => exact ih budget (.port n 2)
    | follow ep => cases ep with
      | pin => rfl
      | port n s => cases s with
        | zero => exact ih _ (.port n 0)
        | succ => rfl
    | stuck =>
      simp only [Readback.View.rename,wire]
      cases mate g e with
      | none => rfl
      | some ep => cases ep with
        | pin => rfl
        | port n s => cases s with
          | succ => rfl
          | zero => cases budget with
            | zero => rfl
            | succ b =>
              simp only [Option.map_some,renameEndpoint,tag]
              rw [show Endpoint.port (f n) 1 = renameEndpoint f (.port n 1) from rfl,
                show Endpoint.port (f n) 2 = renameEndpoint f (.port n 2) from rfl,ih,ih]

private theorem id_transport {g h : Net Tag} (w : ∀ e, mate h e = mate g e)
    (t : ∀ n, label h n = label g n) (depth : Nat) :
    feasible h depth 0 (.pin 0) = feasible g depth 0 (.pin 0) := by
  have hid : renameEndpoint id = id := by funext e; cases e <;> rfl
  exact transport id (fun e => by simpa only [hid,id_eq,Option.map_id] using w e) t depth 0 (.pin 0)

/-- The depth obstruction is a property of the bare graph, independent
    of the representative to which a decoder assigns keys. -/
def feasibleRoot (g : Graph Tag) (depth : Nat) : Bool :=
  Quot.lift (fun raw => feasible raw depth 0 (.pin 0)) (by
    intro g h p
    symm
    cases p with
    | rename f inv l _ =>
      have inj : Function.Injective f := fun _ _ eq => by simpa only [l] using congrArg inv eq
      exact transport f (Readback.mate_rename g (fun eq => inj eq))
        (Readback.label_rename g (fun eq => inj eq)) depth 0 (.pin 0)
    | order ns ws =>
      exact id_transport (fun _ => Readback.unique_perm (ws.symm.filterMap _))
        (fun _ => Readback.unique_perm (ns.symm.filterMap _)) depth
    | flip x y rest eq =>
      apply id_transport (g := g) (h := ⟨g.nodes,(y,x)::rest⟩) _ (fun _ => rfl) depth
      intro e; by_cases hx : x = e <;> by_cases hy : y = e <;> simp_all [mate]) g

def endState := (ReferenceDriver.finish? compareRequests 64 (refInit placement source)).getD (refInit placement source)

private theorem finished :
    ReferenceDriver.finish? compareRequests 64 (refInit placement source) = some endState := by
  obtain ⟨r,hr,_⟩ := SharedResultCertificate.attained
  simp [endState,hr]

attribute [local irreducible] endState

private theorem native : Trace (RefFire compareRequests) endState.past.reverse (refInit placement source) endState := by
  obtain ⟨⟨_,_,pre⟩,_⟩ := ReferenceDriver.sound finished
  obtain ⟨fs,path,_⟩ := pre.labels
  have hist := FixedReference.past_of_trace path
  simpa only [hist,refInit,List.append_nil,List.reverse_reverse] using path

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem obstruction : feasibleRoot (graphOf endState.net) 9 = false := by decide +kernel

/-- Any local policy replaying this finite native script is subject to the
    same readback limitation, independently of its record type and size.
    The richer reference observer recovers the source NF on precisely this halt. -/
theorem every_maximal (K : LocalFanPatch.Policy R)
    {out : Option (Nat × Live (LocalFanPatch.implementation K))}
    (accepted : SourcePrefixReplay.accepts (fun r p n => some (LocalFanPatch.oracle K r p n)) [] endState.past.reverse = true)
    (run : MaximalRun (RunStep (LocalFanPatch.implementation K)) (start _ placement source closed) out) :
    ∃ h, out = some (64,h) ∧
      Graph.mapLabels LocalFanPatch.eraseNode h.val = graphOf endState.net ∧
      Readback.graphRoot? (Graph.mapLabels LocalFanPatch.eraseNode h.val) = none ∧
      AmbientResultCertificate.verify endState 80 SharedResultCertificate.betaSteps = some normalForm ∧
      ∀ (raw : Net Tag), graphOf raw = Graph.mapLabels LocalFanPatch.eraseNode h.val →
        ∀ {Key : Type} [DecidableEq Key] (keys : Nat → Option Key) fuel,
          LineageRootObservation.read raw keys fuel ⟨[],fun _ => [],.pin 0⟩ = none := by
  have path := (SourcePrefixReplay.accepts_iff native).mp accepted (LocalFanPatch.oracle K)
  have halt := (ReferenceDriver.sound finished).2
  have end_ := (ref_terminal_iff (LocalFanPatch.oracle K) endState).mpr ((ref_terminal_iff _ _).mp halt)
  obtain ⟨h,done_,rep,_⟩ := LocalFanPatch.maximal K closed path end_ run
  obtain ⟨len,plain,cert⟩ := SharedResultCertificate.terminal native.steps halt
  have er : Graph.mapLabels LocalFanPatch.eraseNode h.val = graphOf endState.net :=
    (congrArg (Graph.mapLabels LocalFanPatch.eraseNode) rep).trans (congrArg graphOf (LocalFanPatch.erase_decode K endState))
  refine ⟨h,len ▸ done_,er,er ▸ plain,cert,?_⟩
  intro raw here Key _ keys fuel
  have blocked := (congrArg (fun g => feasibleRoot g 9) (here.trans er)).trans obstruction
  exact FanStackDepth.no_keyed_read blocked keys fuel

theorem accepted : SourcePrefixReplay.accepts (fun r p n => some (LocalFanPatch.oracle LastSplitDecision.policy r p n))
    [] endState.past.reverse = true := by decide +kernel

/-- The decoder may choose a representative, key type and entire key
    assignment for this output. Only its traversal discipline is fixed. -/
def FromStacks (g : Graph Tag) (v : Term) : Prop :=
  Readback.graphRoot? g = some v ∨ ∃ (raw : Net Tag), graphOf raw = g ∧
    ∃ (K : Type) (eqK : DecidableEq K) (keys : Nat → Option K) (fuel : Nat),
      @LineageRootObservation.read K eqK raw keys fuel ⟨[],fun _ => [],.pin 0⟩ = some v

theorem excludes (ordinary : Readback.graphRoot? g = none) (blocked : feasibleRoot g d = false) :
    ¬ FromStacks g v := by
  rintro (found | ⟨raw,rfl,K,eqK,keys,fuel,found⟩)
  · rw [ordinary] at found; contradiction
  · letI := eqK
    have miss := FanStackDepth.no_keyed_read (g := raw) (depth := d) blocked keys fuel
    rw [found] at miss; contradiction

/-- Any implementation meeting the public spec with this class of observers
    must admit every finite depth test at each shared, physically halted root. -/
theorem necessary {B : Implementation L M} {bare : Graph (Cell L M) → Graph Tag}
    {observe : Observer L M} {h : Live B}
    (met : MeetsSpec meaning o B I observe F obs)
    (decoder : ∀ g v, observe g v → FromStacks (bare g) v)
    (ct : t.Closed) (tr : Trace (LiveFire B) cs (start B A t ct) h)
    (halt : Schedule.Terminal (RunStep B) h) (shared : Readback.graphRoot? (bare h.val) = none) (d : Nat) :
    feasibleRoot (bare h.val) d = true := by
  obtain ⟨base,_,sim,_⟩ := met
  obtain ⟨v,hv⟩ := (completed_sound base sim ct tr halt).1
  cases hit : feasibleRoot (bare h.val) d with
  | true => rfl
  | false => exact False.elim (excludes shared hit (decoder _ _ hv))

theorem no_stack_scheme (K : LocalFanPatch.Policy R)
    (ok : SourcePrefixReplay.accepts (fun r p n => some (LocalFanPatch.oracle K r p n)) [] endState.past.reverse = true)
    {observe : Observer (Option R) Empty}
    (decoder : ∀ g v, observe g v → FromStacks (Graph.mapLabels LocalFanPatch.eraseNode g) v) :
    ¬ MeetsSpec meaning o (LocalFanPatch.implementation K) I observe F obs := by
  intro met
  have path := (SourcePrefixReplay.accepts_iff native).mp ok (LocalFanPatch.oracle K)
  have ht := (ReferenceDriver.sound finished).2
  have stop := (ref_terminal_iff (LocalFanPatch.oracle K) _).mpr ((ref_terminal_iff _ _).mp ht)
  obtain ⟨h,rep,tr,halt⟩ := LocalFanPatch.physical_halt K closed path stop
  have er := (congrArg (Graph.mapLabels LocalFanPatch.eraseNode) rep).trans (congrArg graphOf (LocalFanPatch.erase_decode K endState))
  have bare := (SharedResultCertificate.terminal native.steps ht).2.1
  have pass := necessary met decoder closed tr halt (er ▸ bare) 9
  rw [er,obstruction] at pass
  contradiction

theorem compact_from_stacks (g : Graph (LocalFanPatch.Node LastSplitDecision.Request)) (v : Term)
    (seen : LastSplitRead.observes g v) : FromStacks (Graph.mapLabels LocalFanPatch.eraseNode g) v := by
  induction g using Quot.ind with
  | _ raw =>
    let net := raw.mapLabels LastSplitRead.node
    have forget (x : LocalFanPatch.Node LastSplitDecision.Request) :
        GroupedRequestMachine.eraseTag (LastSplitRead.node x) = LocalFanPatch.eraseNode x := by
      cases x with | core => rfl | manager _ m => exact nomatch m
    have er : GroupedRequestMachine.erase net = raw.mapLabels LocalFanPatch.eraseNode := by
      simp [net,GroupedRequestMachine.erase,Net.mapLabels,List.map_map,Function.comp_def,forget]
    change FromStacks (graphOf (raw.mapLabels LocalFanPatch.eraseNode)) v
    rw [← er]
    change RetainedRoot.atRoot (graphOf (GroupedRequestMachine.erase net)) _ v at seen
    cases ordinary : Readback.graphRoot? (graphOf (GroupedRequestMachine.erase net)) with
    | some w =>
      exact Or.inl (ordinary.trans (congrArg some (by simpa [RetainedRoot.atRoot,ordinary] using seen)))
    | none =>
      obtain ⟨fuel,hit⟩ : GroupedKeyedObservation.Reads (graphOf net) v := by
        simpa only [RetainedRoot.atRoot,ordinary] using seen
      exact Or.inr ⟨_,rfl,GroupedStackOrder.Key,inferInstance,GroupedStackOrder.keyAt net,fuel,
        (RootRequestAgreement.read_eq net _ id Function.injective_id (fun _ _ => by simp)
          fuel [] _ _ (.pin 0) (fun _ => rfl)).trans (GroupedKeyedObservation.raw_of_some hit)⟩

/-- The empty-stack reader of the compact machine cannot meet the public
    spec for any interpretation or cost allowance. Its candidate pair
    choices agree throughout this input's 64-step witness. -/
theorem not_meets (meaning : Paired) (o : Oracle)
    (I : Interpretation (Option LastSplitDecision.Request) Empty) (F : Cost.Bound) (obs : ReferenceObservation) :
    ¬ MeetsSpec meaning o (LocalFanPatch.implementation LastSplitDecision.policy) I LastSplitRead.observes F obs :=
  no_stack_scheme LastSplitDecision.policy accepted compact_from_stacks

end S8S10.PortOrigin.StackReadbackLimit
