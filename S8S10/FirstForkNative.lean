import S8S10.FirstForkCertificate

namespace S8S10.PortOrigin.FirstForkNative

open Source (Addr subtermAt)
open Compiler.CompiledForks (rootLookup)
open GroupedRequestMachine (rootRequest absoluteUses)
open FirstForkBinding (object)
open SocketCausality (resolve)
open FrozenSocketOrigins (locate)
open GroupedLambdaSockets (reports)
open GroupedSocketBirth (pair)

variable {id : Nat}

/-- Recover the same request in both decoders from an input node that
    actually resolves. Neither a list of copied marks nor a pairing is an input. -/
theorem request (input : Readback.graphInput? (graphOf g) = some t)
    (found : resolve g (.fork owner divider) = some (id,.dupNeg)) :
    ∃ d q, rootLookup (SourcePlacementRecovery.fromGraph g) t id = some d ∧ d.owner = owner ∧
      rootRequest (SourcePlacementRecovery.fromGraph g) t id = some q ∧
      locate g (.input (.fork owner divider)) = some (.object (.splitter q)) := by
  let A := SourcePlacementRecovery.fromGraph g
  have chk := found
  unfold resolve at chk
  have yes := List.find?_some chk
  have ok := beq_iff_eq.mp yes
  change (do
    let _ ← Readback.graphInput? (graphOf g)
    let d ← (Readback.graphInput? (graphOf g)).bind (fun v => rootLookup A v id)
    return SocketCausality.Object.fork d.owner (← (absoluteUses d true).head?)) = some (.fork owner divider) at ok
  rw [input] at ok
  have label : (rootLookup A t id).bind (fun d => (absoluteUses d true).head?.bind
      (fun h => some (SocketCausality.Object.fork d.owner h))) = some (.fork owner divider) := ok
  obtain ⟨d,hit,next⟩ := Option.bind_eq_some_iff.mp label
  obtain ⟨first,head,last⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨rfl,rfl⟩ := SocketCausality.Object.fork.inj (Option.some.inj last)
  have groups (i : Bool) : SocketCausality.groups g (.input (.fork d.owner first)) i = some (absoluteUses d i) := by
    change (do
      let (n,_) ← resolve g (.fork d.owner first)
      let d' ← (Readback.graphInput? (graphOf g)).bind (fun v => rootLookup A v n)
      return absoluteUses d' i) = _
    simp [found,input,hit]
  let q : GroupedRequestOrigins.Request := ⟨.source d.owner,first,⟨absoluteUses d false,absoluteUses d true⟩⟩
  refine ⟨d,q,hit,rfl,?_,?_⟩
  · change rootRequest A t id = some q
    cases ls : d.right.uses with
    | nil => simp [absoluteUses,ls] at head
    | cons v vs =>
      have eq : d.owner ++ .body :: v.1 = first := by simpa [absoluteUses,ls] using head
      simp [rootRequest,hit,ls,eq,q]
  · simp [locate,found,SubdividedSourcePorts.original,groups,q,guard]

/-- At the two named input nodes of a compiled S8S10 net, one lexical
    occurrence in the argument suffices to resolve the report of the two
    native LAM-copy outputs. The names do not assert that the outputs meet. -/
theorem compiled (A : Placement) (ct : t.Closed)
    (redex : subtermAt t cut = some (.app (.lam body) actual))
    (lam : subtermAt actual inner = some (.lam payload))
    (used : subtermAt payload inside = some (.var (inside.count .body)))
    (binder : resolve (compileRoot A t) (.lambda (object cut inner)) = some (lamId,.lam))
    (fan : resolve (compileRoot A t) (.fork (cut ++ [.fn]) divider) = some (id,.dupNeg)) :
    let k := pair (.input (.lambda (object cut inner))) (.input (.fork (cut ++ [.fn]) divider))
    (∃ w, reports GroupedSocketLamping.Graph t (compileRoot A t) k [cut] w) ∧
    (∀ w, reports GroupedSocketLamping.Graph t (compileRoot A t) k [cut] w → BindingChoice.select w = some true) := by
  obtain ⟨d,q,hit,owner,req,rhs⟩ := request (Readback.graphInput_compile A ct) fan
  have fn := (CompiledForkCells.valid_lookup hit).lambda
  rw [owner,LampingProjection.descend redex] at fn
  have eq : body = d.body := Term.lam.inj (Option.some.inj fn)
  subst body
  have lhs : locate (compileRoot A t) (.input (.lambda (object cut inner))) =
      some (.object (.node .lam (.source (object cut inner)))) := by rw [locate,binder]; rfl
  exact FirstForkCertificate.native_ann ct hit owner redex lam used lhs rhs req.symm

end S8S10.PortOrigin.FirstForkNative
