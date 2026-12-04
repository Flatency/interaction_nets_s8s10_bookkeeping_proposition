import S8S10.CommForkSubdivision

namespace S8S10.PortOrigin.CopiedFanEdge

open SocketCausality (Tree)
open GroupedRequestOrigins (Request)
open FrozenSocketOrigins (Origin locate)
open CommResidualPorts (out)
open CommForkWalk (joins)

/-- A compiler edge, or its two negative residuals after copying the edge.
    The positive producer at the second crossing is the selected auxiliary
    of the first crossing. No binder names or source use lists are compared. -/
inductive Edge (g : Net Tag) (side : Bool) : Tree → Tree → Prop where
  | input (wire : joins g (.fork x a) .dupNeg (1+side.toNat) (.fork y b) = true) :
      Edge g side (.input (.fork x a)) (.input (.fork y b))
  | copy (old : Edge g side p c) (moving : ((locate g f).bind Origin.request).isSome = true) (i : Bool) :
      Edge g side (out f p i.toNat) (out (out f p (2+side.toNat)) c i.toNat)

/-- Parse independently obtained negative producer trees, working backwards.
    Only actions at earlier births occur here. -/
def check (g : Net Tag) (side : Bool) : Tree → Tree → Bool
  | .input (.fork x a), .input (.fork y b) => joins g (.fork x a) .dupNeg (1+side.toNat) (.fork y b)
  | .output act slot f p, .output act' slot' travel c =>
    act == actionOf .dupPos .dupNeg false && act' == actionOf .dupPos .dupNeg false &&
      slot == (slot == 1).toNat && slot' == slot &&
      travel == out f p (2+side.toNat) && ((locate g f).bind Origin.request).isSome && check g side p c
  | _, _ => false

theorem check_iff : check g side p c = true ↔ Edge g side p c := by
  constructor
  · induction p generalizing c with
    | input obj =>
      cases c with
      | input obj' =>
        cases obj <;> cases obj' <;> simp only [check,Bool.false_eq_true] <;> intro h <;> first | contradiction | exact .input h
      | output => cases obj <;> simp [check]
    | output a n f p hf hp =>
      cases c with
      | input obj => cases obj <;> simp [check]
      | output a' n' travel c =>
        simp only [check,Bool.and_eq_true_iff,beq_iff_eq]
        rintro ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,branch⟩,rfl⟩,rfl⟩,moving⟩,old⟩
        have h := Edge.copy (hp old) moving (n' == 1)
        simpa only [out,← branch] using h
  · intro h
    induction h with
    | input wire => exact wire
    | copy old moving i ih => cases i <;> simp [out,check,ih,moving]

structure Carries (g : Net Tag) (side : Bool) (p c : Tree) (r z : Request) : Prop where
  atParent : locate g p = some (.object (.splitter r))
  atChild : locate g c = some (.object (.splitter z))
  common : r.owner = z.owner
  interval : r.uses.get side = z.segment
  apart : ∀ a ∈ z.uses.first, a ∉ z.uses.second

/-- The shared dynamic owner and the lexical restriction are consequences
    of the physical input edge and the native COMM outputs at every layer. -/
theorem origin (A : Placement) (ct : t.Closed) (edge : Edge (compileRoot A t) side p c) :
    ∃ r z, Carries (compileRoot A t) side p c r z := by
  let g := compileRoot A t
  induction edge with
  | input wire =>
    obtain ⟨n,k,pn,cn,w⟩ := CommForkWalk.joins_spec wire
    have input := Readback.graphInput_compile A ct
    obtain ⟨_,r,_,_,pr,hp⟩ := FirstForkNative.request input pn
    obtain ⟨_,z,_,_,cr,hc⟩ := FirstForkNative.request input cn
    rw [CommForkSubdivision.request_recovered ct] at pr cr
    have edge := CompilerForkWire.edge_of_wire
      ((GroupedRequestMachine.rootRequest_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,pr⟩))
      ((GroupedRequestMachine.rootRequest_domain ..).mp (Option.isSome_iff_exists.mpr ⟨_,cr⟩))
      (show g.HasWire (.port n (if side then 2 else 1)) (.port k 0) by cases side <;> exact w)
    obtain ⟨owner,order⟩ := ForkChainLabels.request_edge edge pr cr
    exact ⟨r,z,hp,hc,owner,order,CommForkPartition.separate cr⟩
  | @copy p c f _ moving i ih =>
    obtain ⟨r,z,prev⟩ := ih
    obtain ⟨q,req⟩ := Option.isSome_iff_exists.mp moving
    obtain ⟨o,hf,hq⟩ := Option.bind_eq_some_iff.mp req
    have pos := CommResidualPorts.positive hf hq prev.atParent side
    exact ⟨_,_,CommResidualPorts.negative hf hq prev.atParent i,
      CommResidualPorts.negative pos rfl prev.atChild i,
      congrArg (q.through i) prev.common,prev.interval,prev.apart⟩

end S8S10.PortOrigin.CopiedFanEdge
