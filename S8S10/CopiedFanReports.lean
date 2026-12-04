import S8S10.CopiedFanEdge

namespace S8S10.PortOrigin.CopiedFanReports

open SocketCausality (Tree)
open FrozenSocketOrigins (Origin locate)
open ProducerBindingTransport (Key)
open CommResidualPorts (out candidates cell)
open GroupedRequestOrigins (Request)
open CommForkReport (table)
open Development (Mark Marked)
open Source (Addr)
open SourceReportSchedules (Reports reader)

def site (g : Net Tag) (k : Key) : Option (Key × Bool) := do
  let .output act slot f p := k.1 | none
  let side := slot == 3
  guard (act == actionOf .dupPos .dupNeg false && slot == 2+side.toNat &&
    ((locate g f).bind Origin.request).isSome && CopiedFanEdge.check g side p k.2)
  return ((f,p),side)

def groups (g : Net Tag) (n : Tree) : Option (Branches (List Addr)) := do
  let .object (.splitter q) ← locate g n | none
  return q.uses

def restrict (groups : Branches (List Addr)) (side : Bool) (w : FanJointWitness.Cells) :
    FanJointWitness.Cells := fun i j =>
  (w i side).map fun xs => xs.filter fun pair => (groups.get j).contains pair.1.origin

theorem parsed (hit : site g k = some (par,side)) :
    k.1 = out par.1 par.2 (2+side.toNat) ∧
    (∃ o q, locate g par.1 = some o ∧ o.request = some q) ∧ CopiedFanEdge.Edge g side par.2 k.2 := by
  obtain ⟨pos,n⟩ := k
  cases pos with
  | input obj => cases hit
  | output act slot f p =>
    dsimp only [site] at hit
    obtain ⟨_,guards,yes⟩ := Option.bind_eq_some_iff.mp hit
    cases Option.some.inj yes
    unfold guard at guards
    split at guards
    next h =>
      simp only [Bool.and_eq_true_iff] at h
      obtain ⟨⟨⟨act_,birth⟩,mov⟩,edge⟩ := h
      obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp mov
      obtain ⟨o,hf,req⟩ := Option.bind_eq_some_iff.mp hq
      exact ⟨by apply Tree.output.injEq .. |>.mpr; exact ⟨beq_iff_eq.mp act_,beq_iff_eq.mp birth,rfl,rfl⟩,
        ⟨o,q,hf,req⟩,CopiedFanEdge.check_iff.mp edge⟩
    next => contradiction

/-- Independently evaluate both candidate lists on physical producers.
    The conclusion holds before asking which candidates survive in a
    particular marked source snapshot. -/
theorem candidates_eq (A : Placement) (ct : t.Closed) (hit : site (compileRoot A t) k = some (par,side)) :
    let g := compileRoot A t
    ∃ arms, groups g k.2 = some arms ∧
      (∀ x ∈ arms.first, x ∉ arms.second) ∧
      candidates g k.1 k.2 = restrict arms side (candidates g par.1 par.2) := by
  obtain ⟨pos,⟨o,q,front,moving⟩,edge⟩ := parsed hit
  obtain ⟨r,z,h⟩ := CopiedFanEdge.origin A ct edge
  have born := CommResidualPorts.positive front moving h.atParent side
  rw [← pos] at born
  refine ⟨z.uses,by simp [groups,h.atChild],h.apart,?_⟩
  funext i j
  have atInput {p n : Tree} {o : Origin} {q r : Request}
      (hp : locate (compileRoot A t) p = some o) (hq : o.request = some q)
      (hn : locate (compileRoot A t) n = some (.object (.splitter r))) (a b : Bool) :
      candidates (compileRoot A t) p n a b = some (cell q r a b) := by simp [candidates,hp,hq,hn]
  change candidates _ _ _ i j = ((candidates _ _ _ i side).map _)
  rw [atInput born rfl h.atChild,atInput front moving h.atParent,Option.map_some]
  apply congrArg some
  simp only [cell,h.common,h.interval,Request.segment]
  exact (CommForkPartition.split _ _ h.apart j).symm

/-- A successful decoding yields the child's actual source-read table at
    *any* snapshot. Both reads test the variable's binder independently.
    If a snapshot supplies no live bindings, no decision follows. -/
theorem source (A : Placement) (ct : t.Closed) (hit : site (compileRoot A t) k = some (par,side)) :
    let g := compileRoot A t
    ∃ arms, groups g k.2 = some arms ∧
      ∀ s, table g k s = restrict arms side (table g par s) := by
  let g := compileRoot A t
  obtain ⟨arms,found,_,eq⟩ := candidates_eq A ct hit
  refine ⟨arms,found,fun s => ?_⟩
  funext i j
  have cand := congrFun (congrFun eq i) j
  unfold table CommResidualPorts.read
  rw [cand]
  unfold restrict
  dsimp only
  cases h : candidates (compileRoot A t) par.1 par.2 i side with
  | none => rfl
  | some ws => simp [List.filter_filter,Bool.and_comm]

abbrev Windows := Term → Net Tag → Key → Bool → List Addr → Marked → Prop

/-- Window selection is the same source-side obligation in both reports. -/
def atWindow (W : Windows) (side : Bool) : Reports := fun t g k xs w =>
  ∃ s, W t g k side xs s ∧ w = table g k s

def direct (W : Windows) : Reports := fun t g k xs w =>
  ∃ par side s, site g k = some (par,side) ∧ W t g par side xs s ∧ w = table g k s

def inherited (R : Bool → Reports) : Reports := fun t g k xs w =>
  ∃ par side arms v, site g k = some (par,side) ∧ groups g k.2 = some arms ∧
    R side t g par xs v ∧ w = restrict arms side v

theorem compiled_iff (W : Windows) (A : Placement) (ct : t.Closed) :
    direct W t (compileRoot A t) k xs w ↔ inherited (atWindow W) t (compileRoot A t) k xs w := by
  constructor
  · rintro ⟨par,side,s,hit,win,rfl⟩
    obtain ⟨arms,found,eq⟩ := source A ct hit
    exact ⟨par,side,arms,_,hit,found,⟨s,win,rfl⟩,eq s⟩
  · rintro ⟨par,side,arms,_,hit,found,⟨s,win,rfl⟩,rfl⟩
    obtain ⟨b,f,eq⟩ := source A ct hit
    obtain rfl := Option.some.inj (found.symm.trans f)
    exact ⟨par,side,s,hit,win,(eq s).symm⟩

end S8S10.PortOrigin.CopiedFanReports
