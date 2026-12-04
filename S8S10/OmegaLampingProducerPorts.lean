import S8S10.LampingProducerPorts
import S8S10.OmegaFrozenHistory
import S8S10.DynamicBinderExamples
import S8S10.OmegaPrefixReplay

namespace S8S10.PortOrigin.OmegaLampingProducerPorts

open Lamping
open ReferenceExamples (omega)
open OmegaDynamicSource (call parents arm spread)
open LampingProducerPorts (Port positive negative binderAddress variableAddress query movingBinder event observe)
open SourceMarkWords (address? code)
open LampingProjection (encode AccessBinds)
open RepeatedSource (markAt)

abbrev state (k : Nat) := (call k).term
def leaf (i j : Bool) := arm i ++ .body :: arm j

private theorem free (k : Nat) : SourceMarkWords.Free (SourceMarkWords.words (state k)) :=
  SourceMarkWords.preserves (FiniteSourceHistory.reach_of_run (OmegaDynamicSource.source_history k))
    (SourceMarkWords.initial_free _)

private theorem owner_address (k : Nat) (i : Bool) :
    binderAddress (state (k+1)) (Lineage.inserted ((call k).fn.ports.uses.get i) (call k).arg.ports.owner)
      = some (arm i) := by
  have h := SourceMarkWords.address_of_read (free (k+1)) (OmegaDynamicSource.bound_marks k i false).2
  cases i <;> simp only [binderAddress,h] <;> rfl

private theorem leaf_address (k : Nat) (i j : Bool) :
    variableAddress (state (k+1)) (Lineage.inserted ((call k).fn.ports.uses.get i) ((call k).arg.ports.uses.get j))
      = some (leaf i j) := by
  have h := SourceMarkWords.address_of_read (free (k+1)) (OmegaDynamicSource.bound_marks k i j).1
  cases i <;> cases j <;> simp only [variableAddress,h] <;> rfl

private theorem argMark (k : Nat) (j : Bool) :
    markAt (state k) (leaf true j) = some ((call k).arg.ports.uses.get j) := by cases j <;> rfl

private theorem fnMark (k : Nat) (i : Bool) :
    markAt (state k) (leaf false i) = some ((call k).fn.ports.uses.get i) := by cases i <;> rfl

private theorem arg_address (k : Nat) (j : Bool) :
    variableAddress (state k) ((call k).arg.ports.uses.get j) = some (leaf true j) := by
  have h := SourceMarkWords.address_of_read (free k) (argMark k j)
  cases j <;> simp only [variableAddress,h] <;> rfl

theorem parents_at_leaf (k : Nat) (i j : Bool) :
    SourceEventOrigins.read (state k) (state (k+1)) (leaf i j) =
      some [leaf false i,leaf true j] := by
  unfold SourceEventOrigins.read
  rw [show markAt (state (k+1)) (leaf i j) = _ from (OmegaDynamicSource.bound_marks k i j).1]
  exact SourceMarkWords.inserted_origins (FiniteSourceHistory.reach_of_run (OmegaDynamicSource.source_history k))
    (fnMark k i) (argMark k j)

theorem crossing_ports (A : Placement) (k : Nat) (i j : Bool) :
    positive (compileRoot A omega) (state (k+1)) (spread (parents k) 2) i = some (.binder (arm i)) ∧
    negative (compileRoot A omega) (state k) (state (k+1)) (parents k).inner j =
      some (.copies (leaf true j)) := by
  have h := OmegaDynamicSource.correspondence A k
  simp [positive,negative,OmegaDynamicSource.port_front h,h.2.2,owner_address,arg_address]

private theorem comm_noFront (A : Placement) (k : Nat) (col : Bool) :
    DynamicBinderPorts.decode (compileRoot A omega)
      (DynamicBinderAncestry.commOut (2+col.toNat) (spread (parents k) 2) (parents k).inner) = none := by
  have h := OmegaDynamicSource.correspondence A k
  simp only [DynamicBinderAncestry.commOut,DynamicBinderPorts.decode,OmegaDynamicSource.port_front h,h.2.2]
  cases col <;> rfl

theorem frozen_ports (A : Placement) (k : Nat) (col arg i j : Bool) :
    let names := OmegaFrozenHistory.producers k col arg
    positive (compileRoot A omega) (state (k+1)) names.pos i = some (.variable (leaf i col)) ∧
    negative (compileRoot A omega) (state k) (state (k+1)) names.neg j = some (.variable (leaf j arg)) := by
  let c := call k
  let g := compileRoot A omega
  let f := parents k
  let app := OmegaFrozenHistory.application k
  have h := OmegaDynamicSource.correspondence A k
  have hp := OmegaDynamicSource.port_front h
  have body : DynamicBinderPorts.decode g (spread f 3) = some (.moving c.fn.ports) := by
    simp only [g,f,spread,DynamicBinderPorts.decode,h.1,h.2.1]
    rfl
  have appAt := SourceMarkWords.address_of_read (free k)
    (show markAt (state k) [.arg,.body] = some c.arg.appMark from rfl)
  change positive g (state (k+1)) (DynamicBinderAncestry.commOut (2+col.toNat) (spread f 2) f.inner) i = _ ∧
    negative g (state k) (state (k+1)) (DynamicBinderAncestry.lappOut (if arg then 2 else 3) app (spread f 3)) j = _
  have noFront := comm_noFront A k col
  have child : DynamicBinderPorts.decode g (DynamicBinderAncestry.lappOut (if arg then 2 else 3) app (spread f 3)) =
      some (.moving c.fn.ports) := by
    simp only [DynamicBinderAncestry.lappOut,DynamicBinderPorts.decode,body]
    cases arg <;> rfl
  have layouts := FrozenFanContact.auxiliary_routes col arg
  have appOrigin : FrozenFanContact.appMark g app = some c.arg.appMark := OmegaFrozenHistory.application_mark A k
  constructor
  · unfold positive
    rw [show DynamicBinderPorts.decode g (DynamicBinderAncestry.commOut (2+col.toNat) (spread f 2) f.inner) = none from noFront]
    simp only [DynamicBinderAncestry.commOut,beq_self_eq_true,guard,
      layouts.1,show DynamicBinderPorts.decode g (spread f 2) = _ from hp,
      show DynamicBinderPorts.decode g f.inner = _ from h.2.2]
    have pass := leaf_address k i col
    cases col <;> cases i <;> exact congrArg
      (fun o : Option Source.Addr => o >>= fun x => some (Port.variable x)) pass
  · unfold negative
    rw [child]
    simp only [DynamicBinderAncestry.lappOut,layouts.2,Option.bind_eq_bind,Option.bind_some]
    have pass := leaf_address k j arg
    cases arg <;> cases j <;> simp (config := { decide := true }) [appOrigin,appAt] <;> exact congrArg
        (fun o : Option Source.Addr => o >>= fun x => some (Port.variable x)) pass

theorem crossing_mover (A : Placement) (k : Nat) :
    movingBinder (compileRoot A omega) (spread (parents k) 2) = some (call k).fn.ports.owner := by
  simp [movingBinder,OmegaDynamicSource.port_front (OmegaDynamicSource.correspondence A k)]

theorem frozen_mover (A : Placement) (k : Nat) (col arg : Bool) :
    movingBinder (compileRoot A omega) (OmegaFrozenHistory.producers k col arg).pos = some (call k).fn.ports.owner := by
  change movingBinder _ (DynamicBinderAncestry.commOut (2+col.toNat) (spread (parents k) 2) (parents k).inner) = _
  unfold movingBinder
  rw [comm_noFront A k col]
  simp [DynamicBinderAncestry.commOut,(FrozenFanContact.auxiliary_routes col arg).1,
    OmegaDynamicSource.port_front (OmegaDynamicSource.correspondence A k),guard]

/-- Any successful source script for this producer has exactly the
    indicated generation. Equality of unmarked omega endpoints alone
    would accept every generation. -/
theorem event_iff (named : movingBinder g pos = some (call k).fn.ports.owner)
    (legal : FiniteSourceHistory.run (FiniteSourceHistory.initial omega) moves = some s) :
    event g s pos = some (cut,u) ↔ moves = List.replicate k [] ∧ cut = [] ∧ u = state (k+1) := by
  constructor
  · intro hit
    obtain ⟨m,name,read,fire⟩ := LampingProducerPorts.event_source hit
    cases Option.some.inj (name.symm.trans named)
    obtain ⟨path,rfl⟩ := OmegaDynamicSource.legal_suffix (k := 0) legal
    obtain ⟨rfl,rfl⟩ := OmegaDynamicSource.only_beta _ fire
    change some (code (call (0+moves.length)).fn.ports.owner) = some (code (call k).fn.ports.owner) at read
    have sizes := congrArg List.length (Option.some.inj read)
    simp only [code,List.length_append,List.length_singleton,OmegaDynamicSource.owner_length,Nat.zero_add] at sizes
    have eq := (Nat.pow_right_inj (by decide : 1 < 2)).mp sizes
    exact ⟨eq ▸ path,rfl,by simp [Nat.zero_add,eq]; rfl⟩
  · rintro ⟨eq,rfl,rfl⟩
    obtain rfl := Option.some.inj (legal.symm.trans (eq ▸ OmegaDynamicSource.source_history k))
    exact LampingProducerPorts.event_at (FiniteSourceHistory.reach_of_run legal) named (p := []) rfl
      (OmegaDynamicSource.beta _)

def Occupied (r : RefState) (p n : Nat) (s : Development.Marked) (i j : Bool) : Prop :=
  ∃ v b, LampingProducerPorts.observe r p n s i j v b = some true

private theorem now (named : movingBinder g pos = some (call k).fn.ports.owner) :
    event g (state k) pos = some ([],state (k+1)) :=
  (event_iff named (OmegaDynamicSource.source_history k)).mpr ⟨rfl,rfl,rfl⟩

theorem crossing (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaDynamicCoverage.locate r p n = some k) :
    (∀ i j, Occupied r p n (state k) i j) ∧
      ∀ d, PreservesBinding (Occupied r p n (state k)) d ↔ d = false := by
  obtain ⟨_,_,hx,hy⟩ := OmegaDynamicCoverage.locate_iff.mp hit
  have cells (i j : Bool) : Occupied r p n (state k) i j := by
    refine ⟨leaf i j,arm i,?_⟩
    obtain ⟨left,right⟩ := crossing_ports A k i j
    simp [LampingProducerPorts.observe,hx,hy,RefState.initialNet_of_steps pre,now (crossing_mover A k),query,left,right,
      Port.admits,parents_at_leaf,show Source.binderAt (state (k+1)).erase (leaf i j) = some (arm i) from
        (OmegaDynamicSource.four A k i j).2]
  refine ⟨cells,?_⟩
  intro d
  cases d <;> simp [PreservesBinding,cells,Patch.supports_ann,Patch.supports_comm]

private theorem leaf_inj {i j a b} : leaf i j = leaf a b ↔ i = a ∧ j = b := by
  cases i <;> cases j <;> cases a <;> cases b <;> decide

theorem frozen (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaFrozenHistory.coordinates r p n = some (k,col,arg)) :
    (∀ i j, Occupied r p n (state k) i j ↔ i = j ∧ col = arg) := by
  obtain ⟨hx,hy⟩ := OmegaFrozenHistory.coordinates_iff.mp hit
  intro i j
  obtain ⟨left,right⟩ := frozen_ports A k col arg i j
  simp only [Occupied,LampingProducerPorts.observe,hx,hy,RefState.initialNet_of_steps pre,now (frozen_mover A k col arg),
    Option.bind_eq_bind,Option.bind_some,query,left,right,Port.admits]
  change (∃ v b, some ((v == leaf i col && v == leaf j arg) &&
    (Source.binderAt (state (k+1)).erase v == some b)) = some true) ↔ _
  simp only [Option.some.injEq,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨_,_,⟨rfl,eq⟩,_⟩
    exact leaf_inj.mp eq
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,arm i,⟨rfl,rfl⟩,(OmegaDynamicSource.four A k i col).2⟩

theorem frozen_choice (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaFrozenHistory.coordinates r p n = some (k,col,col)) :
    ∀ d, PreservesBinding (Occupied r p n (state k)) d ↔ d = true := by
  intro d
  cases d <;> simp [PreservesBinding,frozen pre hit,Patch.supports_ann,Patch.supports_comm]

private theorem selected (total : ∀ i j, (LampingProducerPorts.table r p n s i j).isSome = true)
    (fits : PreservesBinding (Occupied r p n s) d) :
    BindingChoice.select (LampingProducerPorts.table r p n s) = some d :=
  BindingChoice.select_by_occupancy d total (fun i j => LampingProducerPorts.table_binding.trans (fits i j).symm)

theorem selected_crossing (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaDynamicCoverage.locate r p n = some k) :
    BindingChoice.select (LampingProducerPorts.table r p n (state k)) = some false := by
  obtain ⟨_,_,px,ny⟩ := OmegaDynamicCoverage.locate_iff.mp hit
  apply selected _ (((crossing pre hit).2 false).mpr rfl)
  intro i j
  obtain ⟨left,right⟩ := crossing_ports A k i j
  simp [LampingProducerPorts.table,px,ny,RefState.initialNet_of_steps pre,now (crossing_mover A k),left,right]

theorem selected_frozen (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (hit : OmegaFrozenHistory.coordinates r p n = some (k,col,col)) :
    BindingChoice.select (LampingProducerPorts.table r p n (state k)) = some true := by
  obtain ⟨px,ny⟩ := OmegaFrozenHistory.coordinates_iff.mp hit
  apply selected _ ((frozen_choice pre hit true).mpr rfl)
  intro i j
  obtain ⟨left,right⟩ := frozen_ports A k col col i j
  simp [LampingProducerPorts.table,px,ny,RefState.initialNet_of_steps pre,now (frozen_mover A k col col),left,right]

/-- If the two independently read operand slots differ, both auxiliaries
    still resolve. Their four empty intersections certify neither patch. -/
theorem different_operands (pre : Schedule.Steps (RefStep o) l (refInit A omega) r)
    (named : OmegaFrozenHistory.coordinates r p n = some (k,col,arg)) (apart : col ≠ arg) :
    (∀ i j, LampingProducerPorts.table r p n (state k) i j = some []) ∧
      BindingChoice.select (LampingProducerPorts.table r p n (state k)) = none := by
  have empty (i j) : LampingProducerPorts.table r p n (state k) i j = some [] := by
    obtain ⟨px,ny⟩ := OmegaFrozenHistory.coordinates_iff.mp named
    obtain ⟨left,right⟩ := frozen_ports A k col arg i j
    have total : (LampingProducerPorts.table r p n (state k) i j).isSome := by
      simp [LampingProducerPorts.table,px,ny,RefState.initialNet_of_steps pre,now (frozen_mover A k col arg),left,right]
    obtain ⟨ws,eq⟩ := Option.isSome_iff_exists.mp total
    cases ws with
    | nil => exact eq
    | cons x tail =>
      obtain ⟨v,b⟩ := x
      have seen := LampingProducerPorts.table_entry.mp ⟨_,eq,List.mem_cons_self⟩
      exact (apart (((frozen pre named i j).mp ⟨v,b,seen⟩).2)).elim
  refine ⟨empty,?_⟩
  rw [show LampingProducerPorts.table r p n (state k) = fun _ _ => some [] from funext fun i => funext (empty i)]
  decide

/-- On these two recognized, active contacts the endpoint table agrees
    with the public oracle for every choice of its remaining relation. -/
theorem public_answer (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) l (refInit A omega) r)
    (live : HistoryOracle.LiveFan r p n)
    (site : OmegaDynamicCoverage.locate r p n = some k ∨ ∃ col, OmegaFrozenHistory.coordinates r p n = some (k,col,col))
    (v : PublicPrefixReplay.Observers) (rest : Paired) :
    BindingChoice.select (LampingProducerPorts.table r p n (state k)) =
      some (PublicPrefixReplay.reference v rest r p n) := by
  classical
  have ct : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  suffices witnessed : ∃ d, BindingChoice.select (LampingProducerPorts.table r p n (state k)) = some d ∧
      FanBindingSearch.support r p n = some d ∧ FrontCopyFanHistory.compareRequests r p n = d by
    obtain ⟨d,answer,covered,physical⟩ := witnessed
    rw [answer,PublicPrefixReplay.at_fan v rest ct pre live]
    cases old : PublicPrefixReplay.base v r p n with
    | none => simp [SourcePrefixReplay.semantic,old,covered]
    | some b =>
      have eq := PublicPrefixReplay.sound v ct pre live (show SourcePrefixReplay.semantic _ r p n = some b by
        simp [SourcePrefixReplay.semantic,old])
      simp [SourcePrefixReplay.semantic,old,eq.symm.trans physical]
  rcases site with h | ⟨col,h⟩
  · have yes := DynamicBinderExamples.subsumes ct pre h
    exact ⟨false,selected_crossing pre h,FanBindingSearch.support_iff.mpr ⟨_,yes⟩,
      (OmegaDynamicCoverage.observed ct pre h).2.2.2⟩
  · have yes := (OmegaFrozenHistory.query_iff (moves := List.replicate k []) (bit := true) pre live h).mpr ⟨rfl,rfl,rfl⟩
    exact ⟨true,selected_frozen pre h,FanBindingSearch.support_iff.mpr ⟨_,yes⟩,
      (FanBindingSearch.agreement ct pre ⟨_,yes⟩).2⟩

private theorem rootBeta : Lambda.BetaAt (encode omega) [] (encode omega) := ⟨_,_,rfl,rfl⟩

def history : Nat → Lambda.ParallelHistory (encode omega) (encode omega)
  | 0 => .nil _
  | k+1 => (history k).append (.single (Lambda.singleContraction rootBeta))

theorem complete (k : Nat) : Lambda.CompleteDerivation (history k) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    apply Lambda.CompleteDerivation.step ih
    let root : Lambda.RedexOcc (encode omega) := ⟨[],rootBeta.redex⟩
    refine ⟨fun _ mem => List.mem_singleton.mp mem ▸ rootBeta.redex,root,List.mem_singleton_self _,?_⟩
    intro s
    have member := (Lambda.mem_redexPositions _ _).mpr s.property
    rw [show Lambda.redexPositions (encode omega) = [[]] by decide] at member
    have same : s = root := Subtype.ext (List.mem_singleton.mp member)
    exact ⟨fun _ => same ▸ Lambda.FamilyEq.refl _,fun _ => member⟩

/-- Both producer patterns locate their own source generation. Neither
    the matching lexical wires nor an ANN/COMM answer is part of the name. -/
def Named (r : RefState) (p n k : Nat) : Prop :=
  OmegaDynamicCoverage.locate r p n = some k ∨ ∃ col arg, OmegaFrozenHistory.coordinates r p n = some (k,col,arg)

private theorem named_mover (pre : Schedule.Steps (RefStep o) l (refInit A omega) r) (name : Named r p n k) :
    ∃ x y, SocketCausality.atNode r p .dupPos = some x ∧ SocketCausality.atNode r n .dupNeg = some y ∧
      movingBinder r.initialNet x = some (call k).fn.ports.owner := by
  rw [RefState.initialNet_of_steps pre]
  rcases name with crossing | ⟨col,arg,frozen⟩
  · obtain ⟨_,_,px,ny⟩ := OmegaDynamicCoverage.locate_iff.mp crossing
    exact ⟨_,_,px,ny,crossing_mover A k⟩
  · obtain ⟨px,ny⟩ := OmegaFrozenHistory.coordinates_iff.mp frozen
    exact ⟨_,_,px,ny,frozen_mover A k col arg⟩

/-- One actual Lamping replay of the indicated number of source betas
    checks all four cells for all native prefixes exposing either producer
    pattern. Every negative answer must also come from resolved auxiliaries. -/
theorem at_generation (k : Nat) :
    ∃ graph, LampingProducerPorts.Replay (history (k+1)) graph ∧
      ∀ {A o l r p n}, Schedule.Steps (RefStep o) l (refInit A omega) r → Named r p n k →
        ∃ x y, SocketCausality.atNode r p .dupPos = some x ∧ SocketCausality.atNode r n .dupNeg = some y ∧
          (∀ {moves s cut u}, FiniteSourceHistory.run (FiniteSourceHistory.initial omega) moves = some s →
            (event r.initialNet s x = some (cut,u) ↔ moves = List.replicate k [] ∧ cut = [] ∧ u = state (k+1))) ∧
          ∀ i j v b bit, LampingProducerPorts.observe r p n (state k) i j v b = some bit ↔
            ∃ left right, positive r.initialNet (state (k+1)) x i = some left ∧
              negative r.initialNet (state k) (state (k+1)) y j = some right ∧
              (bit = true ↔ left.admits (state k) (state (k+1)) v b = true ∧
                right.admits (state k) (state (k+1)) v b = true ∧ AccessBinds graph.net (.inl ()) v b) := by
  have closed : omega.Closed := by simp [omega,ReferenceExamples.dupTerm,Term.Closed,Term.Scoped]
  obtain ⟨graph,replayed,matching⟩ := LampingProducerPorts.replay ((LampingProjection.index_scoped _ 0).mpr closed)
    (complete (k+1))
  refine ⟨graph,replayed,?_⟩
  intro A o l r p n pre name
  obtain ⟨x,y,px,ny,named⟩ := named_mover pre name
  exact ⟨x,y,px,ny,fun ran => event_iff named ran,fun _ _ _ _ _ =>
    LampingProducerPorts.observe_graph (u := state (k+1)) (LampingProjection.accessBinds_iff _ _ matching) px ny (now named)⟩

theorem reachable_crossings (early : Bool) :
    let r := OmegaDynamicSpec.frontier early
    let p := if early then 18 else 20
    (∃ l, Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) l (refInit (fun _ => true) omega) r) ∧
      BindingChoice.select (LampingProducerPorts.table r p 13 (state 1)) = some false := by
  obtain ⟨⟨l,pre⟩,named⟩ := OmegaDynamicSpec.examples early
  exact ⟨⟨l,pre⟩,selected_crossing pre named⟩

theorem reachable_frozen (arg : Bool) :
    let r := OmegaPrefixReplay.conservative 22
    let p := if arg then 49 else 48
    let n := if arg then 42 else 43
    HistoryOracle.LiveFan r p n ∧
      BindingChoice.select (LampingProducerPorts.table r p n (state 2)) = some true := by
  let p := if arg then 49 else 48
  let n := if arg then 42 else 43
  have live : HistoryOracle.LiveFan (OmegaPrefixReplay.conservative 22) p n := by
    unfold HistoryOracle.LiveFan ActiveAt Net.HasWire
    cases arg <;> decide +kernel
  have named : OmegaFrozenHistory.coordinates (OmegaPrefixReplay.conservative 22) p n = some (2,arg,arg) := by
    cases arg <;> decide +kernel
  exact ⟨live,selected_frozen (OmegaPrefixReplay.conservative_trace 22).steps named⟩

end S8S10.PortOrigin.OmegaLampingProducerPorts
