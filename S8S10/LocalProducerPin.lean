import S8S10.RepeatedLocalFanKey

namespace S8S10.PortOrigin.LocalProducerPin

open SocketCausality (Tree atNode extract)
open RepeatedNewbornPin (outputUse)

/-- A fixed entry of the native RHS. -/
def pin (a : Action) (slot : Nat) : Option Bool :=
  if a = actionOf .dupPos .dupNeg false then
    if slot = 2 then some false else if slot = 3 then some true else none
  else none

abbrev Labels (α : Type) := Nat → Tag → α

/-- Surviving records stay in place and each new node receives the
    constant associated with its action and RHS slot. -/
def plain (fs : List Frame) : Labels (Option Bool) :=
  match fs with
  | [] => fun _ _ => none
  | f :: fs => fun id tag =>
    if id < f.before.nextId then
      if id = f.positiveId ∨ id = f.negativeId then none else plain fs id tag
    else pin f.action (id - f.before.nextId)

theorem named {id : Nat} (h : extract g fs id tag = some t) : plain fs id tag = outputUse t := by
  induction fs generalizing id tag t with
  | nil =>
    obtain ⟨_,rfl,_⟩ := SocketCausality.base_input h
    rfl
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · obtain ⟨keep,earlier⟩ := SocketCausality.old_input old h
      simpa [plain,old,keep] using ih earlier
    · obtain ⟨_,_,_,_,_,_,_,rfl⟩ := SocketCausality.born old h
      simp [plain,old,pin,outputUse]

/-- Unnamed, named without a COMM pin, or named with a left/right pin.
    Partial source-producer lookup can fail on an unnameable parent. -/
abbrev Stamp := Option (Option Bool)

def seed (g : Net Tag) : Labels Stamp := fun i tag =>
  if (extract g [] i tag).isSome then some none else none

def write (a : Action) (rhs : Net Tag) (pos neg : Stamp) (slot : Nat) (tag : Tag) : Stamp :=
  if rhs.nodes.lookup slot == some tag && pos.isSome && neg.isSome then some (pin a slot) else none

def rhsOf (a : Action) := nativeRhs (a.pairing.getD false) a.positive a.negative

def advance (labels : Labels Stamp) (f : Frame) : Labels Stamp := fun i tag =>
  if i < f.before.nextId then
    if i = f.positiveId ∨ i = f.negativeId then none else labels i tag
  else (rhsOf f.action).bind fun rhs =>
    write f.action rhs (labels f.positiveId f.action.positive) (labels f.negativeId f.action.negative)
      (i - f.before.nextId) tag

def replay (base : Labels Stamp) : List Frame → Labels Stamp
  | [] => base
  | f :: fs => advance (replay base fs) f

theorem exact_stamp (g : Net Tag) (fs : List Frame) (id : Nat) (tag : Tag) :
    replay (seed g) fs id tag = (extract g fs id tag).map outputUse := by
  induction fs generalizing id tag with
  | nil =>
    cases h : extract g [] id tag with
    | none => simp [replay,seed,h]
    | some tree =>
      obtain ⟨_,rfl,_⟩ := SocketCausality.base_input h
      simp [replay,seed,h,outputUse]
  | cons f fs ih =>
    by_cases old : id < f.before.nextId
    · by_cases kept : id ≠ f.positiveId ∧ id ≠ f.negativeId
      · simpa [replay,advance,extract,old,kept,guard] using ih id tag
      · rcases Classical.not_and_iff_not_or_not.mp kept with h | h <;>
          simp_all [replay,advance,extract,guard,failure]
    · simp only [replay,advance,if_neg old,ih,extract]
      change ((rhsOf f.action).bind _) = (((rhsOf f.action).bind _).map outputUse)
      cases hr : rhsOf f.action with
      | none => rfl
      | some rhs =>
        by_cases found : rhs.nodes.lookup (id-f.before.nextId) = some tag <;>
          cases px : extract g fs f.positiveId f.action.positive <;>
          cases nx : extract g fs f.negativeId f.action.negative <;>
          simp [write,found,guard,failure,pin,outputUse]

/-- The parallel list of tagged records on resident nodes. -/
def stored (g : Net Tag) (labels : Labels Stamp) : List (Nat × Tag × Stamp) :=
  g.nodes.map fun (id,tag) => (id,tag,labels id tag)

/-- Execution takes the same native contraction and only changes storage
    at its principals and RHS. The patch can compute all its entries from
    two stamps, the action and its statically known slots. -/
def contractRecords (f : Frame) (rhs : Net Tag) (resident : List (Nat × Tag × Stamp))
    (pos neg : Stamp) : List (Nat × Tag × Stamp) :=
  resident.filter (fun a => a.1 != f.positiveId && a.1 != f.negativeId) ++
    rhs.nodes.map fun (slot,t) => (f.before.nextId + slot,t,write f.action rhs pos neg slot t)

theorem contract_records (f : Frame) (labels : Labels Stamp) (patch : rhsOf f.action = some rhs) :
    stored (contract nativeSignature f.before f.positiveId f.negativeId f.action.positive f.action.negative rhs)
      (advance labels f) =
    contractRecords f rhs (stored f.before labels)
      (labels f.positiveId f.action.positive) (labels f.negativeId f.action.negative) := by
  simp only [stored,contract,contractRecords,List.map_append,List.map_map,List.filter_map]
  congr 1
  · apply List.map_congr_left
    rintro ⟨id,t⟩ hit
    obtain ⟨live,keep⟩ := List.mem_filter.mp hit
    change (id != f.positiveId && id != f.negativeId) = true at keep
    obtain ⟨p,n⟩ := Bool.and_eq_true_iff.mp keep
    simp [advance,Net.lt_nextId_of_mem live,bne_iff_ne.mp p,bne_iff_ne.mp n]
  · apply List.map_congr_left
    rintro ⟨slot,t⟩ _
    have newSlot : ¬ f.before.nextId + slot < f.before.nextId := by omega
    simp [advance,newSlot,patch]

def labels (r : RefState) := replay (seed r.initialNet) r.past

theorem at_node (r : RefState) (id : Nat) (tag : Tag) :
    (labels r id tag).join = (atNode r id tag).bind outputUse := by
  simp only [labels,atNode,exact_stamp]
  cases extract r.initialNet r.past id tag <;> rfl

/-- Exact operational transition on the physical stamps at every native
    step, for any chosen oracle. The wiring is the usual native contract. -/
theorem step (edge : RefFire o r f u) :
    ∃ rhs, rhsOf f.action = some rhs ∧
      stored u.net (labels u) = contractRecords f rhs (stored r.net (labels r))
        (labels r f.positiveId f.action.positive) (labels r f.negativeId f.action.negative) := by
  have base := RefState.initialNet_steps (Schedule.Steps.cons ⟨f,edge⟩ .nil)
  cases edge with
  | @fire i j a b rhs enabled rule =>
    have selected : rhsOf (actionOf a b (o r i j)) = some rhs := (Lineage.actual_patch ..).trans rule
    refine ⟨rhs,selected,?_⟩
    change stored _ (advance (replay (seed _) r.past) _) = _
    rw [base]
    exact contract_records (frameOf o r i j a b) (labels r) selected

/-- No validity flag is needed for the repeated program. The producer
    coverage proof ensures each live positive fan is named. -/
theorem repeated (pre : Schedule.Steps (RefStep FrontCopyFanHistory.compareRequests) k RepeatedTrace.initial r)
    (live : HistoryOracle.LiveFan r p n) :
    plain r.past p .dupPos = (RepeatedLocalFanKey.here r p n).output := by
  obtain ⟨i,hit,_⟩ := RepeatedAllScheduleContacts.live_class pre live
  have px := (ProducerBindingTransport.key_iff.mp hit).1
  exact (named px).trans (by simp [RepeatedLocalFanKey.here,px])

/-- A step can read only the two stamps present on its principals. -/
def Writes (before : List (Nat × Tag × Stamp)) (f : Frame) (after_ : List (Nat × Tag × Stamp)) : Prop :=
  ∃ rhs pos neg, rhsOf f.action = some rhs ∧
    (f.positiveId,f.action.positive,pos) ∈ before ∧ (f.negativeId,f.action.negative,neg) ∈ before ∧
    after_ = contractRecords f rhs before pos neg

theorem writes (edge : RefFire o r f u) : Writes (stored r.net (labels r)) f (stored u.net (labels u)) := by
  obtain ⟨rhs,patch,equal⟩ := step edge
  refine ⟨rhs,_,_,patch,?_,?_,equal⟩ <;> cases edge with
  | fire pair _ =>
    first | exact List.mem_map.mpr ⟨_,pair.2.1,rfl⟩ | exact List.mem_map.mpr ⟨_,pair.2.2.1,rfl⟩

theorem trace (path : Schedule.Trace (RefFire o) fs r u) :
    Schedule.Trace Writes fs (stored r.net (labels r)) (stored u.net (labels u)) := by
  induction path with
  | nil => exact .nil
  | cons edge _ ih => exact .cons (writes edge) ih

theorem initial (t : Term) (A : Placement) : labels (refInit A t) = seed (compileRoot A t) := rfl

/-- Starting with the input annotations, a local forward execution delivers
    the semantic pin at every resident node of any finite native prefix. -/
theorem all_prefixes (path : Schedule.Trace (RefFire o) fs (refInit A t) r) :
    ∃ out, Schedule.Trace Writes fs (stored (compileRoot A t) (seed (compileRoot A t))) out ∧
      ∀ id tag, (id,tag) ∈ r.net.nodes →
        ∃ stamp, (id,tag,stamp) ∈ out ∧ stamp.join = (atNode r id tag).bind outputUse := by
  refine ⟨_,trace path,?_⟩
  intro id tag live
  exact ⟨_,List.mem_map.mpr ⟨_,live,rfl⟩,at_node r id tag⟩

/-- Nameable contacts only need the pin. Initially every pin is absent. -/
def plainRows (r : RefState) : List (Nat × Tag × Option Bool) :=
  r.net.nodes.map fun (id,tag) => (id,tag,plain r.past id tag)

def PlainWrites (before : List (Nat × Tag × Option Bool)) (f : Frame)
    (after_ : List (Nat × Tag × Option Bool)) : Prop :=
  ∃ rhs, rhsOf f.action = some rhs ∧ after_ =
    before.filter (fun a => a.1 != f.positiveId && a.1 != f.negativeId) ++
      rhs.nodes.map fun (slot,t) => (f.before.nextId + slot,t,pin f.action slot)

theorem plain_step (edge : RefFire o r f u) : PlainWrites (plainRows r) f (plainRows u) := by
  cases edge with
  | @fire i j a b rhs active patch =>
    refine ⟨rhs,(Lineage.actual_patch ..).trans patch,?_⟩
    simp only [plainRows,contract,List.map_append,List.map_map,List.filter_map]
    congr 1
    · apply List.map_congr_left
      rintro ⟨id,t⟩ hit
      obtain ⟨live,keep⟩ := List.mem_filter.mp hit
      change (id != i && id != j) = true at keep
      obtain ⟨p,n⟩ := Bool.and_eq_true_iff.mp keep
      simp [plain,frameOf,Net.lt_nextId_of_mem live,bne_iff_ne.mp p,bne_iff_ne.mp n]
    · apply List.map_congr_left
      rintro ⟨slot,t⟩ _
      have newSlot : ¬ r.net.nextId + slot < r.net.nextId := by omega
      simp [plain,frameOf,newSlot]

theorem plain_trace (path : Schedule.Trace (RefFire o) fs r u) :
    Schedule.Trace PlainWrites fs (plainRows r) (plainRows u) := by
  induction path with
  | nil => exact .nil
  | cons edge _ ih => exact .cons (plain_step edge) ih

/-- A completely blank start and local RHS writes suffice to identify the
    source use on every reachable repeated-program contact. -/
theorem repeated_local (path : Schedule.Trace (RefFire FrontCopyFanHistory.compareRequests)
    fs RepeatedTrace.initial r) (live : HistoryOracle.LiveFan r p n) :
    ∃ out, Schedule.Trace PlainWrites fs
      (RepeatedTrace.initial.net.nodes.map fun (id,tag) => (id,tag,(none : Option Bool))) out ∧
      (p,.dupPos,(RepeatedLocalFanKey.here r p n).output) ∈ out := by
  refine ⟨_,plain_trace path,?_⟩
  exact List.mem_map.mpr ⟨(p,.dupPos),live.2.1,by simp [repeated path.steps live]⟩

end S8S10.PortOrigin.LocalProducerPin
