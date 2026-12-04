import S8S10.GroupedRequestMachine

namespace S8S10.PortOrigin.GroupedReferenceProjection

open GroupedRequestMachine (Record Node erase init machine)

structure Site where
  i : Nat
  j : Nat
  a : Node
  b : Node

def Site.fire (s : Site) (g : Net Node) : Option (Charge × Net Node) := do
  let patch ← machine.rule s.a s.b
  return (⟨patch.commit,managerCount patch.rhs⟩,contract (cellSignature Record Empty) g s.i s.j s.a s.b patch.rhs)

/-- On raw states, the sole presentation choice here is the allocator of
    contract. The redex occurrence is arbitrary. -/
inductive RawFire (g : Net Node) : Charge → Net Node → Prop where
  | fire {s : Site} (pair : ActiveAt (cellSignature Record Empty) g s.i s.j s.a s.b)
      (selected : s.fire g = some (c,h)) : RawFire g c h

theorem RawFire.physical (step : RawFire g c h) : Fire machine (graphOf g) c (graphOf h) := by
  cases step with
  | fire pair selected =>
    obtain ⟨k,rule,eq⟩ := Option.bind_eq_some_iff.mp selected
    cases eq
    exact .fire pair rule

theorem trace_physical (path : Schedule.Trace RawFire cs g h) :
    Schedule.Trace (Fire machine) cs (graphOf g) (graphOf h) := by
  induction path with
  | nil => exact .nil
  | cons edge _ ih => exact .cons edge.physical ih

/-- A frame is extracted from an actual physical step including its charged
    action, never from a proposed oracle or from the list of source windows. -/
inductive Framed (g : Net Node) : Frame → Net Node → Prop where
  | fire {s : Site} (live : ActiveAt (cellSignature Record Empty) g s.i s.j s.a s.b)
      (hit : s.fire g = some (c,u)) (commit : c.commit = some a) :
      Framed g ⟨erase g,s.i,s.j,a⟩ u

theorem erase_next (g : Net Node) : (erase g).nextId = g.nextId := by
  obtain ⟨nodes,wires⟩ := g
  induction nodes with
  | nil => rfl
  | cons head tail ih =>
    change max (head.1+1) ((erase ⟨tail,wires⟩).nextId) = max (head.1+1) (Net.nextId ⟨tail,wires⟩)
    rw [ih]

theorem erase_contract (g rhs : Net Node) (i j : Nat) (a b : Tag) (p n : Record) :
    erase (contract (cellSignature Record Empty) g i j (.core a p) (.core b n) rhs) =
      contract nativeSignature (erase g) i j a b (erase rhs) := by
  unfold contract
  rw [erase_next]
  unfold erase Net.mapLabels
  simp only [Net.mk.injEq,List.map_append,List.map_map,List.filter_map]
  exact ⟨by congr 1,rfl⟩

theorem core_reflect (oracle : Oracle) {g : Net Node} {a b : Tag} {p n : Record}
    (active : ActiveAt (cellSignature Record Empty) g i j (.core a p) (.core b n))
    (selected : machine.rule (.core a p) (.core b n) = some k)
    (commit : k.commit = some action)
    (agrees : a = .dupPos → b = .dupNeg →
      action.pairing = some (oracle ⟨erase g,past⟩ i j)) :
    let f : Frame := ⟨erase g,i,j,action⟩
    RefFire oracle ⟨erase g,past⟩ f
      ⟨erase (contract (cellSignature Record Empty) g i j (.core a p) (.core b n) k.rhs),f :: past⟩ := by
  obtain ⟨bit,_,rest⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨rhs,native,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  cases Option.some.inj commit
  have pair : ActiveAt nativeSignature (erase g) i j a b :=
    ⟨active.1,List.mem_map.mpr ⟨_,active.2.1,rfl⟩,List.mem_map.mpr ⟨_,active.2.2.1,rfl⟩,active.2.2.2⟩
  let r : RefState := ⟨erase g,past⟩
  have use : nativeRhs (oracle r i j) a b = some rhs ∧ actionOf a b (oracle r i j) = actionOf a b bit := by
    by_cases fans : a = .dupPos ∧ b = .dupNeg
    · obtain ⟨rfl,rfl⟩ := fans
      have same : bit = oracle r i j := Option.some.inj (agrees rfl rfl)
      exact ⟨same ▸ native,by rw [same]⟩
    · constructor
      · cases oracle r i j <;> cases bit <;> simpa only [oracle_irrelevant_off_fans _ _ fans] using native
      · simp [actionOf,fans]
  have real := RefFire.fire (oracle := oracle) (r := r) pair use.1
  simpa only [frameOf,use.2,r,erase_contract,GroupedRequestMachine.erase_decorate] using real

/-- Only a fan meeting imposes an obligation on an external oracle. All
    addresses and the erased pre-state come from the actual physical frame. -/
def FanAgrees (o : Oracle) (past : List Frame) (f : Frame) : Prop :=
  f.action.positive = .dupPos → f.action.negative = .dupNeg →
    f.action.pairing = some (o ⟨f.before,past⟩ f.positiveId f.negativeId)

theorem reflect_step (step : Framed g f h) (matched : FanAgrees o past f) :
    RefFire o ⟨erase g,past⟩ f ⟨erase h,f :: past⟩ := by
  cases step with
  | @fire c u action s live hit commit =>
    obtain ⟨i,j,ca,cb⟩ := s
    cases ca with
    | manager _ m => exact nomatch m
    | core a p =>
      cases cb with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨k,rule,eq⟩ := Option.bind_eq_some_iff.mp hit
        cases eq
        apply core_reflect o live rule commit
        obtain ⟨bit,_,rest⟩ := Option.bind_eq_some_iff.mp rule
        obtain ⟨rhs,_,eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        cases Option.some.inj commit
        exact matched

def charge (f : Frame) : Charge := ⟨some f.action,0⟩

theorem frame_raw (step : Framed g f h) : RawFire g (charge f) h := by
  cases step with
  | @fire c u a s live hit commit =>
    obtain ⟨patch,_,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    apply RawFire.fire live
    simpa only [charge,← commit,noManagers] using hit

theorem frames_raw (run : Schedule.Trace Framed fs g h) : Schedule.Trace RawFire (fs.map charge) g h := by
  induction run with
  | nil => exact .nil
  | cons head _ ih => exact .cons (frame_raw head) ih

theorem lift_active {g : Net Node} (pair : ActiveAt nativeSignature (erase g) i j a b) :
    ∃ p n, ActiveAt (cellSignature Record Empty) g i j (.core a p) (.core b n) := by
  obtain ⟨⟨_,ca⟩,ha,ea⟩ := List.mem_map.mp pair.2.1
  obtain ⟨⟨_,cb⟩,hb,eb⟩ := List.mem_map.mp pair.2.2.1
  cases ca with
  | manager _ m => exact nomatch m
  | core a' p =>
    cases cb with
    | manager _ m => exact nomatch m
    | core b' n =>
      cases ea
      cases eb
      exact ⟨p,n,pair.1,ha,hb,pair.2.2.2⟩

/-- Every successful grouped rule is a charged structural commit. -/
theorem physical_visible (step : Fire machine g c h) : c.commit.isSome ∧ c.managers = 0 := by
  cases step with
  | @fire _ _ _ ca cb k live choice =>
    refine ⟨?_,noManagers _⟩
    cases ca with
    | manager _ m => exact nomatch m
    | core a p =>
      cases cb with
      | manager _ m => exact nomatch m
      | core b n =>
        obtain ⟨bit,_,rest⟩ := Option.bind_eq_some_iff.mp choice
        obtain ⟨rhs,_,eq⟩ := Option.bind_eq_some_iff.mp rest
        cases eq
        rfl

theorem raw_visible (step : RawFire g c h) : c.commit.isSome ∧ c.managers = 0 :=
  physical_visible step.physical

theorem raw_frame (step : RawFire g c h) : ∃ f, Framed g f h ∧ c = charge f := by
  obtain ⟨hc,zero⟩ := raw_visible step
  obtain ⟨a,hit⟩ := Option.isSome_iff_exists.mp hc
  cases step with
  | fire pair selected =>
    refine ⟨_,.fire pair selected hit,?_⟩
    cases c
    simp_all [charge]

theorem charge_frames (run : Schedule.Trace RawFire cs g h) :
    ∃ fs, Schedule.Trace Framed fs g h ∧ cs = fs.map charge := by
  induction run with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons head _ ih =>
    obtain ⟨f,framed,rfl⟩ := raw_frame head
    obtain ⟨fs,tail,rfl⟩ := ih
    exact ⟨f::fs,.cons framed tail,rfl⟩

/-- Only the executed fan choices are constrained. The oracle sees each
    erased pre-state with its own newest-first native frame history. -/
def Along (o : Oracle) (past : List Frame) : List Frame → Prop
  | [] => True
  | f::fs => FanAgrees o past f ∧ Along o (f::past) fs

theorem reflect_frames (run : Schedule.Trace Framed fs g h) (agrees : Along o past fs) :
    Schedule.Trace (RefFire o) fs ⟨erase g,past⟩ ⟨erase h,fs.reverse ++ past⟩ := by
  induction run generalizing past with
  | nil => exact .nil
  | cons step _ ih => simpa using Schedule.Trace.cons (reflect_step step agrees.1) (ih agrees.2)

/-- The proof-side obligations may be discharged once for all physical fan
    occurrences reachable from a given raw net. No source normal form is needed. -/
def LocalAgreement (o : Oracle) (start : Net Node) : Prop :=
  ∀ {earlier g f h}, Schedule.Trace Framed earlier start g → Framed g f h → FanAgrees o earlier.reverse f

theorem along_of_prefixes {start : Net Node} (localMatch : LocalAgreement o start) (prefixPath : Schedule.Trace Framed earlier start g)
    (run : Schedule.Trace Framed fs g h) : Along o earlier.reverse fs := by
  induction run generalizing earlier with
  | nil => trivial
  | cons step _ ih =>
    exact ⟨localMatch prefixPath step,by simpa using ih (prefixPath.append (.cons step .nil))⟩

theorem ordered_commits (fs : List Frame) : (fs.map charge).filterMap Charge.commit = fs.map Frame.action := by
  induction fs with
  | nil => rfl
  | cons f fs ih => exact congrArg (f.action :: ·) ih

/-- Extract the actual charged sites before consulting the external oracle.
    Agreement is needed only along that concrete trace. Work includes every
    step, and the emitted commits keep their physical order. -/
theorem project_raw (run : Schedule.Trace RawFire cs g h) :
    ∃ fs, Schedule.Trace Framed fs g h ∧ cs = fs.map charge ∧
      cs.filterMap Charge.commit = fs.map Frame.action ∧ Cost.work (managerCount g) cs = fs.length ∧
      ∀ (o : Oracle) (past : List Frame), Along o past fs →
        Schedule.Trace (RefFire o) fs ⟨erase g,past⟩ ⟨erase h,fs.reverse ++ past⟩ := by
  obtain ⟨fs,framed,rfl⟩ := charge_frames run
  exact ⟨fs,framed,rfl,ordered_commits fs,(zeroManager_trace_cost g (trace_physical run)).trans (List.length_map ..),
    fun _ _ => reflect_frames framed⟩

/-- Compile any source with any placement. A source interpretation proving
    the local fan condition gives a same-cost reference execution from its
    actual compiled net, with the entire final erased net as endpoint. -/
theorem project_compiled (run : Schedule.Trace RawFire cs (init A t) h)
    (localMatch : LocalAgreement o (init A t)) :
    ∃ fs, cs = fs.map charge ∧ Schedule.Trace Framed fs (init A t) h ∧
      Schedule.Trace (RefFire o) fs (refInit A t) ⟨erase h,fs.reverse⟩ ∧
      cs.filterMap Charge.commit = fs.map Frame.action ∧ Cost.work (managerCount (init A t)) cs = fs.length := by
  obtain ⟨fs,framed,charged,commits,cost,project⟩ := project_raw run
  have matched := along_of_prefixes localMatch (.nil (s := init A t)) framed
  have initial : erase (init A t) = compileRoot A t := GroupedRequestMachine.erase_decorate ..
  exact ⟨fs,charged,framed,by simpa [refInit,initial] using project o [] matched,commits,cost⟩

end S8S10.PortOrigin.GroupedReferenceProjection
