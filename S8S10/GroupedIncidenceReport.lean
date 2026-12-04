import S8S10.DynamicCopyExtension
import S8S10.LampingForkIncidence
import S8S10.LampingContactTransport

namespace S8S10.PortOrigin.GroupedIncidenceReport

open Lamping
open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (initial step)
open LampingForkIncidence (pin Occupied Realized)
open LampingSourceTableReader (markings)
open LampingProjection (encode)

/-- Restrict a proposed copied wire using the groups recovered independently
    at its two native auxiliaries. Lexical binding is tested by boundRows. -/
def Fits (s u : Marked) (r : RefState) (p n : Nat) (cut owner : Addr) (body arg : Term)
    (i j : Bool) (v b : Addr) : Prop :=
  ∃ use inside, Source.subtermAt body use = some (.var (use.count .body)) ∧ CopiedSourceBinder.Owns arg owner inside ∧
    v = cut ++ (use ++ (owner ++ .body :: inside)) ∧ ∃ left right,
    pin r p .dupPos i = some left ∧ pin r n .dupNeg j = some right ∧
    ∃ vu leaf lu old, SourceEventOrigins.read s u v = some [vu,leaf] ∧ SourceEventOrigins.read s u b = some [lu,old] ∧
      left.sees lu leaf old ∧ right.sees vu leaf old

noncomputable def rows (s u : Marked) (r : RefState) (p n : Nat) (cut owner : Addr) (body arg : Term) :
    LampingContactReadings.Table := open Classical in fun i j =>
  some (LampingJoinedPorts.boundRows u.erase (fun v b => decide (Fits s u r p n cut owner body arg i j v b)))

theorem rows_of_pins
    (pos : pin r p .dupPos = pin z a .dupPos) (neg : pin r n .dupNeg = pin z b .dupNeg) :
    rows s u r p n cut owner body arg = rows s u z a b cut owner body arg := by
  classical
  funext i j
  have pred : Fits s u r p n cut owner body arg i j = Fits s u z a b cut owner body arg i j := by
    funext v binder
    unfold Fits
    rw [congrFun pos i,congrFun neg j]
  exact congrArg (fun (f : Addr → Addr → Prop) => some
    (LampingJoinedPorts.boundRows u.erase (fun v binder => decide (f v binder)))) pred

theorem entry : LampingMarkedWireCheck.Entry (rows s u r p n cut owner body arg) i j (v,b) ↔
    Source.binderAt u.erase v = some b ∧ Fits s u r p n cut owner body arg i j v b := by
  classical
  simp [rows,LampingMarkedWireCheck.Entry,LampingJoinedPorts.mem_boundRows]

theorem occupied {t : Term} {g : AG.ActualNet (AG.Boundary (encode t))}
    (matching : AG.Matches g.net (.inl ()) (encode u.erase)) :
    BindingChoice.binding (rows s u r p n cut owner body arg) i j ↔
    Occupied g.net (.inl ()) s u r p n cut owner body arg i j := by
  classical
  let xs := LampingJoinedPorts.boundRows u.erase (fun v b => decide (Fits s u r p n cut owner body arg i j v b))
  have yes : BindingChoice.binding (rows s u r p n cut owner body arg) i j ↔ ∃ w, w ∈ xs := by
    change ((!xs.isEmpty) = true) ↔ _
    cases xs <;> simp
  rw [yes]
  constructor
  · rintro ⟨⟨v,b⟩,h⟩
    obtain ⟨bind,ok⟩ := LampingJoinedPorts.mem_boundRows.mp h
    obtain ⟨use,inside,useAt,owned,rfl,left,right,l,r',vu,leaf,lu,old,uv,ub,pl,pr⟩ := of_decide_eq_true ok
    exact ⟨use,inside,b,useAt,owned,left,right,l,r',vu,leaf,lu,old,uv,ub,pl,pr,
      (LampingProjection.accessBinds_iff _ _ matching).mpr bind⟩
  · rintro ⟨use,inside,b,useAt,owned,left,right,l,r',vu,leaf,lu,old,uv,ub,pl,pr,bind⟩
    refine ⟨(_,b),LampingJoinedPorts.mem_boundRows.mpr ⟨(LampingProjection.accessBinds_iff _ _ matching).mp bind,?_⟩⟩
    exact decide_eq_true ⟨use,inside,useAt,owned,rfl,left,right,l,r',vu,leaf,lu,old,uv,ub,pl,pr⟩

/-- A graph-backed incidence proof already in the library now determines an
    actual table of marked wires; several uses per auxiliary are allowed.
    The output table itself contains no patch bit. -/
theorem of_realized (evidence : Realized t r p n cut owner body arg d) :
    ∃ u, step (initial t) cut = some u ∧
      BindingChoice.select (markings u (rows (initial t) u r p n cut owner body arg)) = some d ∧
      LampingMarkedWireCheck.Checked t [cut] (markings u (rows (initial t) u r p n cut owner body arg)) := by
  obtain ⟨u,g,fs,fire,tr,matching,law⟩ := evidence
  let xs := rows (initial t) u r p n cut owner body arg
  have bound {i j ws} (h : xs i j = some ws) (w : Addr × Addr) (mem : w ∈ ws) :
      Source.binderAt u.erase w.1 = some w.2 := (entry.mp ⟨_,h,mem⟩).1
  have same : BindingChoice.binding xs = Occupied g.net (.inl ()) (initial t) u r p n cut owner body arg :=
    funext fun i => funext fun j => propext (occupied matching)
  refine ⟨u,fire,?_,LampingMarkedWireCheck.of_rows (s := u) (by simp [FiniteSourceHistory.run,fire]) xs
    ⟨fs,tr⟩ matching (fun ⟨_,h,mem⟩ => ⟨bound h _ mem,bound h _ mem⟩)⟩
  rw [LampingSourceTableReader.select_bound_rows u xs (fun h w mem => bound h w mem),
    BindingChoice.select_eq_some_iff]
  exact ⟨fun _ _ => rfl,same ▸ law⟩

structure Window where
  cut : Addr
  owner : Addr
  body : Term
  arg : Term
  deriving DecidableEq

def Window.ofMeeting (m : SpreadCopyMeeting.Site) : Window := ⟨m.cut,m.owner,m.fork.body,m.argument⟩
def Window.ofCrossing (m : SpreadCopyCrossing.Site) : Window := ⟨m.cut,m.owner,m.outer.body,m.arg⟩

def Located (r : RefState) (p n : Nat) (w : Window) : Prop :=
  (∃ m, SpreadCopyMeeting.locate r p n = some m ∧ w = .ofMeeting m) ∨
  (∃ m, SpreadCopyCrossing.locate r p n = some m ∧ w = .ofCrossing m)

noncomputable def Window.table (w : Window) (t : Term) (u : Marked) (r : RefState) (p n : Nat) :=
  markings u (rows (initial t) u r p n w.cut w.owner w.body w.arg)

/-- The producer descriptions select a cut, a binder and its source scope.
    Their *answers* do not occur in the definition of a report. -/
def reader : SourceTableSemantics.Reader := fun t r p n ps out =>
  ∃ w u, Located r p n w ∧ step (initial t) w.cut = some u ∧ ps = [w.cut] ∧ out = w.table t u r p n

/-- Every graph matching the source snapshot gives the same marked entries,
    with both directions of membership, even in an empty cell. -/
theorem Window.graph_entry {t : Term} {u : Marked} (w : Window) {g : AG.ActualNet (AG.Boundary (encode t))}
    (matching : AG.Matches g.net (.inl ()) (encode u.erase)) :
    LampingMarkedWireCheck.Entry (w.table t u r p n) i j wire ↔
      ∃ v b, LampingSourceTableReader.markedPair u (v,b) = some wire ∧
        LampingProjection.AccessBinds g.net (.inl ()) v b ∧
        Fits (initial t) u r p n w.cut w.owner w.body w.arg i j v b := by
  classical
  have row : rows (initial t) u r p n w.cut w.owner w.body w.arg i j =
      some (LampingJoinedPorts.boundRows u.erase (fun v b =>
        decide (Fits (initial t) u r p n w.cut w.owner w.body w.arg i j v b))) := rfl
  simpa only [Window.table,decide_eq_true_eq,LampingProjection.accessBinds_iff _ _ matching] using
    (DynamicCopySockets.marked_bound_rows (w := wire) row)

theorem report_graph {t : Term} (ct : t.Closed) (report : reader t r p n ps out) :
    ∃ w u, Located r p n w ∧ step (initial t) w.cut = some u ∧ ps = [w.cut] ∧
      (∃ g : AG.ActualNet (AG.Boundary (encode t)), AG.GraphReachable (AG.ActualNet.initial (encode t)) g ∧
        AG.Matches g.net (.inl ()) (encode u.erase)) ∧
      ∀ g : AG.ActualNet (AG.Boundary (encode t)), AG.Matches g.net (.inl ()) (encode u.erase) →
        ∀ i j wire, LampingMarkedWireCheck.Entry out i j wire ↔
          ∃ v b, LampingSourceTableReader.markedPair u (v,b) = some wire ∧
            LampingProjection.AccessBinds g.net (.inl ()) v b ∧
            Fits (initial t) u r p n w.cut w.owner w.body w.arg i j v b := by
  obtain ⟨w,u,atSite,fire,rfl,rfl⟩ := report
  obtain ⟨g,schemas,_,path,matched⟩ := LampingProjection.realize_first ct fire
  exact ⟨w,u,atSite,fire,rfl,⟨g,⟨schemas,path⟩,matched⟩,fun _ h _ _ _ => w.graph_entry h⟩

private theorem read_at (w : Window) (name : ∀ v, Located r p n v ↔ v = w)
    (evidence : Realized t r p n w.cut w.owner w.body w.arg d) :
    ∃ u, step (initial t) w.cut = some u ∧
      (∀ ps out, reader t r p n ps out ↔ ps = [w.cut] ∧ out = w.table t u r p n) ∧
      BindingChoice.select (w.table t u r p n) = some d ∧ LampingMarkedWireCheck.Checked t [w.cut] (w.table t u r p n) := by
  obtain ⟨u,fire,bit,checked⟩ := of_realized evidence
  refine ⟨u,fire,?_,bit,checked⟩
  intro ps out
  constructor
  · rintro ⟨v,z,found,one,rfl,rfl⟩
    obtain rfl := (name v).mp found
    cases Option.some.inj (one.symm.trans fire)
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨w,u,(name w).mpr rfl,fire,rfl,rfl⟩

theorem crossing {t : Term} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : SpreadCopyCrossing.locate r p n = some m) :
    let w := Window.ofCrossing m
    ∃ u, step (initial t) w.cut = some u ∧
      (∀ ps out, reader t r p n ps out ↔ ps = [w.cut] ∧ out = w.table t u r p n) ∧
      BindingChoice.select (w.table t u r p n) = some false ∧ LampingMarkedWireCheck.Checked t [w.cut] (w.table t u r p n) := by
  apply read_at _ _ (LampingForkIncidence.crossing_reference ct pre hit)
  intro v
  constructor
  · rintro (⟨_,other,_⟩ | ⟨q,id_,eq⟩)
    · exact (SpreadCopyPairingSpec.exclusive ct pre other hit).elim
    · cases Option.some.inj (id_.symm.trans hit); exact eq
  · rintro rfl; exact .inr ⟨_,hit,rfl⟩

theorem meeting {t : Term} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : SpreadCopyMeeting.locate r p n = some m) :
    let w := Window.ofMeeting m
    ∃ u, step (initial t) w.cut = some u ∧
      (∀ ps out, reader t r p n ps out ↔ ps = [w.cut] ∧ out = w.table t u r p n) ∧
      BindingChoice.select (w.table t u r p n) = some true ∧ LampingMarkedWireCheck.Checked t [w.cut] (w.table t u r p n) := by
  apply read_at _ _ (LampingForkIncidence.meeting_reference ct pre hit)
  intro v
  constructor
  · rintro (⟨q,id_,eq⟩ | ⟨_,other,_⟩)
    · cases Option.some.inj (id_.symm.trans hit); exact eq
    · exact (SpreadCopyPairingSpec.exclusive ct pre hit other).elim
  · rintro rfl; exact .inl ⟨_,hit,rfl⟩

/-- This extension only uses a grouped report when both older decoders fail
    and a concrete auxiliary cannot be interpreted as a singleton copy pin. -/
def MissingPin (r : RefState) (p n : Nat) : Prop :=
  DynamicCopyExtension.Missing r p n ∧ ∃ pair, ProducerBindingTransport.key r p n = some pair ∧
    ∃ side, DynamicCopySockets.pin r.initialNet pair.1 side = none ∨ DynamicCopySockets.pin r.initialNet pair.2 side = none

theorem MissingPin.no_previous (h : MissingPin r p n) : ¬ DynamicCopyExtension.reader t r p n ps out := by
  obtain ⟨miss,pair,name,i,side⟩ := h
  intro read
  obtain ⟨q,_,s,cut,u,id_,_,_,_,_,all,_⟩ := (DynamicCopyExtension.at_missing miss).mp read
  cases Option.some.inj (id_.symm.trans name)
  obtain ⟨_,cell⟩ := Option.isSome_iff_exists.mp (all i i)
  obtain ⟨_,left,rest⟩ := Option.bind_eq_some_iff.mp cell
  obtain ⟨_,right,_⟩ := Option.bind_eq_some_iff.mp rest
  rcases side with bad | bad
  · simp [DynamicCopySockets.root,bad] at left
  · simp [DynamicCopySockets.root,bad] at right

def extended : SourceTableSemantics.Reader := fun t r p n ps out =>
  DynamicCopyExtension.reader t r p n ps out ∨ (MissingPin r p n ∧ reader t r p n ps out)

theorem at_gap (h : MissingPin r p n) : extended t r p n ps out ↔ reader t r p n ps out :=
  ⟨fun r => r.elim (fun old => (h.no_previous old).elim) And.right,fun r => .inr ⟨h,r⟩⟩

theorem at_previous (report : DynamicCopyExtension.reader t r p n ms xs) :
    extended t r p n ps out ↔ DynamicCopyExtension.reader t r p n ps out :=
  ⟨fun r => r.elim id (fun ⟨h,_⟩ => (h.no_previous report).elim),Or.inl⟩

theorem conservative (cover : SourceDecisionView.Covered DynamicCopyExtension.reader P) (input : P A t) :
    SourceAllowedRuns.AgreesFrom (refInit A t) (SourceTableSemantics.Fires extended t)
      (SourceTableSemantics.Fires DynamicCopyExtension.reader t) :=
  DynamicCopyExtension.conservative_of (old := DynamicCopyExtension.reader) (more := extended)
    (fun old => Or.inl old) (fun old => (at_previous old).mp) cover input


theorem keeps_oracle (rep : ReachableSourceReference.Represents DynamicCopyExtension.reader P o) :
    ReachableSourceReference.Represents extended P o := by
  have cover : SourceDecisionView.Covered DynamicCopyExtension.reader P := fun site =>
    ⟨_,(ReachableSourceReference.represents_iff.mp rep site _).mpr rfl⟩
  intro A t input fs r
  exact (rep input fs r).trans (SourceAllowedRuns.AgreesFrom.traces (conservative cover input) .nil).symm

/-- Flatency-backed fork incidence and the S8S10 transport of its live
    physical pins retain the entire marked table across the two schedules. -/
theorem same_tables {t : Term} (ct : t.Closed) (l : Schedule.Steps (RefStep o) k (refInit A t) r)
    (h : Schedule.Steps (RefStep q) j (refInit A t) z)
    (live : HistoryOracle.LiveFan r p n) (other : HistoryOracle.LiveFan z a b)
    (same : ProducerBindingTransport.Same r p n z a b) : extended t r p n = extended t z a b := by
  have old := DynamicCopyExtension.same_tables l h same
  obtain ⟨pos,neg⟩ := LampingContactTransport.pins ct l h same
  obtain ⟨meet,cross⟩ := LampingContactTransport.locate ct l h live other same
  obtain ⟨_,px,py⟩ := same
  have transfer (s u cut owner body arg) : rows s u r p n cut owner body arg = rows s u z a b cut owner body arg := by
    exact rows_of_pins pos neg
  funext ps xs
  simp only [extended,old,MissingPin,DynamicCopyExtension.Missing,px,py,RefState.initialNet_of_steps l,
    RefState.initialNet_of_steps h,reader,Located,meet,cross,Window.table,transfer]

theorem checked_at {t : Term} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (report : extended t r p n ps out) : LampingMarkedWireCheck.Checked t ps out := by
  rcases report with old | ⟨_,read⟩
  · exact DynamicCopyExtension.checked ct old
  · obtain ⟨w,u,loc,fire,rfl,rfl⟩ := read
    rcases loc with ⟨m,hit,rfl⟩ | ⟨m,hit,rfl⟩
    · obtain ⟨v,h,_,_,checked⟩ := meeting ct pre hit
      cases Option.some.inj (fire.symm.trans h); exact checked
    · obtain ⟨v,h,_,_,checked⟩ := crossing ct pre hit
      cases Option.some.inj (fire.symm.trans h); exact checked


end S8S10.PortOrigin.GroupedIncidenceReport
