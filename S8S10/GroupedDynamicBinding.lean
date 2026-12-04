import S8S10.LampingBinderCut
import S8S10.DynamicBinderPorts

namespace S8S10.PortOrigin.GroupedDynamicBinding

open Source (Addr binderAt)
open Development (Mark Marked)
open DynamicBinderPorts (Label Fork Window expose findUse)
open SocketCausality (Tree)
open FiniteSourceHistory (step run initial)
open ProducerBindingTransport (Key Same)
open Schedule (Steps)

/-- Sample every pair of uses of an initial compiler fork. Past interactions
    propagate individual marks with the original native RHS socket decoder. -/
def labels (g : Net Tag) : Tree → List Label
  | .input (.lambda p) => [.object ⟨p,[]⟩]
  | .input (.fork owner divider) =>
    let input := Tree.input (.fork owner divider)
    let ls := (SocketCausality.groups g input false).getD []
    let rs := (SocketCausality.groups g input true).getD []
    ls.flatMap fun l => rs.map fun r =>
      .fork ⟨⟨owner,[]⟩,⟨⟨l,[]⟩,⟨r,[]⟩⟩⟩
  | .input _ => []
  | .output a i x y =>
    if a = actionOf .lapp .dupNeg false then
      (labels g y).filterMap (DynamicBinderPorts.lappFront i)
    else (labels g x).flatMap fun left => (labels g y).filterMap (DynamicBinderPorts.output a i left)

/-- Every successful singleton decoding is included with the same three
    source marks. Enlarging an input arm preserves previous witnesses. -/
theorem mem_of_decode (hit : DynamicBinderPorts.decode g tree = some l) : l ∈ labels g tree := by
  induction tree generalizing l with
  | input obj =>
    cases obj with
    | fork a d =>
      simp only [DynamicBinderPorts.decode] at hit
      obtain ⟨_,hl,hit⟩ := Option.bind_eq_some_iff.mp hit
      split at hit <;> try contradiction
      obtain ⟨_,hr,hit⟩ := Option.bind_eq_some_iff.mp hit
      split at hit <;> try contradiction
      cases hit
      simp_all [labels]
    | _ => simp_all [DynamicBinderPorts.decode,labels]
  | output a i x y ih jh =>
    by_cases lazyApp : a = actionOf .lapp .dupNeg false
    · simp only [DynamicBinderPorts.decode,lazyApp,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
      obtain ⟨right,ok,out⟩ := hit
      simp only [labels,lazyApp,if_true,List.mem_filterMap]
      exact ⟨right,jh ok,out⟩
    · simp only [DynamicBinderPorts.decode,lazyApp,if_false,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
      obtain ⟨left,ok,right,ok',out⟩ := hit
      simpa only [labels,lazyApp,if_false] using List.mem_flatMap.mpr
        ⟨left,ih ok,List.mem_filterMap.mpr ⟨right,jh ok',out⟩⟩

structure Sockets where
  target : Mark
  rows : Fork
  columns : Fork
  deriving Repr, DecidableEq

def sockets (g : Net Tag) (pair : Key) : List Sockets :=
  (labels g pair.1).flatMap fun
    | .front target rows => (labels g pair.2).filterMap fun
      | .fork cols => some ⟨target,rows,cols⟩
      | _ => none
    | _ => []

/-- Look up actual bound uses on both sides of a marked source beta, then
    retain the addresses of the variable and its proposed owner in the
    whole successor. No patch or bit is an input. -/
def Sockets.wire (s : Sockets) (before : Marked) (cut owner : Addr) (i j : Bool) :
    Option (Addr × Addr) := do
  let w ← expose before cut owner s.target s.rows s.columns
  let v ← findUse w.body (s.rows.uses.get i)
  let x ← findUse w.inner (s.columns.uses.get j)
  let b := cut ++ (v ++ owner)
  return (b ++ .body :: x,b)

private def gather [DecidableEq β] (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => do
    let head ← f a
    let tail ← gather f as
    return if head ∈ tail then tail else head :: tail

private theorem gather_mem [DecidableEq β] {f : α → Option β} {as : List α}
    (hit : gather f as = some bs) : b ∈ bs ↔ ∃ a ∈ as, f a = some b := by
  induction as generalizing bs with
  | nil => cases hit; simp
  | cons a as ih =>
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨ys,hy,out⟩ := Option.bind_eq_some_iff.mp rest
    cases out
    have child := ih hy
    have extend : (∃ u ∈ a :: as, f u = some b) ↔ b = x ∨ b ∈ ys := by
      constructor
      · rintro ⟨u,mem,found⟩
        rcases List.mem_cons.mp mem with rfl | tail
        · exact .inl (Option.some.inj (found.symm.trans hx))
        · exact .inr (child.mpr ⟨_,tail,found⟩)
      · rintro (rfl | h)
        · exact ⟨a,.head _,hx⟩
        · obtain ⟨u,mem,found⟩ := child.mp h
          exact ⟨u,.tail _ mem,found⟩
    rw [extend]
    split
    · next repeated => exact ⟨.inr,fun h => h.elim (fun eq => eq.symm ▸ repeated) id⟩
    · exact List.mem_cons

/-- Keep all different lexical wires. Failure of even one sample leaves
    the cell unresolved, as does absence of producer evidence. -/
def table (g : Net Tag) (pair : Key) (s : Marked) (cut owner : Addr) (i j : Bool) :=
  let proposals := sockets g pair
  if proposals.isEmpty then none else
    gather (fun p => p.wire s cut owner i j) proposals

theorem Sockets.wire_bound {s : Sockets} (hit : s.wire before cut owner i j = some (v,b))
    (fire : step before cut = some after_) : binderAt after_.erase v = some b := by
  obtain ⟨w,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨use,row,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨leaf,col,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact (w.bound fire row col).1

theorem table_mem (hit : table g pair s cut owner i j = some wires) :
    wire ∈ wires ↔ ∃ p ∈ sockets g pair, p.wire s cut owner i j = some wire := by
  simp only [table] at hit
  split at hit <;> first | contradiction | exact gather_mem hit

theorem table_bound (hit : table g pair s cut owner i j = some wires)
    (member : (v,b) ∈ wires) (fire : step s cut = some u) : binderAt u.erase v = some b := by
  obtain ⟨_,_,found⟩ := (table_mem hit).mp member
  exact Sockets.wire_bound found fire

private theorem gather_total [DecidableEq β] {f : α → Option β} {as : List α}
    (hit : gather f as = some bs) (inside : a ∈ as) : ∃ b, f a = some b := by
  induction as generalizing bs with
  | nil => cases inside
  | cons x xs ih =>
    obtain ⟨v,ok,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some_iff.mp rest
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨v,ok⟩
    · exact ih tail later

def Sockets.names (s : Sockets) (i j : Bool) : Mark × Mark :=
  (Lineage.inserted (s.rows.uses.get i) (s.columns.uses.get j),
   Lineage.inserted (s.rows.uses.get i) s.target)

def Names (u : Marked) (ws : List (Addr × Addr)) (x y : Mark) : Prop :=
  ∃ v b, (v,b) ∈ ws ∧ RepeatedSource.markAt u v = some x ∧ RepeatedSource.markAt u b = some y

private theorem Sockets.wire_names {s : Sockets} (hit : s.wire before cut owner i j = some (v,b))
    (fire : step before cut = some u) :
    RepeatedSource.markAt u v = some (s.names i j).1 ∧ RepeatedSource.markAt u b = some (s.names i j).2 := by
  obtain ⟨w,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,row,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,col,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  simpa only [List.append_assoc,Sockets.names] using w.marks fire row col

/-- The source event can move or its surroundings change. Whenever the
    physical cell resolves, its marked variable/owner pairs are exactly
    the pairs determined by its producers and output sockets. -/
theorem names_iff (hit : table g pair s cut owner i j = some ws) (fire : step s cut = some u) :
    Names u ws x y ↔ ∃ p ∈ sockets g pair, p.names i j = (x,y) := by
  constructor
  · rintro ⟨v,b,member,atV,atB⟩
    obtain ⟨p,mem,wire⟩ := (table_mem hit).mp member
    obtain ⟨vx,by_⟩ := p.wire_names wire fire
    exact ⟨p,mem,Prod.ext (Option.some.inj (vx.symm.trans atV)) (Option.some.inj (by_.symm.trans atB))⟩
  · rintro ⟨p,mem,eq⟩
    have present : (sockets g pair).isEmpty = false := List.isEmpty_eq_false_iff.mpr (fun e => by
      rw [e] at mem
      cases mem)
    have ok := hit
    simp only [table,present,Bool.false_eq_true,if_false] at ok
    obtain ⟨⟨v,b⟩,wire⟩ := gather_total ok mem
    exact ⟨v,b,(table_mem hit).mpr ⟨p,mem,wire⟩,by simpa only [eq] using p.wire_names wire fire⟩

/-- Distinct substitution copies cannot supply the same binding. Compare
    the candidate owner independently, including a proposal in the other arm. -/
theorem rival (w : Window before cut owner target rows cols) (fire : step before cut = some after_)
    (row : findUse w.body (rows.uses.get i) = some v)
    (col : findUse w.inner (cols.uses.get j) = some x)
    (other : Source.subtermAt w.body.erase z = some (.var (z.count .body))) :
    binderAt after_.erase ((cut ++ (v ++ owner)) ++ .body :: x) = some (cut ++ (z ++ owner)) ↔ v = z := by
  have owns : CopiedSourceBinder.Owns w.arg.erase owner x :=
    ⟨_,by rw [CompiledIdentityWindows.erased_subtree,w.binder]; rfl,(DynamicBinderPorts.found_use col).2⟩
  exact SourceEventCells.lexical fire w.redex owns (DynamicBinderPorts.found_use row).2 other

def read (r : RefState) (p n : Nat) (s : Marked) (cut owner : Addr) (i j : Bool) :=
  (ProducerBindingTransport.key r p n).bind fun pair => table r.initialNet pair s cut owner i j

private theorem resolved_nonempty (hit : table g pair s cut owner i j = some wires) : wires ≠ [] := by
  unfold table at hit
  dsimp only at hit
  cases h : sockets g pair with
  | nil => simp [h] at hit
  | cons head tail =>
    simp only [h,List.isEmpty_cons,Bool.false_eq_true,if_false,gather] at hit
    obtain ⟨x,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨ys,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    split
    · next existsX => intro empty; cases empty; cases existsX
    · simp

/-- A source expansion supplies evidence only when the proposed marked
    redex really contracts. Quantification includes divergent source terms. -/
def Permits (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  ∀ {s u} cut owner, FiniteSourceHistory.Reach (initial t) s → step s cut = some u →
    LampingPrefixMeaning.Fits (read r p n s cut owner) d

theorem permits_comm : Permits t r p n false := by
  intro s u cut owner _ _ i j seen
  obtain ⟨ws,h⟩ := Option.isSome_iff_exists.mp seen
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp h
  simp [Patch.supports_comm,BindingChoice.binding,h,resolved_nonempty found]

theorem permits_of_no_sockets (off : (ProducerBindingTransport.key r p n).all
    (fun pair => (sockets r.initialNet pair).isEmpty) = true) : Permits t r p n d := by
  intro s u cut owner _ _ i j seen
  cases h : ProducerBindingTransport.key r p n with
  | none => simp [read,h] at seen
  | some pair =>
    have empty : (sockets r.initialNet pair).isEmpty = true := by simpa [h] using off
    simp [read,h,table,List.isEmpty_iff.mp empty] at seen

/-- A completion of the public Paired parameter. A witnessed contradiction
    to ANN excludes it; all remaining sites retain the supplied meaning. -/
def withBindings (remaining : Paired) : Paired := fun r p n =>
  remaining r p n ∧ ∀ t, r.source? = some t → Permits t r p n true

theorem answers_permit (answers : Answers (withBindings remaining) o) (closed : t.Closed)
    (pre : Steps (RefStep o) k (refInit A t) r) (live : HistoryOracle.LiveFan r p n) :
    Permits t r p n (o r p n) := by
  cases choice : o r p n with
  | false => exact permits_comm
  | true => exact ((answers closed pre live).mp choice).2 t (RefState.source_of_steps closed pre)

theorem read_same (pre : Steps (RefStep o) k (refInit A t) r)
    (alt : Steps (RefStep q) h (refInit A t) u) (same : Same r p n u a b) :
    read r p n = read u a b := by
  obtain ⟨pair,one,two⟩ := same
  funext s cut owner i j
  simp only [read,one,two,RefState.initialNet_of_steps pre,RefState.initialNet_of_steps alt]

theorem permits_same (pre : Steps (RefStep o) k (refInit A t) r)
    (alt : Steps (RefStep q) h (refInit A t) u) (same : Same r p n u a b) :
    Permits t r p n = Permits t u a b := by
  funext d
  unfold Permits
  rw [read_same pre alt same]

/-- Independent schedules and independent finite source histories can use
    different addresses. No equality of source reducts or port names is
    assumed. The equality concerns the set of witnessed marked bindings. -/
theorem same_names (pre : Steps (RefStep o) k (refInit A t) r)
    (alt : Steps (RefStep q) h (refInit A t) u) (same : Same r p n u a b)
    (row : read r p n s cut owner i j = some ws) (fire : step s cut = some z)
    (row' : read u a b s' cut' owner' i j = some vs) (fire' : step s' cut' = some z') :
    Names z ws x y ↔ Names z' vs x y := by
  obtain ⟨pair,id₁,id₂⟩ := same
  simp only [read,id₁,id₂,Option.bind_some,RefState.initialNet_of_steps pre,RefState.initialNet_of_steps alt] at row row'
  exact (names_iff row fire).trans (names_iff row' fire').symm

/-- Every physical fan commit in this specialization satisfies all the
    source windows at its corresponding native site, garbage included. -/
theorem physical_commit {B : Implementation R M} {g h : Live B}
    (spec : MeetsSpec (withBindings remaining) o B I reader F obs) (ct : t.Closed)
    (pre : Schedule.Trace (LiveFire B) cs (start B A t ct) g)
    (one : LiveFire B g charge h) (fan : charge.commit = some (actionOf .dupPos .dupNeg d)) :
    ∃ fs r e, Schedule.Trace (RefFire o) fs (refInit A t) r ∧
      cs.filterMap Charge.commit = fs.map Frame.action ∧ I.site r g.val charge h.val e ∧
      HistoryOracle.LiveFan r e.positiveId e.negativeId ∧ Permits t r e.positiveId e.negativeId d := by
  obtain ⟨base,_,sim,_,site⟩ := spec
  obtain ⟨fs,r,path,commits,related⟩ := sim.project (sim.initial A t ct) pre
  obtain ⟨e,corresponds,live,answer⟩ := sim.fan_answer base.answers ct path.steps related one fan
  have bit := Bool.eq_iff_iff.mpr (answer.trans (base.answers ct path.steps live).symm)
  exact ⟨fs,r,e,path,commits,site _ _ _ _ _ corresponds,live,bit ▸ answers_permit base.answers ct path.steps live⟩

end S8S10.PortOrigin.GroupedDynamicBinding
