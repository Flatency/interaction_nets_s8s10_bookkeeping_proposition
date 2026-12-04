import S8S10.LampingContactTransport

namespace S8S10.PortOrigin.LampingNamedWindow

open Source (Addr subtermAt)
open Compiler.CompiledForks (rootLookup)
open FiniteSourceHistory (initial step)
open ProducerBindingTransport (Key key)
open LampingForkIncidence (Pin Realized)
open LampingContactTransport (origin)

/-- One initial source beta, and the location of the copied binder in its
    argument. Both coordinates come from the positive producer. -/
structure Window where
  cut : Addr
  owner : Addr
  body : Term
  arg : Term
  deriving Repr, DecidableEq

def window (A : Placement) (t : Term) (positive : SocketCausality.Tree) : Option Window := do
  let tip ← SpreadCopyMeeting.Tip.get (origin A t positive .dupPos) .binder
  let fork ← rootLookup A t tip.leaf
  let cut := fork.owner.dropLast
  let owner := tip.obj.location.drop (cut.length + 1)
  let .app (.lam body) arg ← subtermAt t cut | none
  guard (fork.owner == cut ++ [.fn] && tip.obj.location == (cut ++ [.arg]) ++ owner && fork.body == body)
  return ⟨cut,owner,body,arg⟩

private def insideUses (arg : Term) (owner : Addr) : List Addr :=
  match subtermAt arg owner with
  | some (.lam b) => Compiler.lexicalSites 0 b
  | _ => []

private theorem use_iff (b : Term) : p ∈ Compiler.lexicalSites 0 b ↔ subtermAt b p = some (.var (p.count .body)) := by
  let s : Compiler.Builder := ⟨0,[],[]⟩
  rw [← Compiler.location_paths b allLAPP [] (.pin 0) s 0]
  simpa [List.mem_map,Prod.exists] using Compiler.location_iff b allLAPP [] (.pin 0) s 0 p

private theorem inside_iff : p ∈ insideUses arg owner ↔ CopiedSourceBinder.Owns arg owner p := by
  unfold insideUses CopiedSourceBinder.Owns
  cases atOwner : subtermAt arg owner with
  | none => simp
  | some part => cases part <;> simp [use_iff]

def socket (A : Placement) (t : Term) (tree : SocketCausality.Tree) (tag : Tag) :=
  Pin.fromOrigin (rootLookup A t) (origin A t tree tag)

/-- A witness consists of the use which received a copy of the argument,
    and the variable occurrence under its copied binder. -/
def rows (A : Placement) (t : Term) (name : Key) (w : Window) (i j : Bool) : Option (List (Addr × Addr)) := do
  let left ← socket A t name.1 .dupPos i
  let right ← socket A t name.2 .dupNeg j
  return (SourceEventCells.pairs (Compiler.lexicalSites 0 w.body) (insideUses w.arg w.owner)).filter fun (use,inside) =>
    let copy := w.cut ++ .fn :: .body :: use
    let binder := w.cut ++ .arg :: w.owner
    let leaf := w.cut ++ .arg :: (w.owner ++ .body :: inside)
    decide (left.sees copy leaf binder ∧ right.sees copy leaf binder)

def query (A : Placement) (t : Term) (name : Key) : Option Bool := do
  let w ← window A t name.1
  BindingChoice.select (rows A t name w)

private theorem native_socket {id : Nat} (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (hit : SocketCausality.atNode r id tag = some tree) :
    LampingForkIncidence.pin r id tag = socket A t tree tag := by
  rw [LampingForkIncidence.pin,socket,LampingContactTransport.origin_of_name ct pre hit,
    funext (SourcePlacementRecovery.fork_of_steps ct pre)]

theorem at_meeting (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (named : key r p n = some name) (hit : SpreadCopyMeeting.locate r p n = some m) :
    window A t name.1 = some ⟨m.cut,m.owner,m.fork.body,m.argument⟩ := by
  obtain ⟨front,_,fork,_,valid⟩ := SpreadCopyMeeting.located ct pre hit
  rw [LampingContactTransport.origin_of_name ct pre (ProducerBindingTransport.key_iff.mp named).1] at front
  have tip := (SpreadCopyMeeting.Tip.get_iff (tip := m.pos)).mpr front
  simp [window,tip,fork,valid.redex,valid.fn,valid.positive,guard]

theorem at_crossing (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (named : key r p n = some name) (hit : SpreadCopyCrossing.locate r p n = some m) :
    window A t name.1 = some ⟨m.cut,m.owner,m.outer.body,m.arg⟩ := by
  obtain ⟨front,_,fork,_,_,valid⟩ := SpreadCopyCrossing.located ct pre hit
  rw [LampingContactTransport.origin_of_name ct pre (ProducerBindingTransport.key_iff.mp named).1] at front
  have tip := (SpreadCopyMeeting.Tip.get_iff (tip := m.pos)).mpr front
  have obj := valid.object.trans valid.arg
  simp [window,tip,fork,valid.redex,valid.fn,obj,guard]

private theorem window_redex (hit : window A t pos = some w) :
    subtermAt t w.cut = some (.app (.lam w.body) w.arg) := by
  unfold window at hit
  obtain ⟨tip,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨fork,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨term,redex,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases term with
  | var | lam => contradiction
  | app fn arg =>
    cases fn with
    | var | app => contradiction
    | lam body =>
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      exact redex

private theorem rows_binding :
    BindingChoice.binding (rows A t name w) i j ↔
      ∃ left right use inside, socket A t name.1 .dupPos i = some left ∧
        socket A t name.2 .dupNeg j = some right ∧
        subtermAt w.body use = some (.var (use.count .body)) ∧ CopiedSourceBinder.Owns w.arg w.owner inside ∧
        let copy := w.cut ++ .fn :: .body :: use
        let leaf := w.cut ++ .arg :: (w.owner ++ .body :: inside)
        let binder := w.cut ++ .arg :: w.owner
        left.sees copy leaf binder ∧ right.sees copy leaf binder := by
  have nonempty (xs : List (Addr × Addr)) : (!xs.isEmpty) = true ↔ ∃ v q, (v,q) ∈ xs := by
    cases xs with
    | nil => simp
    | cons x xs => exact ⟨fun _ => ⟨x.1,x.2,List.mem_cons_self⟩,fun _ => rfl⟩
  cases left : socket A t name.1 .dupPos i <;> cases right : socket A t name.2 .dupNeg j <;>
    simp [BindingChoice.binding,rows,left,right,nonempty,List.mem_filter,SourceEventCells.mem_pairs,
      use_iff,inside_iff,and_assoc]

/-- The finite source pairs selected by these trees are exactly the
    occupied cells on any Lamping graph matching this source contraction. -/
theorem occupancy {N B W : Type} [Lamping.Graph.FiniteNames N] [Lamping.Graph.FiniteNames B]
    [Lamping.Graph.FiniteNames W] (g : Lamping.Graph.Net Lamping.AG.signature N B W) (root : B)
    (matching : Lamping.AG.Matches g root (LampingProjection.encode u.erase))
    (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) (named : key r p n = some name)
    (redex : subtermAt t w.cut = some (.app (.lam w.body) w.arg)) (fire : step (initial t) w.cut = some u) :
    BindingChoice.binding (rows A t name w) i j ↔
      LampingForkIncidence.Occupied g root (initial t) u r p n w.cut w.owner w.body w.arg i j := by
  obtain ⟨pos,neg⟩ := ProducerBindingTransport.key_iff.mp named
  rw [rows_binding,← native_socket ct pre pos,← native_socket ct pre neg]
  constructor
  · rintro ⟨left,right,use,inside,hp,hn,atUse,own,sees⟩
    exact ⟨use,inside,_,atUse,own,(LampingForkIncidence.first_cell g root matching fire redex own atUse hp hn).mpr
      ⟨rfl,sees⟩⟩
  · rintro ⟨use,inside,binder,atUse,own,cell⟩
    obtain ⟨left,right,hp,hn,bound⟩ := cell
    exact ⟨left,right,use,inside,hp,hn,atUse,own,
      ((LampingForkIncidence.first_cell g root matching fire redex own atUse hp hn).mp ⟨left,right,hp,hn,bound⟩).2⟩

private theorem rows_total (keeps : PreservesBinding (BindingChoice.binding (rows A t name w)) d) :
    ∀ i j, (rows A t name w i j).isSome = true := by
  have diag (i : Bool) := rows_binding.mp ((keeps i i).mp (by cases d <;> cases i <;> rfl))
  intro i j
  obtain ⟨left,_,_,_,hp,_⟩ := diag i
  obtain ⟨_,right,_,_,_,hn,_⟩ := diag j
  simp [rows,hp,hn]

/-- The executable query agrees in both directions with the graph
    certificate for its own window. Its input has no physical state. -/
theorem query_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (named : key r p n = some name) (hit : window A t name.1 = some w) :
    query A t name = some d ↔ Realized t r p n w.cut w.owner w.body w.arg d := by
  have redex := window_redex hit
  simp only [query,hit,Option.bind_eq_bind,Option.bind_some,BindingChoice.select_eq_some_iff]
  constructor
  · rintro ⟨_,selects⟩
    have atCut := (CompiledForkBeta.initial_subtree t w.cut).trans (congrArg _ redex)
    obtain ⟨u,fire⟩ := CompiledForkBeta.step_here atCut
    obtain ⟨g,schemas,_,trace,matching⟩ := LampingProjection.realize_first ct fire
    exact ⟨u,g,schemas,fire,trace,matching,fun c => by
      simpa only [PreservesBinding,← occupancy _ _ matching ct pre named redex fire] using selects c⟩
  · rintro ⟨u,g,_,fire,_,matching,selects⟩
    have cert (c) : PreservesBinding (BindingChoice.binding (rows A t name w)) c ↔ c = d := by
      simpa only [PreservesBinding,← occupancy _ _ matching ct pre named redex fire] using selects c
    exact ⟨rows_total ((cert d).mpr rfl),cert⟩

/-- On both recognized classes the same source-only query reproduces the
    public partial reference, with arbitrary native and source schedules. -/
theorem recognized (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (named : key r p n = some name)
    (covered : (SpreadCopyMeeting.locate r p n).isSome ∨ (SpreadCopyCrossing.locate r p n).isSome) :
    query A t name = SpreadCopyPairingSpec.query ann comm r p n := by
  rcases covered with meeting | crossing
  · obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp meeting
    exact ((query_iff ct pre named (at_meeting ct pre named hm)).mpr (LampingForkIncidence.meeting_reference ct pre hm)).trans
      (((SpreadCopyPairingSpec.query_iff ct pre).mpr (.inl ⟨rfl,meeting⟩)).symm)
  · obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp crossing
    exact ((query_iff ct pre named (at_crossing ct pre named hm)).mpr (LampingForkIncidence.crossing_reference ct pre hm)).trans
      (((SpreadCopyPairingSpec.query_iff ct pre).mpr (.inr ⟨rfl,crossing⟩)).symm)

/-- Substitute the name-only test into the public reference exactly where
    the window has been justified. The public fallback remains explicit. -/
def lookup (A : Placement) (t : Term) (ann : SpreadCopyMeeting.Site → SpreadCopyDevelopment.Probe)
    (comm : SpreadCopyCrossing.Site → SpreadCopyCrossing.Probe) (r : RefState) (p n : Nat) : Option Bool :=
  match key r p n with
  | some name =>
    if (SpreadCopyMeeting.locate r p n).isSome ∨ (SpreadCopyCrossing.locate r p n).isSome then query A t name
    else none
  | none => SpreadCopyPairingSpec.query ann comm r p n

theorem lookup_eq (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    lookup A t ann comm r p n = SpreadCopyPairingSpec.query ann comm r p n := by
  cases named : key r p n with
  | none => simp [lookup,named]
  | some name =>
    simp only [lookup,named]
    split
    · exact recognized ct pre named (by assumption)
    · apply Option.ext
      intro d
      rw [SpreadCopyPairingSpec.query_iff ct pre]
      simp_all

theorem answers_iff (rest : Paired) (o : Oracle) :
    Answers (LampingForkIncidence.extendMeaning rest) o ↔
      ∀ {r p n A t k}, t.Closed → Schedule.Steps (RefStep o) k (refInit A t) r →
        HistoryOracle.LiveFan r p n →
        match lookup A t ann comm r p n with
        | some d => o r p n = d
        | none => (o r p n = true ↔ rest r p n) := by
  rw [LampingForkIncidence.answers_iff (left := ann) (right := comm)]
  constructor <;> intro answers r p n A t k ct pre live
  · rw [lookup_eq ct pre]
    exact answers ct pre live
  · simpa only [lookup_eq ct pre] using answers ct pre live

end S8S10.PortOrigin.LampingNamedWindow
