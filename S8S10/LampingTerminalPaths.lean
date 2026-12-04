import S8S10.KeyedRootPaths
import S8S10.NormalInputReadback

namespace S8S10.PortOrigin.LampingTerminalPaths

open Lamping
open LampingProjection (encode project LampingResult lampingResult_iff)
open LineageRootObservation (Cursor read)
open KeyedRootPaths (probe read_iff_paths)

def rootCursor (K : Type) : Cursor K := ⟨[],fun _ => [],.pin 0⟩

/-- All observations come from one Lamping graph. The physical probe has
    its own environment and fan records. Each path gets its own finite run. -/
def Covers {K B : Type} [DecidableEq K] [Graph.FiniteNames B]
    (native : Net Tag) (keys : Nat → Option K) (c : Cursor K) (g : AG.ActualNet B) (root : B) : Prop :=
  ∀ (access : AG.RootAccess g.net root) shape, AG.Observes g.net access.val shape →
    ∃ k, probe native keys k c (AG.accessWord g.net access.val) = some shape

theorem covers_iff_read {K B : Type} [DecidableEq K] [Graph.FiniteNames B]
    {g : AG.ActualNet B} {root : B} {keys : Nat → Option K} {c : Cursor K}
    (matching : AG.Matches g.net root (encode v)) :
    Covers native keys c g root ↔ ∃ k, read native keys k c = some v := by
  rw [read_iff_paths]
  constructor
  · intro cover p sub found
    let pos : Lambda.Position (encode v) := ⟨p,Option.isSome_iff_exists.mpr ⟨_,found⟩⟩
    obtain ⟨access,word,other,atNode,seen⟩ := AG.Matches.observation g.net matching pos
    change AG.accessWord g.net access.val = p at word
    obtain rfl : other = sub := Option.some.inj (atNode.symm.trans found)
    exact word ▸ cover access _ seen
  · intro paths access shape seen
    obtain ⟨f,corr,_⟩ := matching
    obtain ⟨word,node,found,observed⟩ := corr access
    exact (AG.Observes.unique g.net observed seen) ▸ word ▸ paths _ node found

/-- On a covered graph, every path observation agrees in both directions,
    including failed addresses and incorrect binder indices. -/
theorem exact_paths {K B : Type} [DecidableEq K] [Graph.FiniteNames B] {g : AG.ActualNet B}
    {root : B} {keys : Nat → Option K} {c : Cursor K} (matching : AG.Matches g.net root (encode v))
    (cover : Covers native keys c g root) (p : Lambda.Path) (shape : AG.AccessShape) :
    (∃ j, probe native keys j c p = some shape) ↔
      ∃ access : AG.RootAccess g.net root, AG.accessWord g.net access.val = p ∧ AG.Observes g.net access.val shape := by
  constructor
  · rintro ⟨j,hit⟩
    obtain ⟨k,whole⟩ := (covers_iff_read matching).mp cover
    have hi := KeyedRootPaths.probe_mono hit (Nat.le_max_left j k)
    rw [KeyedRootPaths.probe_of_read (LineageRootObservation.read_mono whole (Nat.le_max_right j k))] at hi
    obtain ⟨node,found,rfl⟩ := Option.map_eq_some_iff.mp hi
    exact (LampingProjection.rootDescribes_iff matching).mpr rfl p node found
  · rintro ⟨access,rfl,seen⟩
    exact cover access _ seen

/-- The proposed owner is a syntax address. Its de Bruijn distance must
    be reported by the cursor at the queried variable. -/
def Binds {K : Type} [DecidableEq K] (native : Net Tag) (keys : Nat → Option K)
    (c : Cursor K) (v owner : Source.Addr) : Prop :=
  ∃ rest, v = owner ++ .body :: rest ∧
    ∃ k, probe native keys k c (v.map LampingProjection.direction) = some (.var (rest.count .body))

theorem binds_iff {K B : Type} [DecidableEq K] [Graph.FiniteNames B] {g : AG.ActualNet B}
    {root : B} {keys : Nat → Option K} {c : Cursor K} (matching : AG.Matches g.net root (encode t))
    (cover : Covers native keys c g root) :
    Binds native keys c v b ↔ LampingProjection.AccessBinds g.net root v b := by
  constructor
  · rintro ⟨rest,split,hit⟩
    obtain ⟨access,word,seen⟩ := (exact_paths matching cover _ _).mp hit
    exact ⟨access,rest,split,word,seen⟩
  · rintro ⟨access,rest,split,word,seen⟩
    exact ⟨rest,split,(exact_paths matching cover _ _).mpr ⟨access,word,seen⟩⟩

/-- A certificate is a finite reachable reference graph. Its construction
    requires neither a chosen source result nor any native-to-Lamping node map. -/
def Certificate {K : Type} [DecidableEq K] (t : Term) (native : Net Tag) (keys : Nat → Option K) :=
  ∃ g schemas, AG.GraphTrace (AG.ActualNet.initial (Lambda.Labelled.initLabels (encode t)).erase) g schemas ∧
    Covers native keys (rootCursor K) g (.inl ())

theorem matching_result (closed : t.Closed) (nf : t.NormalFormOf v) :
    ∃ g schemas, AG.GraphTrace (AG.ActualNet.initial (Lambda.Labelled.initLabels (encode t)).erase) g schemas ∧
      AG.Matches g.net (.inl ()) (encode v) := by
  obtain ⟨_,g,schemas,trace,paths⟩ := (LampingProjection.normalFormOf_iff_root_accesses closed).mp nf
  obtain ⟨_,_,_,_,_,_,_,_,matching,_⟩ := project closed g trace
  exact ⟨g,schemas,trace,(LampingProjection.rootDescribes_iff matching).mp paths ▸ matching⟩

/-- A closed source already in beta-normal form needs no upstream rewrite.
    Every placement and every terminal native prefix covers its initial
    Lamping graph, with arbitrary keys defined on the negative fans. -/
theorem normal_input {K : Type} [DecidableEq K] (keys : Nat → Option K)
    (closed : t.Closed) (normal : t.normal = true)
    (pre : Schedule.Steps (RefStep o) n (refInit A t) r) (halt : Schedule.Terminal (RefStep o) r)
    (available : ∀ i, (i,.dupNeg) ∈ r.net.nodes → keys i ≠ none) :
    Covers r.net keys (rootCursor K) (AG.ActualNet.initial (encode t)) (.inl ()) := by
  have matching := AG.encode_closed_matches (encode t) ((LampingProjection.index_scoped t 0).mpr closed) 0
  apply (covers_iff_read (g := AG.ActualNet.initial (encode t)) matching).mpr
  obtain ⟨k,readT⟩ := (NormalInputReadback.terminal_iff closed normal pre halt).mpr rfl
  refine ⟨k,?_⟩
  rw [FanFreeReadback.finite_read keys (fun _ live =>
    (ConservativeCopyBound.normal_node_tags closed normal pre live).2.1 rfl) available]
  exact readT

/-- On a native whole-net halt, root demand forces a successful keyed read
    to be beta-normal. Even a reducible Lamping witness in the certificate
    is thus excluded by the actual paths. No source NF premise is needed. -/
theorem halt_iff {K : Type} [DecidableEq K] (keys : Nat → Option K)
    (closed : t.Closed) (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
    (halt : Schedule.Terminal (RefStep o) r) :
    Certificate t r.net keys ↔ ∃ v k, read r.net keys k (rootCursor K) = some v ∧ t.NormalFormOf v := by
  constructor
  · rintro ⟨g,schemas,trace,cover⟩
    obtain ⟨_,_,u,_,_,_,_,reduces,matching,_⟩ := project closed g trace
    obtain ⟨k,seen⟩ := (covers_iff_read matching).mp cover
    obtain ⟨phase⟩ := DemandPhase.reachable closed pre
    exact ⟨_,k,seen,reduces,KeyedTerminalNormal.normal_of_hot phase
      ((ref_terminal_iff o r).mp halt) phase.pin seen⟩
  · rintro ⟨v,k,seen,nf⟩
    obtain ⟨g,schemas,trace,matching⟩ := matching_result closed nf
    exact ⟨g,schemas,trace,(covers_iff_read matching).mpr ⟨k,seen⟩⟩

def referenceKeys (r : RefState) : Nat → Option Lineage.Request :=
  fun n => (LineageRootObservation.requests? r).bind (fun book => LineageRootObservation.keyAt book n)

private theorem reference_reads (closed : t.Closed) (pre : Schedule.Steps (RefStep o) n (refInit A t) r) :
    LineageRootObservation.observation.denotes r v ↔
      ∃ k, read r.net (referenceKeys r) k (rootCursor _) = some v := by
  have init := LineageRootObservation.input_of_steps closed pre
  unfold referenceKeys
  simp [LineageRootObservation.observation,LineageRootObservation.atFuel,
    LineageRootObservation.requests?,init,rootCursor]

/-- For the existing lineage reader the public soundness obligation is
    equivalent to path coverage on every halt. The all-LAPP obligation then
    only asks for a halt, since source confluence fixes its result. -/
theorem referenceAdequate_iff (meaning : Paired) (o : Oracle) :
    ReferenceAdequate meaning o LineageRootObservation.observation ↔ Answers meaning o ∧
      (∀ {A t n r}, t.Closed → Schedule.Steps (RefStep o) n (refInit A t) r →
        Schedule.Terminal (RefStep o) r → Certificate t r.net (referenceKeys r)) ∧
      (∀ {t}, t.Closed → (∃ v, LampingResult t v) → ∃ n r,
        Schedule.Steps (RefStep o) n (refInit allLAPP t) r ∧ Schedule.Terminal (RefStep o) r) := by
  constructor
  · intro base
    refine ⟨base.answers,?_,?_⟩
    · intro A t n r closed pre halt
      obtain ⟨v,readV,nf⟩ := base.sound closed pre halt
      obtain ⟨k,seen⟩ := (reference_reads closed pre).mp readV
      exact (halt_iff _ closed pre halt).mpr ⟨v,k,seen,nf⟩
    · rintro t closed ⟨v,result⟩
      obtain ⟨n,r,pre,halt,_⟩ := base.frozenComplete closed ((lampingResult_iff closed).mp result)
      exact ⟨n,r,pre,halt⟩
  · rintro ⟨answers,paths,frozen⟩
    have sound {A t n r} (closed : t.Closed) (pre : Schedule.Steps (RefStep o) n (refInit A t) r)
        (halt : Schedule.Terminal (RefStep o) r) :
        ∃ v, LineageRootObservation.observation.denotes r v ∧ t.NormalFormOf v := by
      obtain ⟨v,k,seen,nf⟩ := (halt_iff _ closed pre halt).mp (paths closed pre halt)
      exact ⟨v,(reference_reads closed pre).mpr ⟨k,seen⟩,nf⟩
    refine { answers := answers, sound := sound, frozenComplete := ?_ }
    intro t v closed nf
    obtain ⟨n,r,pre,halt⟩ := frozen closed ⟨v,(lampingResult_iff closed).mpr nf⟩
    obtain ⟨w,readW,normal⟩ := sound closed pre halt
    exact ⟨n,r,pre,halt,normal.unique nf ▸ readW⟩

end S8S10.PortOrigin.LampingTerminalPaths
