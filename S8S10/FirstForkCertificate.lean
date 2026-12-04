import S8S10.FirstForkBinding
import S8S10.LampingSourceRealization

namespace S8S10.PortOrigin.FirstForkCertificate

open Lamping
open Source (Addr subtermAt)
open FiniteSourceHistory (initial step run)
open GroupedLambdaSockets (At locate read reports cells unique)
open FirstForkBinding (Event object sockets)
open Compiler.CompiledForks (rootLookup)
open GroupedSocketDomain (Along)
open LampingProjection (encode AccessBinds)
open LampingCheckpointWires (seed after inputWire)
open GroupedRequestMachine (rootRequest)
open LambdaSocketRows (marks)
variable {id : Nat}

private theorem no_initial (e : Event A t id d q cut inner actual payload s)
    (found : locate t (initial t) (sockets q cut inner) i = some rs) : False := by
  obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp found
  let ax := GroupedSocketBirth.axis q (.source (object cut inner))
  change (ax.get i).mapM (GroupedLambdaSockets.piece t (initial t) ax) = some rs at go
  obtain ⟨v,hv⟩ := CompiledForkCells.populated (CompiledForkCells.valid_lookup e.fork) i
  have pop : FirstForkSockets.ticket d (object cut inner) v ∈ ax.get i := (FirstForkSockets.member e.fork e.req).mpr ⟨v,hv,rfl⟩
  cases ls : ax.get i with
  | nil => rw [ls] at pop; cases pop
  | cons p ps =>
    have mem : p ∈ ax.get i := ls ▸ .head _
    rw [ls,List.mapM_cons] at go
    obtain ⟨r,got,_⟩ := Option.bind_eq_some_iff.mp go
    obtain ⟨⟨a,m,b⟩,pick,_⟩ := GroupedSocketDomain.splitPiece got
    obtain ⟨_,shape,test⟩ := GroupedSocketDomain.shell_iff.mp
      (show (a,m,b) ∈ _ from (GroupedSocketDomain.unique_iff.mp pick).symm ▸ List.mem_cons_self)
    have root : RepeatedSource.markAt (initial t) a = some m := by
      simpa using (DynamicBinderPorts.under shape []).trans (show RepeatedSource.markAt (.lam m b) [] = some m from rfl)
    have cap := SourceWordLength.start t _ (SourceMarkWords.word_mem root)
    simp only [SourceMarkWords.code,List.length_append,List.length_singleton] at cap
    obtain ⟨w,hw,eq⟩ := (FirstForkSockets.member e.fork e.req).mp mem
    rw [eq] at test
    have ok := (FirstBetaSocketLookup.accepts_single (FirstForkSockets.ticket_bound e.fork e.req hw)
      (show m.copies.length ≤ 1 by omega)).mp test
    rw [ok] at cap
    simp at cap

/-- The singleton script has no earlier window from which an alternative answer could be read. -/
theorem at_iff (e : Event A t id d q cut inner actual payload s) :
    At t (sockets q cut inner) [cut] i a ↔ ∃ rs, locate t s (sockets q cut inner) i = some rs ∧ read rs s = some a := by
  constructor
  · rintro ⟨pre,tail,u,rs,eq,go,loc,hit⟩
    cases pre with
    | nil => cases go; exact (no_initial e loc).elim
    | cons p ps =>
      have hh := List.cons.inj eq
      obtain rfl := hh.1
      have nil := List.append_eq_nil_iff.mp hh.2.symm
      rcases nil with ⟨rfl,rfl⟩
      obtain rfl : s = u := by simpa [run,e.fire] using go
      exact ⟨rs,loc,hit⟩
  · rintro ⟨rs,loc,hit⟩
    exact ⟨[cut],[],s,rs,rfl,by simp [run,e.fire],loc,hit⟩

theorem cell_iff (found : locate t s k i = some rs) (read_ : read rs s = some (ans i)) :
    BindingChoice.binding (cells ans) i j ↔ ∃ h, GroupedSocketDomain.Wire t s k i j h := by
  simp only [BindingChoice.binding,cells,Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem,
    List.mem_flatMap,marks,List.mem_map]
  constructor
  · rintro ⟨_,a,ha,h,hh,rfl⟩
    exact ⟨h,(GroupedSocketDomain.group_iff found read_).mp ⟨a,ha,hh⟩⟩
  · rintro ⟨h,wire⟩
    obtain ⟨a,ha,hh⟩ := (GroupedSocketDomain.group_iff found read_).mpr wire
    exact ⟨_,a,ha,h,hh,rfl⟩

theorem select_rows (e : Event A t id d q cut inner actual payload s)
    (used : subtermAt payload inside = some (.var (inside.count .body)))
    (all : ∀ i, At t (sockets q cut inner) [cut] i (ans i)) : BindingChoice.select (cells ans) = some true := by
  apply BindingChoice.select_by_occupancy _ (fun _ _ => rfl)
  intro i j
  obtain ⟨rs,found,read_⟩ := (at_iff e).mp (all i)
  rw [cell_iff found read_,Patch.supports_ann,beq_iff_eq]
  exact ⟨fun ⟨_,wire⟩ => FirstForkBinding.diagonal e wire,fun eq => eq ▸ FirstForkBinding.occupied e used i⟩

/-- A graph reached by a real Flatency trace exposes the specified beta and
    supplies all variable-to-binder paths for the whole observed table at once. -/
theorem checkpoint (ct : t.Closed) (fire : step (initial t) cut = some s) :
    ∃ (g : AG.ActualNet (AG.Boundary (encode t))) (ss : List AG.Schema),
      LampingProjection.FirstExposure (encode t) (cut.map LampingProjection.direction) g ss ∧
      AG.GraphTrace (AG.ActualNet.initial (encode t)) g ss ∧
      ∀ rs a, Along (SocketRowLamping.Read (seed s (AccessBinds g.net (.inl ())))) rs a ↔ read rs s = some a := by
  obtain ⟨g,ss,expose,trace,match_⟩ := LampingProjection.realize_first ct fire
  have ran : run (initial t) [cut] = some s := by simp [run,fire]
  have eq : seed s (AccessBinds g.net (.inl ())) = after (inputWire t) (initial t) [cut] := by
    funext x b
    apply propext
    let p : VariablePortReference.Ports := ⟨⟨[x],[]⟩,⟨[x],[]⟩⟩
    have mem : p.contains false false x := ⟨by simp [p,Branches.get],by simp [p,Branches.get]⟩
    have graph := LampingCheckpointWires.input_cell (x := x) (b := b) (i := false) (j := false) ct ran p
    have term := VariablePortReference.mem_cell (p := p) (s := s) (i := false) (j := false) (x := x) (b := b)
    simpa only [mem,true_and,seed,LampingProjection.accessBinds_iff _ _ match_,VariablePortReference.owner_iff ran] using term.symm.trans graph
  refine ⟨g,ss,expose,trace,fun rs a => ?_⟩
  rw [eq]
  exact GroupedSocketDomain.map_iff (fun row z => SocketRowLamping.initial_read (row := row) (a := z) ct ran) rs a

/-- A single reachable indexed graph witnesses all rows, with the same
    multiplicities and order as the source read. Coverage also holds for
    unused binders. Only the patch conclusion needs a bound occurrence. -/
theorem witnessed (ct : t.Closed) (e : Event A t id d q cut inner actual payload s) :
    ∃ (g : AG.ActualNet (AG.Boundary (encode t))) (ss : List AG.Schema),
      LampingProjection.FirstExposure (encode t) (cut.map LampingProjection.direction) g ss ∧
      AG.GraphTrace (AG.ActualNet.initial (encode t)) g ss ∧
      ∃ (rs : Bool → List LambdaSocketRows.Row) (ans : Bool → List LambdaSocketRows.Answer),
        (∀ i, locate t s (sockets q cut inner) i = some (rs i) ∧ read (rs i) s = some (ans i) ∧
          Along (SocketRowLamping.Read (seed s (AccessBinds g.net (.inl ())))) (rs i) (ans i)) ∧
        (∀ v, subtermAt payload v = some (.var (v.count .body)) → BindingChoice.select (cells ans) = some true) := by
  obtain ⟨g,ss,ex,trace,check_⟩ := checkpoint ct e.fire
  obtain ⟨q',s',qr,fire,windows⟩ := FirstForkSockets.windows e.fork e.atFn e.redex e.lam
  cases Option.some.inj (qr.symm.trans e.req)
  cases Option.some.inj (fire.symm.trans e.fire)
  have ran : run (initial t) [cut] = some s := by simp [run,fire]
  let rs := fun i => (windows i).choose
  have loc := fun i => (windows i).choose_spec
  let defined_ := fun i => GroupedSocketTotality.read_defined ct ran (loc i)
  let ans := fun i => (defined_ i).choose
  have reads := fun i => (defined_ i).choose_spec
  refine ⟨g,ss,ex,trace,rs,ans,fun i => ⟨loc i,reads i,(check_ _ _).mpr (reads i)⟩,?_⟩
  exact fun _ used => select_rows e used fun i => (at_iff e).mpr ⟨rs i,loc i,reads i⟩

theorem native_ann (ct : t.Closed) (fork : rootLookup A t id = some d)
    (atFn : d.owner = cut ++ [.fn]) (redex : subtermAt t cut = some (.app (.lam d.body) actual))
    (lam : subtermAt actual inner = some (.lam payload))
    (used : subtermAt payload inside = some (.var (inside.count .body)))
    (lhs : FrozenSocketOrigins.locate g l = some (.object (.node .lam (.source (object cut inner)))))
    (rhs : FrozenSocketOrigins.locate g r = some orig)
    (moving : orig.request = rootRequest A t id) :
    let k := GroupedSocketBirth.pair l r
    (∃ w, reports GroupedSocketLamping.Graph t g k [cut] w) ∧
    (∀ w, reports GroupedSocketLamping.Graph t g k [cut] w → BindingChoice.select w = some true) := by
  obtain ⟨w,_,graph⟩ := FirstForkSockets.reports ct fork atFn redex lam lhs rhs moving
  refine ⟨⟨w,graph⟩,?_⟩
  intro out report
  obtain ⟨q,s,req,fire,_⟩ := FirstForkSockets.windows fork atFn redex lam
  have e : Event A t id d q cut inner actual payload s := ⟨fork,req,atFn,redex,lam,fire⟩
  obtain ⟨k,ans,_,dec,_,all,rfl⟩ := (GroupedSocketLamping.reports_iff ct).mp report
  cases Option.some.inj (dec.symm.trans (GroupedSocketBirth.native lhs rhs (moving.trans req)))
  exact select_rows e used all

end S8S10.PortOrigin.FirstForkCertificate
