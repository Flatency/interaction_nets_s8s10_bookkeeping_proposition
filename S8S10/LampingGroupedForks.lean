import S8S10.LampingPortAncestry
import S8S10.GroupedForkSearch
import S8S10.LampingReferenceTraces

namespace S8S10.PortOrigin.LampingGroupedForks

open Lamping Lambda.Labelled
open LampingProjection (encode)
open LampingReferencePaths (SourceView Observed Permits)
open GroupedForkRead (Window Located)
open ForkChildReference (Proposal)
open CompilerForkPath (arm)
open FiniteSourceHistory (initial step)

variable {t : Term}

private def parentReady (g : Net Tag) : SocketCausality.Tree → Bool
  | .input _ => false
  | .output _ _ _ n => (DynamicBinderPorts.decode g n).isSome

/-- A necessary shape check for the two existing source views. It only
    examines the producers. Source terms and graph exposure fuel are absent. -/
def ready (g : Net Tag) (k : ProducerBindingTransport.Key) : Bool :=
  (LampingPrefixSearch.requests g k).isSome &&
    ((DynamicBinderPorts.decode g k.1).isSome || parentReady g k.1)

private theorem resume_requests (hit : LampingRebasedHistory.resume t pre post g key = some st) :
    (LampingPrefixSearch.requests g key).isSome := by
  obtain ⟨_,_,_,_,_,_,stage⟩ := LampingRebasedHistory.resume_spec hit
  obtain ⟨ev,found,_⟩ := Option.bind_eq_some_iff.mp stage
  obtain ⟨_,ok,_⟩ := LampingPrefixSearch.event_words found
  simp [ok]

/-- Even an unresolved port table requires a pair of underlying source
    requests. This prerequisite does not depend on any cell being occupied. -/
theorem source_requests (view : SourceView t r p n xs u) :
    (ProducerBindingTransport.key r p n).any (fun k => (LampingPrefixSearch.requests r.initialNet k).isSome) := by
  rcases view with ⟨key,_,_,_,named,_,ran,_,_⟩ | ⟨key,_,_,_,named,_,origin,_,_⟩
  · simp [named,resume_requests ran]
  · obtain ⟨_,ran,_⟩ := LampingForkEndpoint.audited_prefix origin
    simp [named,resume_requests ran]

private theorem positive_shape (hit : LampingProducerPorts.positive g s tree i = some pos) :
    (DynamicBinderPorts.decode g tree).isSome || parentReady g tree := by
  cases direct : DynamicBinderPorts.decode g tree with
  | some => simp
  | none =>
    cases tree with
    | input obj => simp [LampingProducerPorts.positive,direct] at hit
    | output a slot left right =>
      cases parent : DynamicBinderPorts.decode g right with
      | some => simp [parentReady,parent]
      | none =>
        simp only [LampingProducerPorts.positive,direct,parent,Option.bind_eq_bind,Option.bind_none] at hit
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨⟨side,col,order⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
        cases side with
        | false => contradiction
        | true =>
          obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨tag,_,h⟩ := Option.bind_eq_some_iff.mp h
          cases tag <;> contradiction

private theorem inputs (view : SourceView t r p n xs u) (cell : xs i j = some ws) :
    ∃ key, ProducerBindingTransport.key r p n = some key ∧ ready r.initialNet key = true := by
  rcases view with ⟨key,pre,post,st,named,_,ran,rfl,_⟩ | ⟨key,pre,post,st,named,_,origin,rfl,_⟩
  · obtain ⟨⟨⟨_,s⟩,_,z⟩,_,tail⟩ := Option.bind_eq_some_iff.mp cell
    obtain ⟨pos,hit,_⟩ := Option.bind_eq_some_iff.mp tail
    exact ⟨key,named,Bool.and_eq_true_iff.mpr ⟨resume_requests ran,positive_shape hit⟩⟩
  · obtain ⟨old,ran,_⟩ := LampingForkEndpoint.audited_prefix origin
    obtain ⟨tag,_,tail⟩ := Option.bind_eq_some_iff.mp cell
    cases tag with
    | fork f =>
      obtain ⟨pos,hit,_⟩ := Option.bind_eq_some_iff.mp tail
      exact ⟨key,named,Bool.and_eq_true_iff.mpr ⟨resume_requests ran,positive_shape hit⟩⟩
    | _ => contradiction

theorem observed_ready (seen : Observed ct r p n xs a b) :
    ((ProducerBindingTransport.key r p n).any (ready r.initialNet)) = true := by
  obtain ⟨u,view,graph,read⟩ := seen
  obtain ⟨_,_,levels⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨j,ws,cell,_⟩ := LampingPortAgreement.occupied_on_each_arm levels false
  obtain ⟨key,named,ok⟩ := inputs view cell
  simp [named,ok]

/-- A compiler fork with a non-singleton arm cannot be represented by
    the two individual use marks of the older decoder. -/
theorem grouped_input (group : SocketCausality.groups g (.input (.fork owner divider)) side = some uses)
    (many : uses.length ≠ 1) : DynamicBinderPorts.decode g (.input (.fork owner divider)) = none := by
  cases h : DynamicBinderPorts.decode g (.input (.fork owner divider)) with
  | none => rfl
  | some tag =>
    obtain ⟨ls,hl,tail⟩ := Option.bind_eq_some_iff.mp h
    cases ls with
    | nil => contradiction
    | cons x rest =>
      cases rest with
      | cons => contradiction
      | nil =>
        obtain ⟨rs,hr,tail⟩ := Option.bind_eq_some_iff.mp tail
        cases rs with
        | nil => contradiction
        | cons y rest =>
          cases rest with
          | cons => contradiction
          | nil =>
            cases side <;> simp_all

/-- The omission affects both the original contact and a newborn front
    whose parent crossed this fork. No bound on source expansions is used. -/
theorem grouped_blind (group : SocketCausality.groups g (.input (.fork owner divider)) side = some uses)
    (many : uses.length ≠ 1) (base : r.initialNet = g) (named : ProducerBindingTransport.key r p n = some k)
    (use : k.2 = .input (.fork owner divider) ∨ ∃ slot parent,
      k.1 = .output (actionOf .dupPos .dupNeg false) slot parent (.input (.fork owner divider))) :
    ¬ Observed ct r p n xs a b := by
  have absent := grouped_input group many
  intro seen
  have ok := observed_ready seen
  rw [named,Option.any_some,base] at ok
  obtain ⟨req,pos⟩ := Bool.and_eq_true_iff.mp ok
  rcases use with neg | ⟨slot,parent,eq⟩
  · cases mov : LampingProducerPorts.movingBinder g k.1 <;>
      simp [LampingPrefixSearch.requests,mov,neg,absent] at req
  · rw [eq] at pos
    have blocked (y : SocketCausality.Tree) (missing : DynamicBinderPorts.decode g y = none) :
        let tree := SocketCausality.Tree.output (actionOf .dupPos .dupNeg false) slot parent y
        ((DynamicBinderPorts.decode g tree).isSome || parentReady g tree) = false := by
      cases old : DynamicBinderPorts.decode g parent <;> simp [parentReady,DynamicBinderPorts.decode,old,missing,actionOf]
    rw [blocked _ absent] at pos
    contradiction

/-- Independent leaf and owner proposals. The second copy may come
    from any use in either arm of the outer fork. -/
def ownerAt (cut : Source.Addr) (m : Proposal) (v : Source.Addr) := cut ++ (v ++ m.owner)
def leafAt (cut : Source.Addr) (m : Proposal) (v q : Source.Addr) := ownerAt cut m v ++ .body :: q

theorem lexical (win : Window m s cut) (fire : step s cut = some u)
    (hv : v ∈ arm m.outer.origin i) (hw : w ∈ arm m.outer.origin k) (hq : q ∈ arm m.inner.origin j) :
    Source.binderAt u.erase (leafAt cut m v q) = some (ownerAt cut m w) ↔ v = w :=
  (CopiedSourceBinder.event fire win.redex (win.columns j q hq).1 (win.rows i v hv).1
    (win.rows k w hw).1 (win.rows i v hv).2 (win.rows k w hw).2 (win.columns j q hq).2 win.binder).1

theorem source_ownership (win : Window m s cut) (fire : step s cut = some u)
    (history : History ps seed dst) (closed : Lambda.Closed seed.erase) (endAt : dst.erase = encode u.erase)
    (hv : v ∈ arm m.outer.origin i) (hw : w ∈ arm m.outer.origin k) (hq : q ∈ arm m.inner.origin j) :
    LampingResidualBinding.fromSource history (leafAt cut m v q) (ownerAt cut m w) ↔ v = w :=
  (LampingResidualBinding.fromSource_iff history closed endAt).trans (lexical win fire hv hw hq)

/-- One reachable Lamping graph for all four groups and all rival owners.
    The initial marked redex and its finite replay come from the native
    producer geometry. No graph or binding table is supplied by the caller. -/
theorem graph (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (loc : Located r p n t m) :
    ∃ u, step (initial t) m.cut = some u ∧
      ∃ (target : AG.ActualNet (AG.Boundary (encode t))) (fs : List AG.Schema),
        AG.GraphTrace (AG.ActualNet.initial (encode t)) target fs ∧ AG.Matches target.net (.inl ()) (encode u.erase) ∧
        ∀ i j k v w q, v ∈ arm m.outer.origin i → w ∈ arm m.outer.origin k → q ∈ arm m.inner.origin j →
          ((∃ es, LampingBindingCursor.LexicalLoop target.net (.inl ()) (leafAt m.cut m v q) (ownerAt m.cut m w) es) ↔ v = w) := by
  obtain ⟨win⟩ := GroupedForkRead.initial_window ct pre loc
  obtain ⟨u,fire⟩ := CompiledForkBeta.step_here win.redex
  obtain ⟨target,fs,_,trace,matching⟩ := LampingProjection.realize_first ct fire
  exact ⟨u,fire,target,fs,trace,matching,fun _ _ _ _ _ _ hv hw hq =>
    (LampingBindingCursor.binding_iff matching).symm.trans (lexical win fire hv hw hq)⟩

/-- Even a report obtained in a relocated window can be audited in one
    graph replayed from the original input. Each mark pair must come from
    the actual two port groups and its specific variable-to-lambda loop. -/
theorem reported_graph (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (reported : GroupedForkRead.Read t r p n moves table) :
    ∃ m, Located r p n t m ∧ ∃ (target : AG.ActualNet (AG.Boundary (encode t))) (fs : List AG.Schema),
      AG.GraphTrace (AG.ActualNet.initial (encode t)) target fs ∧
      ∀ i j mark, (∃ ws, table i j = some ws ∧ mark ∈ ws) ↔
        ∃ v q, v ∈ arm m.outer.origin i ∧ q ∈ arm m.inner.origin j ∧ mark = GroupedForkRead.wire m v q ∧
          ∃ es, LampingBindingCursor.LexicalLoop target.net (.inl ())
            (leafAt m.cut m v q) (ownerAt m.cut m v) es := by
  obtain ⟨m,loc,rfl⟩ := GroupedForkRead.value reported
  obtain ⟨_,_,target,fs,path,_,loops⟩ := graph ct pre loc
  refine ⟨m,loc,target,fs,path,?_⟩
  intro i j mark
  simp only [GroupedForkRead.cells,Option.some.injEq,exists_eq_left',List.mem_map,Prod.exists,SourceEventCells.mem_pairs]
  constructor
  · rintro ⟨v,q,⟨hv,hq⟩,rfl⟩
    exact ⟨v,q,hv,hq,rfl,(loops i j i v v q hv hv hq).mpr rfl⟩
  · rintro ⟨v,q,hv,hq,rfl,_⟩
    exact ⟨v,q,⟨hv,hq⟩,rfl⟩

/-- Include the established group reports among the reference constraints.
    A missing report supplies no equation; conflicting views remain visible. -/
def permits (ct : t.Closed) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  Permits ct r p n d ∧ ∀ ps xs, GroupedForkRead.Read t r p n ps xs → BindingChoice.select xs = some d

theorem permits_iff (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r) :
    permits ct r p n d ↔ Permits ct r p n d ∧ (GroupedForkSearch.answer r p n).all (· == d) := by
  unfold permits
  apply and_congr_right
  intro _
  cases h : GroupedForkSearch.answer r p n with
  | none =>
    simp only [Option.all_none,iff_true]
    intro ps xs seen
    have someBit := (GroupedForkSearch.answer_iff ct pre).mpr ⟨ps,xs,seen,GroupedForkRead.select ct pre seen⟩
    rw [h] at someBit
    contradiction
  | some b =>
    obtain ⟨ps,xs,seen,select⟩ := (GroupedForkSearch.answer_iff ct pre).mp h
    simp only [Option.all_some,beq_iff_eq]
    exact ⟨fun all => Option.some.inj (select.symm.trans (all ps xs seen)),fun eq ps xs witness => by
      have same := GroupedForkRead.agreement seen witness
      simpa [← same,← eq] using select⟩

theorem permits_same (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (other : Schedule.Steps (RefStep q) l (refInit A t) s)
    (live : HistoryOracle.LiveFan r p n) (live' : HistoryOracle.LiveFan s a b)
    (same : ProducerBindingTransport.Same r p n s a b) :
    permits ct r p n d ↔ permits ct s a b d := by
  have eq := GroupedForkSearch.valid.stable (RefState.source_of_steps ct pre) (RefState.source_of_steps ct other)
    ((RefState.initialNet_of_steps pre).trans (RefState.initialNet_of_steps other).symm) live live' same
  rw [permits_iff ct pre,permits_iff ct other,LampingReferencePaths.permits_same ct pre other same,eq]

theorem same_report (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (other : Schedule.Steps (RefStep q) l (refInit A t) s)
    (live : HistoryOracle.LiveFan r p n) (live' : HistoryOracle.LiveFan s a b)
    (same : ProducerBindingTransport.Same r p n s a b) :
    GroupedForkSearch.report r p n = GroupedForkSearch.report s a b := by
  obtain ⟨key,h,h'⟩ := same
  obtain ⟨pos,neg⟩ := ProducerBindingTransport.key_iff.mp h
  obtain ⟨pos',neg'⟩ := ProducerBindingTransport.key_iff.mp h'
  apply Option.ext
  intro rows
  rw [GroupedForkSearch.report_iff ct pre,GroupedForkSearch.report_iff ct other]
  exact exists_congr fun _ => GroupedForkRead.read_congr
    ((RefState.initialNet_of_steps pre).trans (RefState.initialNet_of_steps other).symm)
    live live' (pos.trans pos'.symm) (neg.trans neg'.symm)

/-- Optional specialization of the public Paired parameter. The remaining
    interpretation matters precisely where the compiler-group report is absent. -/
def withGroups (remaining : Paired) : Paired := fun r p n =>
  match GroupedForkSearch.answer r p n with
  | some bit => bit = true
  | none => remaining r p n

theorem answers_iff (remaining : Paired) (o : Oracle) :
    Answers (withGroups remaining) o ∧ LampingReferenceTraces.Respects o ↔
      ∀ {t A k r p n} (ct : t.Closed), Schedule.Steps (RefStep o) k (refInit A t) r →
        HistoryOracle.LiveFan r p n → permits ct r p n (o r p n) ∧
          (GroupedForkSearch.answer r p n = none → (o r p n = true ↔ remaining r p n)) := by
  constructor
  · rintro ⟨answers,paths⟩ t A k r p n ct pre live
    have bit := answers ct pre live
    rw [permits_iff ct pre]
    cases h : GroupedForkSearch.answer r p n with
    | none => exact ⟨⟨paths ct pre live,rfl⟩,fun _ => by simpa [withGroups,h] using bit⟩
    | some b =>
      have eq : o r p n = b := Bool.eq_iff_iff.mpr (by simpa [withGroups,h] using bit)
      exact ⟨⟨paths ct pre live,by simp [eq]⟩,by simp⟩
  · intro all
    constructor
    · intro r p n A t k ct pre live
      obtain ⟨allow,rest⟩ := all ct pre live
      have found := ((permits_iff ct pre).mp allow).2
      cases h : GroupedForkSearch.answer r p n with
      | none => simpa [withGroups,h] using rest h
      | some b =>
        have eq : b = o r p n := by simpa [h] using found
        simp [withGroups,h,eq]
    · intro t A k r p n ct pre live
      exact (all ct pre live).1.1

end S8S10.PortOrigin.LampingGroupedForks
