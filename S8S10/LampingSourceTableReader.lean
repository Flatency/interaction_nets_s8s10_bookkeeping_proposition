import S8S10.LampingContactBindingLoss
import S8S10.SourceTableProblem

namespace S8S10.PortOrigin.LampingSourceTableReader

open Lamping
open Source (Addr)
open FiniteSourceHistory (initial step run)
open Development (Marked Mark)
open ProducerBindingTransport (Key)
open LampingPrefixObservation (Stage)
open LampingProjection (address)
open LampingReferencePaths (SourceView)
open LampingContactReadings (Table)
open LampingRebasedHistory (resume)
open LampingForkEndpoint (FromHistory)
open LampingLinearPrefix (environment short)
open SourceMarkSubstitution (lift)

/-- Retain both actual source redex addresses used by the native port
    interpretation. The two addresses may coincide. -/
inductive Window (t : Term) (g : Net Tag) (key : Key) (pre post : List Lambda.Path) :
    Stage → Addr → Addr → Table → Prop where
  | producers {st a b} (built : resume t pre post g key = some st)
      (events : LampingJoinedPorts.events g st.before key = some ((a,st.left),(b,st.right))) :
      Window t g key pre post st a b (st.cells g key)
  | fork {st a b f} (built : FromHistory t pre post g key st)
      (left : LampingProducerPorts.event g st.before key.1 = some (a,st.left))
      (decoded : DynamicBinderPorts.decode g key.2 = some (.fork f))
      (right : LampingProducerPorts.binderEvent st.before f.owner = some (b,st.right)) :
      Window t g key pre post st a b (LampingForkSourceSquare.forkCells g key st)

private theorem producer_inputs (built : resume t pre post g key = some st) :
    ∃ env, run (initial t) ((pre ++ post).map address) = some (lift env st.before) ∧
      ∃ a b, LampingJoinedPorts.events g st.before key = some ((a,st.left),(b,st.right)) := by
  obtain ⟨raw,s,_,_,_,ran,stage⟩ := LampingRebasedHistory.resume_spec built
  obtain ⟨⟨⟨a,x⟩,⟨b,y⟩⟩,events,rest⟩ := Option.bind_eq_some_iff.mp stage
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨_,ran,a,b,events⟩

private theorem fork_inputs (built : FromHistory t pre post g key st) :
    ∃ env, run (initial t) ((pre ++ post).map address) = some (lift env st.before) ∧
      ∃ a b f, LampingProducerPorts.event g st.before key.1 = some (a,st.left) ∧
        DynamicBinderPorts.decode g key.2 = some (.fork f) ∧
        LampingProducerPorts.binderEvent st.before f.owner = some (b,st.right) := by
  obtain ⟨raw,s,head,restore,tail,stage⟩ := built
  obtain ⟨a,x,f,b,y,_,_,left,decoded,right,_,_,rfl⟩ := LampingForkEndpoint.fork_inputs stage
  refine ⟨environment raw,?_,a,b,f,left,decoded,right⟩
  rw [List.map_append,FiniteSourceHistory.run_append,head,Option.bind_some]
  exact (congrArg (fun m => run m (post.map address)) restore.symm).trans
    (by rw [SourceMarkSubstitution.run_eq,tail]; rfl)

theorem window_iff : SourceView t r p n xs u ↔
    ∃ key pre post st a b, ProducerBindingTransport.key r p n = some key ∧
      LampingContactAudit.Legal t (pre ++ post) ∧ Window t r.initialNet key pre post st a b xs ∧ st.endpoint = some u := by
  constructor
  · rintro (⟨key,pre,post,st,id_,legal,built,rfl,term⟩ | ⟨key,pre,post,st,id_,legal,built,rfl,term⟩)
    · obtain ⟨_,_,a,b,events⟩ := producer_inputs built
      exact ⟨_,_,_,_,_,_,id_,legal,.producers built events,term⟩
    · obtain ⟨_,_,a,b,f,left,decoded,right⟩ := fork_inputs built
      exact ⟨_,_,_,_,_,_,id_,legal,.fork built left decoded right,term⟩
  · rintro ⟨key,pre,post,st,a,b,id_,legal,win,term⟩
    cases win with
    | producers built _ => exact .inl ⟨_,_,_,_,id_,legal,built,rfl,term⟩
    | fork built _ _ _ => exact .inr ⟨_,_,_,_,id_,legal,built,rfl,term⟩

theorem requests_needed (named : ProducerBindingTransport.key r p n = some key)
    (view : SourceView t r p n xs u) : (LampingPrefixSearch.requests r.initialNet key).isSome = true := by
  obtain ⟨other,_,_,st,a,b,id_,_,win,_⟩ := window_iff.mp view
  cases Option.some.inj (id_.symm.trans named)
  have event : ∃ pair, LampingJoinedPorts.events r.initialNet st.before key = some pair := by
    cases win with
    | producers _ hit => exact ⟨_,hit⟩
    | fork _ left decoded _ => exact ⟨((a,st.left),(a,st.left)),by simp [LampingJoinedPorts.events,left,decoded]⟩
  obtain ⟨_,hit⟩ := event
  obtain ⟨_,request,_⟩ := LampingPrefixSearch.event_words hit
  exact Option.isSome_iff_exists.mpr ⟨_,request⟩

def script (pre post : List Lambda.Path) (st : Stage) (a b : Addr) (right : Bool) : List Addr :=
  (pre ++ post).map address ++ (if right then b :: st.rightTail else a :: st.leftTail)

theorem Window.input (win : Window t g key pre post st a b xs) :
    ∃ env, run (initial t) ((pre ++ post).map address) = some (lift env st.before) ∧
      step st.before a = some st.left ∧ step st.before b = some st.right := by
  cases win with
  | producers built ev =>
    obtain ⟨env,ran,_⟩ := producer_inputs built
    exact ⟨env,ran,LampingJoinedPorts.events_legal ev⟩
  | fork built l _ r =>
    obtain ⟨env,ran,_⟩ := fork_inputs built
    exact ⟨env,ran,(LampingProducerPorts.event_source l).choose_spec.2.2,(LampingProducerPorts.binderEvent_source r).2⟩

/-- Each route replays from the original marked source, through this exact
    split and the actual redex chosen on that side. No endpoint is re-stamped. -/
theorem Window.replay (win : Window t g key pre post st a b xs) (term : st.endpoint = some u) (right : Bool) :
    ∃ z, run (initial t) (script pre post st a b right) = some z ∧ z.erase = u := by
  obtain ⟨env,ran,left,rightStep⟩ := win.input
  obtain ⟨x,tailL,rest⟩ := Option.bind_eq_some_iff.mp term
  obtain ⟨y,tailR,guarded⟩ := Option.bind_eq_some_iff.mp rest
  have ends : y.erase = x.erase ∧ x.erase = u := by
    by_cases same : x.erase = y.erase
    · exact ⟨same.symm,by simpa [same,guard,bind] using guarded⟩
    · simp [same,guard,bind,failure] at guarded
  have side {p m steps image} (fire : step st.before p = some m)
      (tail : run (initial m.erase) steps = some image) (erased : image.erase = u) :
      ∃ z, run (initial t) ((pre ++ post).map address ++ p :: steps) = some z ∧ z.erase = u := by
    obtain ⟨z,full,e⟩ := SourceHistoryContext.replay_same_addresses
      ((FiniteSourceHistory.initial_erase _).trans (SourceMarkSubstitution.erase env m).symm) tail
    exact ⟨z,by rw [FiniteSourceHistory.run_append,ran,Option.bind_some,run,SourceMarkSubstitution.step_eq,fire]; exact full,
      e.symm.trans erased⟩
  cases right with
  | false => exact side left tailL ends.2
  | true => exact side rightStep tailR (ends.1.trans ends.2)

def markedPair (s : Marked) (w : Addr × Addr) : Option (Mark × Mark) := do
  return (← RepeatedSource.markAt s w.1, ← RepeatedSource.markAt s w.2)

def markings (s : Marked) (xs : Table) : FanJointWitness.Cells := fun i j => do
  (← xs i j).mapM (markedPair s)

/-- Finite source histories supply the public reader's actual variable and
    binder marks. Either side of the chosen source window may be replayed. -/
def reader : SourceTableSemantics.Reader := fun t r p n ps rows =>
  ∃ key pre post st a b xs u side z, ProducerBindingTransport.key r p n = some key ∧
    LampingContactAudit.Legal t (pre ++ post) ∧ Window t r.initialNet key pre post st a b xs ∧
    st.endpoint = some u ∧ script pre post st a b side = ps ∧
    run (initial t) ps = some z ∧ z.erase = u ∧ rows = markings z xs

private theorem mark_list (s : Marked) {ws : List (Addr × Addr)} (valid : ∀ w ∈ ws, Source.binderAt s.erase w.1 = some w.2) :
    ∃ ms, ws.mapM (markedPair s) = some ms ∧ ms.length = ws.length := by
  induction ws with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨v,b⟩ := w
    have both := LexicalWireMarks.total s (valid _ (.head _))
    obtain ⟨mv,hv⟩ := Option.isSome_iff_exists.mp both.1
    obtain ⟨mb,hb⟩ := Option.isSome_iff_exists.mp both.2
    obtain ⟨ms,tail,le⟩ := ih (fun w mem => valid w (.tail _ mem))
    exact ⟨(mv,mb)::ms,by simp [List.mapM_cons,markedPair,hv,hb,tail],by simp [le]⟩

theorem select_bound_rows (s : Marked) (xs : Table)
    (bound : ∀ {i j ws}, xs i j = some ws → ∀ w ∈ ws, Source.binderAt s.erase w.1 = some w.2) :
    BindingChoice.select (markings s xs) = BindingChoice.select xs := by
  have flags i j : ((markings s xs i j).isSome = (xs i j).isSome) ∧
      (BindingChoice.binding (markings s xs) i j ↔ BindingChoice.binding xs i j) := by
    cases h : xs i j with
    | none => simp [BindingChoice.binding,markings,h]
    | some ws =>
      obtain ⟨ms,found,le⟩ := mark_list s (bound h)
      cases ws <;> cases ms <;> simp_all [markings,BindingChoice.binding]
  have eq := funext fun i => funext fun j => propext (flags i j).2
  have sels d : BindingChoice.select (markings s xs) = some d ↔ BindingChoice.select xs = some d := by
    simp only [BindingChoice.select_eq_some_iff,fun i j => (flags i j).1,eq]
  cases h : BindingChoice.select xs with
  | some d => exact (sels d).mpr h
  | none => cases e : BindingChoice.select (markings s xs) with
            | none => rfl
            | some d => cases h.symm.trans ((sels d).mp e)

theorem select_markings {t : Term} (ct : t.Closed) (view : SourceView t r p n xs u) (s : Marked)
    (same : s.erase = u) : BindingChoice.select (markings s xs) = BindingChoice.select xs :=
  select_bound_rows s xs (fun h _ mem => same ▸ LampingNamedBindings.row_bound ct view h mem)

theorem justifies_iff {t : Term} (ct : t.Closed) : SourceTableSemantics.Justifies reader t r p n d ↔
    ∃ xs u, SourceView t r p n xs u ∧ BindingChoice.select xs = some d := by
  constructor
  · rintro ⟨_,_,⟨key,pre,post,st,a,b,xs,u,_,z,id_,legal,win,term,_,_,erased,rfl⟩,answer⟩
    have view := window_iff.mpr ⟨_,_,_,_,_,_,id_,legal,win,term⟩
    exact ⟨xs,u,view,(select_markings ct view z erased).symm.trans answer⟩
  · rintro ⟨xs,u,view,answer⟩
    obtain ⟨key,pre,post,st,a,b,id_,legal,win,term⟩ := window_iff.mp view
    obtain ⟨z,ran,erased⟩ := win.replay term false
    exact ⟨_,_,⟨key,pre,post,st,a,b,xs,u,false,z,id_,legal,win,term,rfl,ran,erased,rfl⟩,
      (select_markings ct view z erased).trans answer⟩

/-- One reachable graph for the four-port view, with the same answer on
    every finite continuation. Selection takes place after tracing possible
    losses of the binding, so an erased argument remains accountable. -/
def GraphChoice (t : Term) (r : RefState) (p n : Nat) (d : Bool) : Prop :=
  ∃ xs u, SourceView t r p n xs u ∧ ∃ g : AG.ActualNet (AG.Boundary (LampingProjection.encode t)),
    AG.GraphReachable (AG.ActualNet.initial (LampingProjection.encode t)) g ∧
    AG.Matches g.net (.inl ()) (LampingProjection.encode u) ∧
    ∀ path, LampingBindingLoss.Legal g path → ∃ frames, LampingBindingLoss.moves frames = path ∧
      LampingBindingLoss.Aligned g (.inl ()) (LampingBindingLoss.checkpoint u) frames ∧
      LampingContactBindingLoss.Selects g (.inl ()) u frames xs d

theorem graphChoice_iff {t : Term} (ct : t.Closed) :
    GraphChoice t r p n d ↔ SourceTableSemantics.Justifies reader t r p n d := by
  rw [justifies_iff ct]
  constructor
  · rintro ⟨xs,u,view,g,reach,matched,all⟩
    obtain ⟨_,_,aligned,read⟩ := all [] trivial
    exact ⟨xs,u,view,(LampingContactBindingLoss.selects_iff ct view reach matched aligned d).mp read⟩
  · rintro ⟨xs,u,view,sel⟩
    obtain ⟨g,reach,matched,all⟩ := LampingContactBindingLoss.from_view ct view
    refine ⟨xs,u,view,g,reach,matched,fun path leg => ?_⟩
    obtain ⟨frames,ran,aligned,agree⟩ := all path leg
    exact ⟨frames,ran,aligned,(agree d).mpr sel⟩

theorem public_paired {t : Term} (ct : t.Closed)
    (path : Schedule.Steps (RefStep o) k (refInit A t) r) :
    SourceTableReference.paired reader r p n ↔ GraphChoice t r p n true := by
  rw [graphChoice_iff ct]
  simp [SourceTableReference.paired,RefState.source_of_steps ct path]

/-- The public partial oracle demands positive evidence and rules out a
    competing selection from any other source window at this encounter. -/
theorem public_answer {t : Term} (ct : t.Closed)
    (path : Schedule.Steps (RefStep o) k (refInit A t) r) :
    SourceTableReference.answer reader r p n = some d ↔ GraphChoice t r p n d ∧ ¬ GraphChoice t r p n (!d) := by
  rw [SourceTableReference.answer_iff (RefState.source_of_steps ct path),graphChoice_iff ct,graphChoice_iff ct]

end S8S10.PortOrigin.LampingSourceTableReader
