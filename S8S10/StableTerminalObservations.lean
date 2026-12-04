import S8S10.CompleteKeyLampingStandard
import S8S10.AddressLampingPaths

namespace S8S10.PortOrigin.StableTerminalObservations
open Lamping
open LampingProjection (encode)
open Source (Addr)

/-- The function spine ends at a variable; arguments may still contain redexes. -/
def neutral : Term → Bool
  | .var _ => true
  | .lam _ => false
  | .app f _ => neutral f

/-- Read only positions whose ancestors survive every future beta. Reading
    an application or crossing one of its child edges requires a neutral head. -/
def probe : Term → Addr → Option AG.AccessShape
  | .var i, [] => some (.var i)
  | .var _, _ :: _ => none
  | .lam _, [] => some .lam
  | .lam b, .body :: p => probe b p
  | .lam _, _ :: _ => none
  | .app f a, p =>
    if neutral f then
      match p with
      | [] => some .app
      | .fn :: q => probe f q
      | .arg :: q => probe a q
      | .body :: _ => none
    else none

private theorem neutral_step (step : t.Beta u) (ready : neutral t = true) : neutral u = true := by
  induction step with
  | contract => contradiction
  | body => contradiction
  | fn _ ih => exact ih ready
  | arg => exact ready

theorem probe_step (step : t.Beta u) (seen : probe t p = some shape) : probe u p = some shape := by
  induction step generalizing p with
  | contract => simp [probe,neutral] at seen
  | body _ ih =>
    cases p with
    | nil => exact seen
    | cons d q => cases d <;> first | exact ih seen | contradiction
  | @fn f f' a one ih =>
    by_cases h : neutral f = true
    · have h' := neutral_step one h
      cases p with
      | nil => simpa [probe,h,h'] using seen
      | cons d q => cases d <;> simp [probe,h,h'] at seen ⊢ <;> first | assumption | exact ih seen
    · simp [probe,h] at seen
  | @arg a a' f one ih =>
    by_cases h : neutral f = true
    · cases p with
      | nil => exact seen
      | cons d q => cases d <;> simp [probe,h] at seen ⊢ <;> first | assumption | exact ih seen
    · simp [probe,h] at seen

theorem probe_reduces (path : t.Reduces u) (hit : probe t p = some sh) : probe u p = some sh := by
  induction path with
  | refl => exact hit
  | step e _ ih => exact ih (probe_step e hit)

abbrev Row := Addr × AG.AccessShape
private def under (branch : Branch) (r : Row) : Row := (branch :: r.1,r.2)

/-- The finite, prefix-closed observation of the proposed output; variable
    nodes retain their de Bruijn index. -/
def rows : Term → List Row
  | .var i => [([],.var i)]
  | .lam b => ([],.lam) :: (rows b).map (under .body)
  | .app f a => ([],.app) :: ((rows f).map (under .fn) ++ (rows a).map (under .arg))

private theorem normal_head (normal : t.normal = true) (notLam : t.isLam = false) : neutral t = true := by
  induction t with
  | var => rfl
  | lam => contradiction
  | app f a hf _ =>
    simp only [Term.normal,Bool.and_eq_true,Bool.not_eq_true'] at normal
    exact hf normal.1.2 normal.1.1

private theorem complete (normal : v.normal = true) : ∀ r ∈ rows v, probe v r.1 = some r.2 := by
  induction v with
  | var i => rintro _ m; obtain rfl := List.mem_singleton.mp m; rfl
  | lam b ih =>
    intro row m
    rcases List.mem_cons.mp m with rfl | rest
    · rfl
    · obtain ⟨r,mem,rfl⟩ := List.mem_map.mp rest
      exact ih normal r mem
  | app f a hf ha =>
    simp only [Term.normal,Bool.and_eq_true,Bool.not_eq_true'] at normal
    have neu := normal_head normal.1.2 normal.1.1
    intro row m
    rcases List.mem_cons.mp m with rfl | tails
    · simp [probe,neu]
    · rcases List.mem_append.mp tails with l | r
      · obtain ⟨row,mem,rfl⟩ := List.mem_map.mp l
        simpa [under,probe,neu] using hf normal.1.2 row mem
      · obtain ⟨row,mem,rfl⟩ := List.mem_map.mp r
        simpa [under,probe,neu] using ha normal.2 row mem

private theorem rootApp (hit : probe u [] = some .app) : ∃ f a, u = .app f a ∧ neutral f = true := by
  cases u with
  | var | lam => cases hit
  | app f a => exact ⟨f,a,rfl,by cases h : neutral f <;> simp_all [probe]⟩

private theorem shape_var (hit : probe u [] = some (.var i)) : u = .var i := by
  cases u with
  | var j => exact congrArg Term.var (AG.AccessShape.var.inj (Option.some.inj hit))
  | lam => cases hit
  | app f a => cases h : neutral f <;> simp [probe,h] at hit

private theorem shape_lam (hit : probe u [] = some .lam) : ∃ b, u = .lam b := by
  cases u with
  | var => cases hit
  | lam b => exact ⟨_,rfl⟩
  | app f a => cases h : neutral f <;> simp [probe,h] at hit

private theorem normal_tree (v u : Term) (allRows : ∀ r ∈ rows v, probe u r.1 = some r.2) :
    u = v ∧ v.normal = true := by
  induction v generalizing u with
  | var i => exact ⟨shape_var (allRows _ (.head _)),rfl⟩
  | lam b ih =>
    obtain ⟨c,rfl⟩ := shape_lam (allRows _ (.head _))
    obtain ⟨rfl,nor⟩ := ih c (fun r m => allRows _ (.tail _ (List.mem_map_of_mem (f := under .body) m)))
    exact ⟨rfl,nor⟩
  | app f a ih jh =>
    obtain ⟨x,y,rfl,neu⟩ := rootApp (allRows _ (.head _))
    have fl := ih x (fun r m => by
      have got := allRows _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (f := under .fn) m)))
      simpa [under,probe,neu] using got)
    have ar := jh y (fun r m => by
      have got := allRows _ (.tail _ (List.mem_append_right _ (List.mem_map_of_mem (f := under .arg) m)))
      simpa [under,probe,neu] using got)
    obtain ⟨rfl,nf⟩ := fl
    obtain ⟨rfl,na⟩ := ar
    have notLam : x.isLam = false := by cases x <;> first | rfl | contradiction
    exact ⟨rfl,by simp [Term.normal,notLam,nf,na]⟩

/-- Join separately chosen finite reductions. Stability carries every earlier
    successful observation through the confluence square. -/
theorem join {t : Term} (rs : List Row) (evidence : ∀ r ∈ rs, ∃ u, t.Reduces u ∧ probe u r.1 = some r.2) :
    ∃ u, t.Reduces u ∧ ∀ r ∈ rs, probe u r.1 = some r.2 := by
  induction rs with
  | nil => exact ⟨t,.refl t,by simp⟩
  | cons head rest ih =>
    obtain ⟨a,ta,one⟩ := evidence head (.head _)
    obtain ⟨b,tb,many⟩ := ih (fun r m => evidence r (.tail _ m))
    obtain ⟨u,au,bu⟩ := ta.confluent tb
    exact ⟨u,ta.trans au,fun r m => (List.mem_cons.mp m).elim
      (fun eq => eq ▸ probe_reduces au one) (fun mem => probe_reduces bu (many r mem))⟩

/-- Normality and one directed beta reduction are both conclusions. Each
    address witness on the right may start with a different beta choice. -/
theorem normalForm_iff (t v : Term) :
    t.NormalFormOf v ↔ ∀ r ∈ rows v, ∃ u, t.Reduces u ∧ probe u r.1 = some r.2 := by
  constructor
  · rintro ⟨tv,nf⟩ r mem; exact ⟨v,tv,complete nf r mem⟩
  · intro haveRows
    obtain ⟨u,red,together⟩ := join _ haveRows
    obtain ⟨rfl,nf⟩ := normal_tree v u together
    exact ⟨red,nf⟩

/-- Each address test can inspect finitely many root accesses of its own
    graph. A left spine ending at a variable witnesses a neutral head. -/
abbrev View := Addr → AG.AccessShape → Prop
def headVar (see : View) := ∃ n i, see (List.replicate n .fn) (.var i)
def child (see : View) (d : Branch) : View := fun p => see (d :: p)

def guarded : Addr → View → AG.AccessShape → Prop
  | [], see, .var i => see [] (.var i)
  | [], see, .lam => see [] .lam
  | [], see, .app => see [] .app ∧ headVar (child see .fn)
  | .body :: p, see, sh => see [] .lam ∧ guarded p (child see .body) sh
  | .fn :: p, see, sh => see [] .app ∧ headVar (child see .fn) ∧ guarded p (child see .fn) sh
  | .arg :: p, see, sh => see [] .app ∧ headVar (child see .fn) ∧ guarded p (child see .arg) sh

private def termView (t : Term) : View := fun p sh =>
  ((Source.subtermAt t p).map (fun n => AG.syntaxShape (encode n))) = some sh

private theorem head_syntax (t : Term) : headVar (termView t) ↔ neutral t = true := by
  induction t with
  | var i => exact ⟨fun _ => rfl,fun _ => ⟨0,i,rfl⟩⟩
  | lam b =>
    constructor
    · rintro ⟨n,i,hit⟩
      cases n with
      | zero => cases hit
      | succ n => simp [termView,List.replicate_succ,Source.subtermAt] at hit
    · simp [neutral]
  | app f a hf _ =>
    constructor
    · rintro ⟨n,i,hit⟩
      cases n with
      | zero => cases hit
      | succ n =>
        apply hf.mp
        refine ⟨n,i,?_⟩
        rw [List.replicate_succ] at hit
        exact hit
    · intro ready
      obtain ⟨n,i,hit⟩ := hf.mpr ready
      refine ⟨n+1,i,?_⟩
      rw [List.replicate_succ]
      exact hit

private theorem guarded_syntax (p : Addr) (t : Term) (sh : AG.AccessShape) :
    guarded p (termView t) sh ↔ probe t p = some sh := by
  have root (t : Term) (s : AG.AccessShape) : termView t [] s ↔ AG.syntaxShape (encode t) = s := by
    simp [termView,Source.subtermAt]
  have left (f a : Term) : child (termView (.app f a)) .fn = termView f := rfl
  have right (f a : Term) : child (termView (.app f a)) .arg = termView a := rfl
  have body (b : Term) : child (termView (.lam b)) .body = termView b := rfl
  induction p generalizing t sh with
  | nil =>
    cases t with
    | var i | lam i =>
      cases sh <;> simp [guarded,root,encode,AG.syntaxShape,probe]
    | app f a =>
      cases sh <;> cases h : neutral f <;> simp [guarded,root,left,head_syntax,encode,AG.syntaxShape,probe,h]
  | cons d p ih =>
    cases t with
    | var i => cases d <;> simp [guarded,root,encode,AG.syntaxShape,probe]
    | lam b => cases d <;> simp [guarded,root,encode,AG.syntaxShape,probe,body,ih]
    | app f a =>
      cases d <;> cases h : neutral f <;> simp [guarded,root,left,right,head_syntax,encode,AG.syntaxShape,probe,ih,h]

abbrev initialGraph (t : Term) :=
  AG.ActualNet.initial (Lambda.Labelled.initLabels (encode t)).erase

/-- No matched syntax term is requested from a witness. The tests refer
    exclusively to the word and observation of accesses on one actual graph. -/
def graphView {B : Type} [Graph.FiniteNames B] (g : AG.ActualNet B) (root : B) : View :=
  fun p sh => AddressLampingPaths.Shape g root (p.map LampingProjection.direction) sh

theorem guarded_matches {B : Type} [Graph.FiniteNames B] {g : AG.ActualNet B} {root : B}
    (m : AG.Matches g.net root (encode u)) :
    guarded p (graphView g root) sh ↔ probe u p = some sh := by
  have eq : graphView g root = termView u := by
    funext q k
    apply propext
    unfold graphView termView
    rw [AddressLampingPaths.shape_iff m,LampingProjection.lookup,Option.map_map]
    rfl
  rw [eq,guarded_syntax]

/-- Every demanded address can choose a different finite upstream graph
    trace. Administrative steps may contribute zero source betas. Only the
    endpoint graph's root accesses enter the test. -/
def graphRow (t : Term) (r : Row) : Prop := ∃ g schemas,
  AG.GraphTrace (initialGraph t) g schemas ∧ guarded r.1 (graphView g (.inl ())) r.2

theorem normalForm_iff_graphRows (ct : t.Closed) (v : Term) :
    t.NormalFormOf v ↔ ∀ r ∈ rows v, graphRow t r := by
  constructor
  · intro nf
    obtain ⟨g,schemas,trace,matching⟩ := LampingTerminalPaths.matching_result ct nf
    exact fun r m => ⟨g,schemas,trace,(guarded_matches matching).mpr (complete nf.2 r m)⟩
  · intro reads
    apply (normalForm_iff t v).mpr
    intro r m
    obtain ⟨g,_,trace,seen⟩ := reads r m
    obtain ⟨_,_,u,_,_,_,_,fromStart,matching,_⟩ := LampingProjection.project ct g trace
    exact ⟨u.erase,fromStart,(guarded_matches matching).mp seen⟩

/-- Exact terminal contract for an arbitrary actual native reader. Native
    soundness now amounts to obtaining its finite output and supplying each
    of the output's guarded source-address observations independently. -/
theorem endsAtNeeded_iff (D : CompleteKeyReference.Reports) (obs : ReferenceObservation) :
    CompleteKeyLampingStandard.EndsAtNeeded D obs ↔
    ∀ {A t fs z}, t.Closed → CompleteKeySpecification.Halt D A t fs z →
      ∃ v, obs.denotes z v ∧ ∀ r ∈ rows v, graphRow t r := by
  constructor
  · intro ends A t fs z ct halted
    obtain ⟨has,v,read,output⟩ := ends ct halted
    have nf := (LampingProjection.lampingResult_iff ct).mp ((NeededResultSpec.graph_result_iff ct).mpr ⟨has,output⟩)
    exact ⟨v,read,(normalForm_iff_graphRows ct v).mp nf⟩
  · intro evidence A t fs z ct halted
    obtain ⟨v,read,observed⟩ := evidence ct halted
    have nf := (normalForm_iff_graphRows ct v).mpr observed
    obtain ⟨has,output⟩ := (NeededResultSpec.graph_result_iff ct).mp ((LampingProjection.lampingResult_iff ct).mpr nf)
    exact ⟨has,v,read,output⟩

end S8S10.PortOrigin.StableTerminalObservations

