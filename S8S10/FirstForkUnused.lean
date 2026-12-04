import S8S10.FirstForkNative

namespace S8S10.PortOrigin.FirstForkUnused

open Source (Addr subtermAt binderAt)
open Development (Mark)
open SourceVariableHistory (History)
open FiniteSourceHistory (initial run)
open VariablePortReference (owner)
open FirstForkBinding (Event sockets object)
open GroupedLambdaSockets (At cells)
open LambdaSocketRows (marks)
variable {id : Nat}

/-- Forgetting the copy coordinates of a dynamic lexical wire recovers a
    lexical wire of the input term, including when the actual argument is open. -/
theorem original (ct : t.Closed) (go : run (initial t) xs = some s) (edge : owner s x = some b) :
    binderAt t x.origin = some b.origin := by
  have live : VariableCopyBirth.Var s x := by
    obtain ⟨v,a,vx,_,lex⟩ := (VariablePortReference.owner_iff go).mp edge
    obtain ⟨body,p,rfl,lam,leaf⟩ := LexicalSubterm.binder_iff.mp lex
    exact VariableCopyBirth.var_iff.mpr ⟨_,_,vx,(LampingProjection.descend lam (.body :: p)).trans leaf⟩
  obtain ⟨h,real,rfl⟩ := SourceVariableHistory.complete go live
  obtain ⟨b',val,now⟩ := real.sound ct
  cases Option.some.inj (now.symm.trans edge)
  suffices ∀ (k : History) (y : Mark), k.binding t = some y → binderAt t k.variable.origin = some y.origin from this h _ val
  intro k
  induction k with
  | source p =>
    intro y hit
    obtain ⟨a,lex,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact lex
  | copy m k ih =>
    intro y hit
    obtain ⟨a,prev,rfl⟩ := Option.map_eq_some_iff.mp hit
    have eq : (SourceCopyOwner.copiedOwner m a).origin = a.origin := by
      unfold SourceCopyOwner.copiedOwner; split <;> rfl
    exact eq.symm ▸ ih _ prev

theorem support (ct : t.Closed) (e : Event A t id d q cut inner actual payload s) :
    (∃ h, GroupedSocketDomain.Wire t s (sockets q cut inner) i j h) ↔
    i = j ∧ ∃ v, subtermAt payload v = some (.var (v.count .body)) := by
  constructor
  · rintro ⟨h,wire⟩
    refine ⟨FirstForkBinding.diagonal e wire,?_⟩
    obtain ⟨p,pm,pos,look,_,_,_,_,_,isBinder,edge⟩ := wire
    obtain ⟨v,hv,eq⟩ := (FirstForkSockets.member e.fork e.req).mp pm
    obtain ⟨b,found⟩ := FirstForkSockets.shell e.fork e.req e.atFn e.redex e.lam e.fire hv
    rw [eq,found] at look
    cases look
    have ran : run (initial t) [cut] = some s := by simp [run,e.fire]
    have src := original ct ran edge
    rw [isBinder] at src
    obtain ⟨z,w,_,lam,owned⟩ := LexicalSubterm.binder_iff.mp src
    change subtermAt t (object cut inner) = some (.lam z) at lam
    have syntax_ : subtermAt t (object cut inner) = some (.lam payload) := by
      rw [object,List.append_assoc,LampingProjection.descend e.redex]
      exact e.lam
    cases Term.lam.inj (Option.some.inj (lam.symm.trans syntax_))
    exact ⟨w,owned⟩
  · rintro ⟨rfl,v,use⟩
    exact FirstForkBinding.occupied e use i

theorem occupancy (ct : t.Closed) (e : Event A t id d q cut inner actual payload s)
    (all : ∀ i, At t (sockets q cut inner) [cut] i (ans i)) (i j : Bool) :
    BindingChoice.binding (cells ans) i j ↔ i = j ∧ ∃ v, subtermAt payload v = some (.var (v.count .body)) := by
  obtain ⟨rs,loc,read_⟩ := (FirstForkCertificate.at_iff e).mp (all i)
  exact (FirstForkCertificate.cell_iff loc read_).trans (support ct e)

/-- With no bound occurrence the four lists exist and are empty. The
    strict support selector has no verdict on this full observation. -/
theorem unused (ct : t.Closed) (e : Event A t id d q cut inner actual payload s)
    (absent : ¬ ∃ v, subtermAt payload v = some (.var (v.count .body)))
    (all : ∀ i, At t (sockets q cut inner) [cut] i (ans i)) :
    (∀ i j, cells ans i j = some []) ∧ BindingChoice.select (cells ans) = none := by
  have empty (i j : Bool) : ¬ BindingChoice.binding (cells ans) i j := fun h => absent ((occupancy ct e all i j).mp h).2
  refine ⟨fun i j => ?_,?_⟩
  · have no := empty i j
    simp only [BindingChoice.binding,cells,Option.any_some,Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem] at no
    change some _ = some []
    exact congrArg some (List.eq_nil_iff_forall_not_mem.mpr (fun v hv => no ⟨v,hv⟩))
  · cases h : BindingChoice.select (cells ans) with
    | none => rfl
    | some choice =>
      have fit := (((BindingChoice.select_eq_some_iff _ _).mp h).2 choice).mpr rfl false false
      have yes : Patch.supports choice false false = true := by cases choice <;> decide
      exact (empty false false (fit.mp yes)).elim

end S8S10.PortOrigin.FirstForkUnused
