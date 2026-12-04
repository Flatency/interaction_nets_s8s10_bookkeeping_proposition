import S8S10.FrozenRequestBinding

namespace S8S10.PortOrigin.InitialBodyReturn

open Source (Addr binderAt subtermAt)
open Development (Mark Marked)
open FiniteSourceHistory (initial run step)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open CompiledForkBeta (stamp stamp_erase initial_subtree mark_stamp)
open MultiOwnerBodyReturn (Window uses fromKey)
open FrozenRequestBinding (SourceUses)
open BodyReturnDomain (Focus)

/-- The decoded caller is the function of an initial source redex and
    the object is a lambda in its argument. Neither lambda has been copied.
    The body is unrestricted and can use any enclosing binders. -/
def Direct (t : Term) (f : Focus) (cut : Addr) := ∃ body arg host,
  subtermAt t cut = some (.app (.lam body) arg) ∧
    f.row.caller = (⟨cut ++ [.fn],[]⟩ : Mark) ∧ f.owner = (⟨(cut ++ [.arg]) ++ host,[]⟩ : Mark)

private theorem use_in (ct : subtermAt t cut = some (.app (.lam body) arg))
    (binder : binderAt t m.origin = some (cut ++ [.fn])) (raw : m.copies = []) :
    let p := m.origin.drop (cut.length + 2)
    subtermAt body p = some (.var (p.count .body)) ∧
      markAt (stamp ((cut ++ [.fn]) ++ [.body]) body) p = some m := by
  obtain ⟨b,q,loc,bound,atV⟩ := LexicalSubterm.binder_iff.mp binder
  have atFun := (LampingProjection.descend ct [.fn]).trans (show subtermAt (.app (.lam body) arg) [.fn] = some (.lam body) from rfl)
  cases Option.some.inj (atFun.symm.trans bound)
  have path : m.origin.drop (cut.length+2) = q := by simp [loc,List.drop_append]
  have named := mark_stamp body ((cut ++ [.fn]) ++ [.body]) q atV
  have address : ((cut ++ [.fn]) ++ [.body]) ++ q = m.origin := by simp [loc,List.append_assoc]
  simpa only [path,address,← raw] using And.intro atV named

theorem window (input : Readback.graphInput? (graphOf g) = some t) (key : fromKey t g k = some f)
    (direct : Direct t f c) : ∃ u, ∃ w : Window f (initial t) u, w.cut = c := by
  obtain ⟨same,row,col,shape⟩ := FrozenRequestBinding.focus input key
  obtain ⟨body,arg,host,atC,caller,obj⟩ := direct
  let b := stamp ((c ++ [.fn]) ++ [.body]) body
  let a := stamp (c ++ [.arg]) arg
  let z := stamp (f.owner.origin ++ [.body]) f.body
  have before : subtree (initial t) c = some (.app ⟨c,[]⟩ (.lam f.row.caller b) a) := by
    rw [initial_subtree,atC,caller]; rfl
  have atObj : subtree (initial t) ((c ++ [.arg]) ++ host) = some (.lam f.owner z) := by
    rw [initial_subtree,← (show f.owner.origin = (c ++ [.arg]) ++ host from congrArg Mark.origin obj),shape]
    simp only [Option.map_some,stamp,z,obj]
  have argHere : subtree (initial t) (c ++ [.arg]) = some a := by
    simp [CompiledIdentityWindows.subtree_append,before,subtree]
  rw [CompiledIdentityWindows.subtree_append,argHere] at atObj
  obtain ⟨u,fires⟩ := CompiledForkBeta.step_here before
  refine ⟨u,⟨c,host,fun m => m.origin.drop (c.length+2),_,b,a,z,fires,before,same,atObj,stamp_erase ..,?_,?_⟩,rfl⟩
  · apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨n,leaf⟩ := (BodyReturnPorts.mem_leaves ..).mp hp
    have name := mark_stamp f.body (f.owner.origin ++ [.body]) p leaf
    exact beq_iff_eq.mpr (by simpa [z,BodyReturnPorts.leafMark,obj,List.append_assoc] using name)
  · apply List.all_eq_true.mpr
    intro m mem
    have arms {r : SourceSocketPins.Request} (lex : SourceUses t r) (hm : m ∈ uses r) :
        m.copies = r.caller.copies ∧ binderAt t m.origin = some r.caller.origin := by
      rcases List.mem_append.mp hm with l | h
      · exact lex false _ l
      · exact lex true _ h
    have orig : m.copies = [] ∧ binderAt t m.origin = some (c ++ [.fn]) := by
      rcases List.mem_append.mp mem with left | right
      · simpa [caller] using arms row left
      · simpa [same,caller] using arms col right
    obtain ⟨leaf,name⟩ := use_in atC orig.2 orig.1
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (by simpa only [b,stamp_erase] using leaf),beq_iff_eq.mpr name⟩

private theorem initial_name (read : markAt (initial t) p = some m)
    (exists_ : subtermAt t p = some term) : m = ⟨p,[]⟩ :=
  Option.some.inj (read.symm.trans (SourceVariableHistory.at_source exists_))

theorem direct_of_window (w : Window f (initial t) u) : Direct t f w.cut := by
  have atC : subtermAt t w.cut = some (.app (.lam w.callerBody.erase) w.arg.erase) := by
    have eq := CompiledIdentityWindows.erased_subtree (initial t) w.cut
    simpa [FiniteSourceHistory.initial_erase,w.redex,Marked.erase] using eq
  have root : markAt (initial t) (w.cut ++ [.fn]) = some f.row.caller :=
    (DynamicBinderPorts.under w.redex [.fn]).trans rfl
  have loc : markAt (initial t) (w.cut ++ .arg :: w.host) = some f.owner :=
    (DynamicBinderPorts.under w.redex (.arg :: w.host)).trans (by
      simpa only [List.append_nil] using (DynamicBinderPorts.under w.object []).trans
        (show markAt (.lam f.owner w.objectBody) [] = _ from rfl))
  have obj : subtermAt w.arg.erase w.host = some (.lam w.objectBody.erase) := by
    rw [CompiledIdentityWindows.erased_subtree,w.object]; rfl
  exact ⟨_,_,_,atC,initial_name root ((LampingProjection.descend atC [.fn]).trans rfl),
    by simpa [List.append_assoc] using initial_name loc ((LampingProjection.descend atC (.arg :: w.host)).trans obj)⟩

/-- For an accepted physical key this removes all existential source-window
    data at the initial snapshot and characterizes *which* redex is used. -/
theorem initial_iff (input : Readback.graphInput? (graphOf g) = some t) (key : fromKey t g k = some f) :
    (∃ u, BodyReturnExposure.expose f (initial t) = some (c,u)) ↔ Direct t f c := by
  constructor
  · rintro ⟨u,e⟩
    obtain ⟨w,rfl⟩ := BodyReturnExposure.found e
    exact direct_of_window w
  · intro d
    obtain ⟨u,w,rfl⟩ := window input key d
    exact ⟨u,BodyReturnExposure.finds (ps := []) rfl w⟩

theorem direct_report (ct : t.Closed) (input : Readback.graphInput? (graphOf g) = some t)
    (key : fromKey t g k = some f) (direct : Direct t f c) :
    ∃ u, step (initial t) c = some u ∧ MultiOwnerBodyReturn.reports t g k [c] (VariablePortReference.observe (MultiOwnerBodyReturn.ports f) u) := by
  obtain ⟨u,w,rfl⟩ := window input key direct
  have graph := BodyReturnCheckpoint.report_at_copy ct key (ps := []) rfl w
  exact ⟨u,w.step,⟨f,key,[],_,u,rfl,⟨w⟩⟩,(LampingCheckpointWires.reports_iff ct).mp graph⟩

end S8S10.PortOrigin.InitialBodyReturn
