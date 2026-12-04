import S8S10.StableTerminalObservations
import S8S10.JoinedPortWindows

namespace S8S10.PortOrigin.CofinalTerminalObservations

open Lamping
open StableTerminalObservations (initialGraph graphView guarded guarded_matches probe graphRow Row rows)
open LampingPortContinuation (Point)
open LampingPortContinuation renaming start → sourceLabel
open LampingProjection (encode)
open FiniteSourceHistory (initial)
open LampingReferenceFactor (GraphFor)

/-- Evidence for one stable address may come from any ordinary beta prefix. -/
def SourceRow (t : Term) (r : Row) : Prop :=
  ∃ u, t.Reduces u ∧ probe u r.1 = some r.2

/-- The extended graph matches a reduct of the requested ordinary reduct.
    An ordinary step under one copy need not be a whole sharing-graph step. -/
theorem extend_to_reduct (ct : t.Closed) (prefix_ : AG.GraphTrace (initialGraph t) g ss)
    (request : t.Reduces u) :
    ∃ (h : GraphFor t) (ds : List AG.Schema) (v : Term), AG.GraphTrace g h ds ∧ u.Reduces v ∧
      AG.Matches h.net (.inl ()) (encode v) := by
  obtain ⟨a,raw,_,past,_⟩ := LampingProjection.project ct g prefix_
  have closed : Lambda.Closed (sourceLabel t).erase := by
    simpa only [sourceLabel,Lambda.Labelled.erase_initLabels] using (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨m,reachable,em⟩ := FiniteSourceHistory.lift_reduces (initial t)
    (by simpa only [FiniteSourceHistory.initial_erase] using request)
  obtain ⟨xs,legal⟩ := reachable.exists_run
  obtain ⟨req,_⟩ := JoinedPortWindows.source_history legal
  obtain ⟨h,ds,b,_,next,_,cover⟩ := LampingRelativePortReplay.cofinal
    (Lambda.Labelled.init_is_INIT _) closed past (Lambda.familySupport req)
  obtain ⟨after,_⟩ := cover req (fun _ mem => mem)
  obtain ⟨v,ran,encoded⟩ := LampingProjection.replay_history (s := m) after.derivation.valid rfl
  have matching := (LampingRelativePortReplay.domain closed (LampingPortContinuation.append past next)).matching
  exact ⟨h,ds,v.erase,next.graph_trace,em ▸ (FiniteSourceHistory.reach_of_run ran).erase,encoded.symm ▸ matching⟩

/-- Choose one continuation after the supplied prefix for every row in a
    finite query. The source witnesses need not be on the same history. -/
theorem realize (ct : t.Closed) (prefix_ : AG.GraphTrace (initialGraph t) g ss)
    (rs : List Row) (evidence : ∀ r ∈ rs, SourceRow t r) :
    ∃ h ds, AG.GraphTrace g h ds ∧ ∀ r ∈ rs, guarded r.1 (graphView h (.inl ())) r.2 := by
  obtain ⟨u,tu,seen⟩ := StableTerminalObservations.join rs evidence
  obtain ⟨h,ds,v,extension,uv,matching⟩ := extend_to_reduct ct prefix_ tu
  exact ⟨h,ds,extension,fun r mem => (guarded_matches matching).mpr
    (StableTerminalObservations.probe_reduces uv (seen r mem))⟩

/-- Once exposed, a guarded observation survives every finite continuation
    of this actual graph, including continuations containing graph betas. -/
theorem persists (ct : t.Closed) (prefix_ : AG.GraphTrace (initialGraph t) g ss)
    (later : AG.GraphTrace g h ds) (seen : guarded p (graphView g (.inl ())) sh) :
    guarded p (graphView h (.inl ())) sh := by
  obtain ⟨a,raw,s,past,_,ran,encoded,_,matching,_⟩ := LampingProjection.project ct g prefix_
  have checkpoint : Point t g ss a raw s := ⟨past,ran,encoded⟩
  obtain ⟨_,_,_,_,more,finish⟩ := checkpoint.advance ct later
  exact (guarded_matches (finish.erased.symm ▸ (finish.matches ct).2)).mpr
    (StableTerminalObservations.probe_reduces (FiniteSourceHistory.reach_of_run more).erase
      ((guarded_matches matching).mp seen))

/-- Exact meaning of a single read, even for a source with no normal form. -/
theorem graphRow_iff (ct : t.Closed) (r : Row) : graphRow t r ↔ SourceRow t r := by
  constructor
  · rintro ⟨g,_,path,seen⟩
    obtain ⟨_,_,s,_,_,_,_,red,matching,_⟩ := LampingProjection.project ct g path
    exact ⟨s.erase,red,(guarded_matches matching).mp seen⟩
  · intro hit
    obtain ⟨h,ds,go,read⟩ := realize (g := initialGraph t) ct (.iso (.refl _)) [r] (by simpa using hit)
    exact ⟨h,ds,go,read r (.head _)⟩

/-- In particular two independently scheduled graph prefixes cannot expose
    different de Bruijn indices at the same guarded address. -/
theorem same_address (ct : t.Closed) (one : graphRow t (p,a)) (two : graphRow t (p,b)) : a = b := by
  obtain ⟨u,tu,hu⟩ := (graphRow_iff ct _).mp one
  obtain ⟨v,tv,hv⟩ := (graphRow_iff ct _).mp two
  obtain ⟨_,uw,vw⟩ := tu.confluent tv
  exact Option.some.inj ((StableTerminalObservations.probe_reduces uw hu).symm.trans
    (StableTerminalObservations.probe_reduces vw hv))

theorem var_at (p : Source.Addr) (t : Term) (hit : probe t p = some (.var i)) :
    Source.subtermAt t p = some (.var i) := by
  induction p generalizing t with
  | nil =>
    cases t with
    | var k => simpa [probe,Source.subtermAt] using hit
    | lam _ => cases hit
    | app f a => cases e : StableTerminalObservations.neutral f <;> simp [probe,e] at hit
  | cons d p ih =>
    cases t with
    | var _ => cases hit
    | lam b => cases d <;> first | exact ih b hit | cases hit
    | app f a =>
      cases e : StableTerminalObservations.neutral f <;> cases d <;>
        simp [probe,e] at hit <;> exact ih _ hit

/-- The binder is specified by the variable address and lexical depth alone.
    After any further graph prefix the test is a real variable-to-binder
    loop on the new graph; neither the loop nor its node names need survive. -/
theorem lexical_loop_after (ct : t.Closed) (prefix_ : AG.GraphTrace (initialGraph t) g ss)
    (seen : guarded p (graphView g (.inl ())) (.var i)) (later : AG.GraphTrace g h ds) :
    (∃ edges, LampingBindingCursor.LexicalLoop h.net (.inl ()) p owner edges) ↔
      ∃ q, p = owner ++ .body :: q ∧ q.count .body = i := by
  have stable := persists ct prefix_ later seen
  obtain ⟨_,_,m,_,_,_,_,_,matching,_⟩ := LampingProjection.project ct h (prefix_.trans later)
  exact (LampingBindingCursor.binding_iff matching).symm.trans
    (LampingProjection.variable_owner (var_at p m.erase ((guarded_matches matching).mp stable)))

end S8S10.PortOrigin.CofinalTerminalObservations

