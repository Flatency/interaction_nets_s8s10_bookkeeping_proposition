import S8S10.LampingBindingLoss

namespace S8S10.PortOrigin.LampingBindingProbe

open Lamping Graph AG Lambda.Labelled
open LampingBindingLoss
open LampingProjection (encode direction)
open LampingResidualOrigins (atom)
open Source (Addr)

private theorem stamp (found : Source.subtermAt t p = some node) :
    tag (checkpoint t) p = some (atom p) := by
  simpa only [tag,LampingResidualOrigins.initial_origin found,Option.map_some] using
    LampingResidualOrigins.history_atoms (History.nil (checkpoint t)) rfl p

/-- Check arbitrary proposed bindings, including incorrect owners and missing
    addresses. Stamping both endpoints prevents a different copy from witnessing a query. -/
theorem tagged_iff :
    Tagged (checkpoint t) ws ↔ ∃ e ∈ ws, Source.binderAt t e.1 = some e.2 := by
  constructor
  · rintro ⟨⟨v,b⟩,mem,x,y,live,hx,hy⟩
    have bound := (LampingWirePreimages.binds_iff (checkpoint_erase t)).mp live
    obtain ⟨body,q,path,lam,leaf⟩ := LexicalSubterm.binder_iff.mp bound
    have varAt : Source.subtermAt t x = some (.var (q.count .body)) := by
      rw [path,LampingProjection.descend lam]; exact leaf
    have ex : x = v := LampingResidualOrigins.atom_inj (Option.some.inj ((stamp varAt).symm.trans hx))
    have ey : y = b := LampingResidualOrigins.atom_inj (Option.some.inj ((stamp lam).symm.trans hy))
    exact ⟨_,mem,ex ▸ ey ▸ bound⟩
  · rintro ⟨⟨v,b⟩,mem,bound⟩
    change Source.binderAt t v = some b at bound
    obtain ⟨body,q,path,lam,leaf⟩ := LexicalSubterm.binder_iff.mp bound
    have varAt : Source.subtermAt t v = some (.var (q.count .body)) := by
      rw [path,LampingProjection.descend lam]; exact leaf
    exact ⟨(v,b),mem,v,b,(LampingWirePreimages.binds_iff (checkpoint_erase t)).mpr bound,stamp varAt,stamp lam⟩

variable {B : Type} [FiniteNames B] {g : ActualNet B} {root : B} {dirs : B → Bool}

/-- A loss is evidence only for a binding that existed at the checkpoint.
    There is no validity assumption on any of the proposed wires. -/
theorem recorded_iff (aligned : Aligned g root (checkpoint t) frames)
    (dom : ExposureScheduling.AuxExposureDomain g root (checkpoint t).erase dirs) (closed : t.Closed) :
    Recorded root ws g (checkpoint t) frames ↔ ∃ e ∈ ws, Source.binderAt t e.1 = some e.2 := by
  rw [← tagged_iff,Recorded]
  have ct : Lambda.Closed (checkpoint t).erase := checkpoint_erase t ▸ (LampingProjection.index_scoped t 0).mpr closed
  rw [loss_iff aligned dom ct]
  exact ⟨fun h => h.elim (endpoint_pullback aligned dom ct) And.left,fun h => by
    by_cases live : OnGraph (endAt g (checkpoint t) frames).1 root (endAt g (checkpoint t) frames).2 ws
    · exact .inl live
    · exact .inr ⟨h,live⟩⟩

theorem recorded_singleton (aligned : Aligned g root (checkpoint t) frames)
    (dom : ExposureScheduling.AuxExposureDomain g root (checkpoint t).erase dirs) (closed : t.Closed) :
    Recorded root [(v,b)] g (checkpoint t) frames ↔ Source.binderAt t v = some b := by
  simp [recorded_iff aligned dom closed]

/-- One annotation of the whole physical continuation answers *all* proposed
    variable/owner queries, so an observer cannot choose a trajectory per owner. -/
theorem continuation {t u : Term} (ct : t.Closed) {g : ActualNet (Boundary (encode t))}
    (reach : GraphReachable (ActualNet.initial (encode t)) g) (matched : Matches g.net (.inl ()) (encode u))
    {path : List (Move (Boundary (encode t)))} (leg : Legal g path) :
    ∃ frames : List (LampingBindingLoss.Frame (Boundary (encode t))), moves frames = path ∧ Aligned g (.inl ()) (checkpoint u) frames ∧
      ∀ v b, Recorded (.inl ()) [(v,b)] g (checkpoint u) frames ↔ Source.binderAt u v = some b := by
  obtain ⟨_,tr⟩ := reach
  have closed := (LampingProjection.index_scoped t 0).mpr ct
  obtain ⟨_,red,_,m⟩ := AG.initial_trace_soundness _ closed _ _ tr
  have cu : u.Closed := (LampingProjection.index_scoped _ _).mp (m.unique matched ▸ red.scoped closed)
  have dom := reachable_domain closed ⟨_,tr⟩ (show Matches g.net (.inl ()) (checkpoint u).erase by rwa [checkpoint_erase])
  obtain ⟨frames,same,aligned⟩ := annotate leg dom
    (show Lambda.Closed (checkpoint u).erase by rw [checkpoint_erase]; exact (LampingProjection.index_scoped _ _).mpr cu)
  exact ⟨frames,same,aligned,fun _ _ => recorded_singleton aligned dom cu⟩

/-- In λx.λy.x the inner lambda is a genuine node, and remains an incorrect
    owner even if a later graph prefix loses the tested incidence. -/
example (a : Aligned g root (checkpoint (.lam (.lam (.var 1)))) fs)
    (dom : ExposureScheduling.AuxExposureDomain g root (checkpoint (.lam (.lam (.var 1)))).erase dirs) :
    ¬ Recorded root [([.body,.body],[.body])] g (checkpoint (.lam (.lam (.var 1)))) fs := by
  rw [recorded_singleton a dom (by simp [Term.Closed, Term.Scoped])]
  decide

end S8S10.PortOrigin.LampingBindingProbe
