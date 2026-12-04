import S8S10.PortHistory

namespace S8S10.PortOrigin.PortHistory

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (initial run)
open LampingProjection (encode AccessBinds)
open Lamping.AG (ActualNet Boundary GraphTrace)
open LampingCheckpointWires (after seed)
open AddressWireTransport (atAddress)

def History.firstScript (h : History t q ps s) : List Addr :=
  match h with
  | @History.start _ _ xs _ _ => xs
  | .cross old _ _ _ => old.firstScript

theorem History.first_prefix (h : History t q ps s) : h.firstScript <+: ps := by
  induction h with
  | start => exact ⟨[],by simp [firstScript]⟩
  | @cross _ _ _ ds _ old side w leg ih =>
    obtain ⟨suffix_,eq⟩ := ih
    exact ⟨suffix_ ++ ds,by simp only [firstScript,← eq,List.append_assoc]⟩

noncomputable def checkpointRead (t : Term) (ps : List Addr) (base : Marked) (access : Addr → Addr → Prop) : Read :=
  fun w xs u => w.graph (atAddress u (after (seed base access) base (xs.drop ps.length))) t u

theorem from_checkpoint (base : run (initial t) ps = some s) (h : History t q xs u)
    (early : ps <+: h.firstScript) {access : Addr → Addr → Prop}
    (valid : ∀ {ds v}, run s ds = some v → ∀ a b, atAddress v (after (seed s access) s ds) a b ↔ Source.binderAt v.erase a = some b) :
    h.read (checkpointRead t ps s access) = h.read (sourceRead t) := by
  have endpoint {ys v} (head : ps <+: ys) (go : run (initial t) ys = some v) (w : Window) :
      checkpointRead t ps s access w ys v = sourceRead t w ys v := by
    obtain ⟨suffix_,rfl⟩ := head
    have tail_ : run s suffix_ = some v := by simpa [FiniteSourceHistory.run_append,base] using go
    simp only [checkpointRead,sourceRead,List.drop_left]
    exact w.same (valid tail_)
  induction h with
  | start w legal => exact endpoint early legal w
  | cross prior side w leg ih =>
    have head := early.trans (History.cross prior side w leg).first_prefix
    simp only [History.read,ih early,endpoint head (History.cross prior side w leg).legal w]

/-- One finite actual Flatency trace supplies the common checkpoint for
    arbitrarily many port reads. Between observations source beta steps need
    not complete a family. Upstream administrative work can follow the trace
    before the wire is transported, with identical positive and partial rows. -/
theorem projected (ct : t.Closed) {G : ActualNet (Boundary (Lamping.Lambda.Labelled.initLabels (encode t)).erase)}
    (pre : GraphTrace (ActualNet.initial _) G schemas) :
    ∃ ps s, run (initial t) ps = some s ∧ ∀ {G' ss}, GraphTrace G G' ss → LampingAdministrativeBindings.Administrative ss →
      ∀ {q xs u} (h : History t q xs u), ps <+: h.firstScript →
        h.read (checkpointRead t ps s (AccessBinds G'.net (.inl ()))) = h.read (sourceRead t) := by
  obtain ⟨ps,s,leg,stable⟩ := AddressWireTransport.projected ct pre
  refine ⟨ps,s,leg,?_⟩
  intro G' ss trace aux q xs u h early
  exact from_checkpoint leg h early (stable trace aux)

end S8S10.PortOrigin.PortHistory
