import S8S10.LampingCommonCut
import S8S10.LampingRootFanBindings

namespace S8S10.PortOrigin.LampingResidualSockets

open Lamping
open Development (Marked)
open Source (Addr)
open FiniteSourceHistory (initial run step addresses)
open LampingProjection (encode direction address familyAt)
open LampingCommonCut (Ports)
open PropagatedSocket (Socket)
open LampingResidualOrigins (originAt)
open LampingBindingCursor (LexicalLoop)

/-- Only a unique surviving occurrence can relocate an unqualified input
    address. Erased and multiply represented pins both remain unresolved. -/
def locate (s : Marked) (old : Addr) : Option Addr :=
  match (addresses s).filter (fun q => originAt s q == some old) with
  | [q] => some q
  | _ => none

theorem locate_spec (found : locate s old = some q) :
    originAt s q = some old ∧ ∀ r, originAt s r = some old → r = q := by
  unfold locate at found
  split at found <;> try contradiction
  cases found
  rename_i _ fibre
  constructor
  · have mem : q ∈ (addresses s).filter (fun pos => originAt s pos == some old) :=
      fibre ▸ List.mem_singleton_self q
    exact beq_iff_eq.mp (List.mem_filter.mp mem).2
  · intro r atOld
    obtain ⟨m,read,_⟩ := Option.map_eq_some_iff.mp atOld
    exact List.mem_singleton.mp (fibre ▸ List.mem_filter.mpr
      ⟨SourceMarkWords.address_mem read,beq_iff_eq.mpr atOld⟩)

private def movePin (s : Marked) (pin : Socket) : Option Socket := do
  return ⟨← pin.focus.mapM (locate s), ← pin.uses.mapM (locate s)⟩

def relocate (s : Marked) (ports : Ports) : Option Ports := do
  return ⟨⟨← movePin s ports.pos.first, ← movePin s ports.pos.second⟩,
    ⟨← movePin s ports.neg.first, ← movePin s ports.neg.second⟩⟩

structure Window where
  cut : Addr
  pins : Ports
  next : Marked

/-- Positions in the single contraction are relative to the current term.
    The relocation above uses the history from the original input. -/
def window (s : Marked) (pins : Ports) : Option Window := do
  let current ← relocate s pins
  let cut ← current.commonCut s.erase
  let u ← step (initial s.erase) cut
  return ⟨cut,current,u⟩

def Window.rows (w : Window) (t : Term) (i j : Bool) : Option (List PropagatedSocket.Wire) :=
  (w.pins.rows t w.next i j : Option (List PropagatedSocket.Wire)).map fun ws => ws.filter (fun pair => w.cut.isPrefixOf pair.1)

def observe (t : Term) (pins : Ports) (ps : List Lambda.Path) : Option (LampingPrefixObservation.Cells PropagatedSocket.Wire) := do
  let s ← run (initial t) (ps.map address)
  let w ← window s pins
  let members ← familyAt (encode t) ps (w.cut.map direction)
  guard (LampingFamilyWindow.Isolated members w.cut w.cut)
  return w.rows s.erase

private theorem shape {a b : Marked} (same : a.erase = b.erase) : addresses a = addresses b := by
  induction a generalizing b <;> cases b <;> simp_all [Marked.erase,addresses]
  case lam.lam => rename_i ih; rw [ih rfl]
  case app.app => rename_i ihf iha; rw [ihf rfl,iha rfl]

/-- Arbitrary permutation-equivalent source expansions give identical
    four cells, including failure to decode. Neither history supplies a key
    equality or an equality of chronological copy words. -/
theorem permutation {l r : Lambda.ParallelHistory (encode t) dst} (perm : Lambda.PermEq l r) (pins : Ports) :
    observe t pins l.derivation.paths = observe t pins r.derivation.paths := by
  obtain ⟨a,b,left,right,ea,eb,origins⟩ := LampingResidualOrigins.permutation perm
    (congrArg encode (FiniteSourceHistory.initial_erase t))
  have termEq := LampingProjection.encode_injective (ea.trans eb.symm)
  have same : locate a = locate b := by
    funext old
    simp only [locate,shape termEq,origins]
  have moved : relocate a pins = relocate b pins := by simp only [relocate,movePin,same]
  have win : window a pins = window b pins := by simp only [window,moved,termEq]
  let original := Lambda.Labelled.initLabels (encode t)
  have start : original.erase = encode t := Lambda.Labelled.erase_initLabels _
  obtain ⟨_,hl,_⟩ := Lambda.Labelled.lift_history l.derivation.valid original start
  obtain ⟨_,hr,_⟩ := Lambda.Labelled.lift_history r.derivation.valid original start
  cases Lambda.Labelled.PermEq.labelled_unique perm start hl hr
  simp only [observe,left,right,Option.bind_eq_bind,Option.bind_some,win,termEq,familyAt,hl.replay,hr.replay,original]

private theorem directions (p : Addr) : address (p.map direction) = p := by
  induction p with
  | nil => rfl
  | cons d ds ih => cases d <;> exact congrArg (_ :: ·) ih

/-- One actual Lamping beta interprets every cell, including empty cells.
    Other family members may fire elsewhere. Owners may lie outside the cut. -/
theorem graph_rows (ct : t.Closed) (past : Lambda.ParallelHistory (encode t) mid)
    (whole : Lambda.CompleteDerivation past) (ran : run (initial t) (past.derivation.paths.map address) = some s)
    (found : window s pins = some w) (family : familyAt (encode t) past.derivation.paths (w.cut.map direction) = some members)
    (apart : LampingFamilyWindow.Isolated members w.cut w.cut) :
    ∃ before after_, LampingProjection.FamilyAccess (encode t) mid (Lambda.Marked.mark members mid).dev.erase
      members before after_ ∧ ∀ i j v b, (∃ ws, w.rows s.erase i j = some ws ∧ (v,b) ∈ ws) ↔
        w.cut <+: v ∧ LampingSocketAccess.Selects (w.pins.pos.get i) (initial s.erase) w.next v ∧
        LampingSocketAccess.Selects (w.pins.neg.get j) (initial s.erase) w.next v ∧
        ∃ edges, LexicalLoop after_.net (.inl ()) v b edges := by
  obtain ⟨a,ra,eq⟩ := LampingProjection.replay_history past.derivation.valid
    (congrArg encode (FiniteSourceHistory.initial_erase t))
  cases Option.some.inj (ra.symm.trans ran)
  subst mid
  obtain ⟨ports,_,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨cut,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨next,fire,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have beta := LampingProjection.beta_at fire
  rw [FiniteSourceHistory.initial_erase] at beta
  obtain ⟨u,lifted,endEq⟩ := LampingProjection.step_of_beta_at beta
  rw [directions] at lifted
  obtain ⟨_,before,after_,fam,stage,locality⟩ := LampingFamilyWindow.realize ct past whole ran ⟨_,beta.redex⟩
  cases Option.some.inj (fam.symm.trans family)
  obtain ⟨_,z,_,_,_,_,matching,binds⟩ := locality apart lifted
  refine ⟨before,after_,stage,?_⟩
  intro i j v b
  have bind {q : Addr} : (∃ edges, LexicalLoop after_.net (.inl ()) (cut ++ q) b edges) ↔
      Source.binderAt next.erase (cut ++ q) = some b := by
    rw [← LampingBindingCursor.binding_iff matching,← LampingProjection.accessBinds_iff _ _ matching,
      binds,LampingProjection.encode_injective endEq]
  have side (pin : Socket) : (v,b) ∈ PropagatedSocket.wires (initial s.erase) next pin ↔
      Source.binderAt next.erase v = some b ∧ LampingSocketAccess.Selects pin (initial s.erase) next v :=
    PropagatedSocket.mem_wires
  simp only [Window.rows,LampingCommonCut.Ports.rows,Option.map_some,Option.some.injEq,exists_eq_left',
    List.mem_filter,List.contains_iff_mem,side,List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨⟨⟨bound,hp⟩,_,hn⟩,inside⟩
    obtain ⟨q,rfl⟩ := inside
    exact ⟨List.prefix_append _ _,hp,hn,bind.mpr bound⟩
  · rintro ⟨⟨q,rfl⟩,hp,hn,loop⟩
    exact ⟨⟨⟨bind.mp loop,hp⟩,bind.mp loop,hn⟩,List.prefix_append _ _⟩

end S8S10.PortOrigin.LampingResidualSockets
