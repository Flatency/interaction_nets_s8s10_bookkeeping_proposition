import S8S10.ResidualInitialCut
import S8S10.FirstForkUnused

namespace S8S10.PortOrigin.ResidualGroupedAgreement

open Development (Marked Mark)
open Source (Addr binderAt)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial run)
open PropagatedSocket (Socket)
open LampingResidualSockets (locate)
open SourceReportSchedules (Selects)

private theorem map_forward {xs : List α} {f : α → Option β}
    (mapped : xs.mapM f = some ys) (mem : a ∈ xs) : ∃ b ∈ ys, f a = some b := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at mapped
    obtain ⟨y,atY,h⟩ := Option.bind_eq_some_iff.mp mapped
    obtain ⟨rest,tail,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp mem with rfl | below
    · exact ⟨_,List.mem_cons_self,atY⟩
    · obtain ⟨b,hb,ok⟩ := ih tail below
      exact ⟨b,List.mem_cons_of_mem _ hb,ok⟩

private theorem pin_uses {s : Marked} {p q : Socket}
    (mapped : (do return (⟨← p.focus.mapM (locate s),← p.uses.mapM (locate s)⟩ : Socket)) = some q) :
    p.uses.mapM (locate s) = some q.uses := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp mapped
  obtain ⟨_,uses,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact uses

theorem uses_mapped (moved : ResidualInitialCut.move s w = some cur) (b : Bool) :
    (w.pins.pos.get b).uses.mapM (locate s) = some (cur.pins.pos.get b).uses ∧
    (w.pins.neg.get b).uses.mapM (locate s) = some (cur.pins.neg.get b).uses := by
  obtain ⟨p,rel,last⟩ := Option.bind_eq_some_iff.mp moved
  cases last
  obtain ⟨_,a,h⟩ := Option.bind_eq_some_iff.mp rel
  obtain ⟨_,b',h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,c,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,d,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  cases b
  · exact ⟨pin_uses a,pin_uses c⟩
  · exact ⟨pin_uses b',pin_uses d⟩

private theorem at_origin (ct : t.Closed) (ran : run (initial t) ps = some s)
    (moved : locate s use = some v) (edge : binderAt s.erase v = some a)
    (owner : markAt s a = some binder) : binderAt t use = some binder.origin := by
  obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp (LampingResidualSockets.locate_spec moved).1
  exact eq ▸ FirstForkUnused.original ct ran ((VariablePortReference.owner_iff ran).mpr ⟨v,a,hx,owner,edge⟩)

/-- Uses from opposite arms of a relocated common cut were bound by the
    same lambda in the input, regardless of which reductions exposed it. -/
theorem same_owner (ct : t.Closed) (ran : run (initial t) pre = some s)
    (moved : ResidualInitialCut.move s w = some cur) (cut : cur.pins.commonCut s.erase = some c)
    (pu : a ∈ (w.pins.pos.get i).uses) (nv : b ∈ (w.pins.neg.get j).uses) :
    ∃ m, markAt s (c ++ [.fn]) = some m ∧ binderAt t a = some m.origin ∧ binderAt t b = some m.origin := by
  obtain ⟨v,hv,lv⟩ := map_forward (uses_mapped moved i).1 pu
  obtain ⟨z,hz,lz⟩ := map_forward (uses_mapped moved j).2 nv
  have parts := (ReturnCutExposure.common_iff _).mp cut
  have left := (LampingSocketAccess.cut_lexical (parts i).1).2.2.1 v hv
  have right := (LampingSocketAccess.cut_lexical (parts j).2).2.2.1 z hz
  obtain ⟨m,own⟩ := Option.isSome_iff_exists.mp (LexicalWireMarks.total s left).2
  exact ⟨m,own,at_origin ct ran lv left own,at_origin ct ran lz right own⟩

/-- Successful residual exposure excludes old grouped COMM on every
    script, including scripts unrelated to the one that exposed the cut. -/
theorem no_group_comm (ct : t.Closed) (ran : run (initial t) pre = some s)
    (rd : ResidualInitialCut.read g k s = some e) :
    ¬ Selects BinderSubtreeReference.sourceRows t g k false := by
  obtain ⟨⟨old,win,moved⟩,cut,_,_⟩ := ResidualInitialCut.read_spec rd
  rintro ⟨xs,rows,⟨sockets,ans,_,found,_,seen,rfl⟩,pick⟩
  obtain ⟨i,j,missing⟩ := OldGroupedCutAgreement.window_missing win
  obtain ⟨_,_,u,_,_,later,loc,read⟩ := seen i
  have all := (((BindingChoice.select_eq_some_iff _ _).mp pick).2 false).mpr rfl i j
  obtain ⟨_,wire⟩ := (FirstForkCertificate.cell_iff loc read).mp (all.mp (Patch.supports_comm i j))
  apply missing
  apply OldGroupedCutAgreement.grouped_wire_of_owners win _ found later wire
  intro a ha b hb
  obtain ⟨m,_,one,two⟩ := same_owner ct ran moved cut ha hb
  exact ⟨m.origin,one,two⟩

end S8S10.PortOrigin.ResidualGroupedAgreement
