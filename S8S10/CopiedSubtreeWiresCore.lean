import S8S10.PropagatedSocketCore
import S8S10.SourceEventCells

namespace S8S10.PortOrigin.CopiedSubtreeWires

open Source (Addr binderAt subtermAt)
open Development (Marked Mark)
open RepeatedSource (markAt)
open RepeatedLocalHistory (subtree)
open FiniteSourceHistory (Reach initial step addresses)
open PropagatedSocket (Socket wires)

/-- One use substituted at a contextual beta, and one syntax node
    anywhere inside its argument. Both coordinates are in the pre-state. -/
structure Copy (body arg : Marked) where
  use : Addr
  object : Addr
  variableMark : Mark
  objectMark : Mark
  bound : subtermAt body.erase use = some (.var (use.count .body))
  atUse : markAt body use = some variableMark
  focus : markAt arg object = some objectMark

def Copy.socket (c : Copy body arg) (cut : Addr) : Socket :=
  ⟨[cut ++ .arg :: c.object],[cut ++ .fn :: .body :: c.use]⟩

def Copy.root (c : Copy body arg) (cut : Addr) : Addr := cut ++ (c.use ++ c.object)

/-- Invert the two decoded parents to recover the exact residual address,
    including after an arbitrary earlier source history. -/
theorem root_iff (reachable : Reach (initial t) before) (fire : step before cut = some after_)
    (redex : subtree before cut = some (.app am (.lam lm body) arg)) (c : Copy body arg) :
    SourceEventOrigins.read before after_ path =
      some [cut ++ .fn :: .body :: c.use,cut ++ .arg :: c.object] ↔ path = c.root cut := by
  have exactRead := SourceEventOrigins.copied reachable fire redex c.bound c.atUse c.focus
  constructor
  · intro observed
    obtain ⟨m,left,hl⟩ := Option.bind_eq_some_iff.mp observed
    obtain ⟨n,right,hr⟩ := Option.bind_eq_some_iff.mp exactRead
    exact SourceMarkWords.origins_collision_free reachable (.cons fire (.refl _)) left right (hl.trans hr.symm)
  · rintro rfl
    exact exactRead

/-- The complete list denotes exactly the lexical wires below this
    copied root. A wire may lead to a lambda outside the selected subtree. -/
theorem wire_iff (reachable : Reach (initial t) before) (fire : step before cut = some after_)
    (redex : subtree before cut = some (.app am (.lam lm body) arg)) (c : Copy body arg) :
    (v,l) ∈ wires before after_ (c.socket cut) ↔
      binderAt after_.erase v = some l ∧ v ∈ addresses after_ ∧ (c.root cut).isPrefixOf v = true := by
  rw [PropagatedSocket.mem_wires]
  constructor
  · rintro ⟨lex,hv,p,_,under,use,hu,obj,ho,seen⟩
    obtain rfl : use = _ := List.mem_singleton.mp hu
    obtain rfl : obj = _ := List.mem_singleton.mp ho
    exact ⟨lex,hv,(root_iff reachable fire redex c).mp seen ▸ under⟩
  · rintro ⟨lex,hv,under⟩
    have seen := (root_iff reachable fire redex c).mpr rfl
    obtain ⟨_,atRoot,_⟩ := Option.bind_eq_some_iff.mp seen
    exact ⟨lex,hv,_,SourceMarkWords.address_mem atRoot,under,_,List.mem_singleton_self _,
      _,List.mem_singleton_self _,seen⟩

/-- The two ports can designate different uses and different subterms.
    A shared witness is exactly a lexical edge below both decoded roots. -/
theorem cell_iff (reachable : Reach (initial t) before) (fire : step before cut = some after_)
    (redex : subtree before cut = some (.app am (.lam lm body) arg)) (a b : Copy body arg) :
    (v,l) ∈ (wires before after_ (a.socket cut)).filter (wires before after_ (b.socket cut)).contains ↔
      binderAt after_.erase v = some l ∧ v ∈ addresses after_ ∧
        (a.root cut).isPrefixOf v = true ∧ (b.root cut).isPrefixOf v = true := by
  rw [List.mem_filter,List.contains_iff_mem,wire_iff reachable fire redex,wire_iff reachable fire redex]
  exact ⟨fun ⟨⟨h,m,p⟩,_,_,q⟩ => ⟨h,m,p,q⟩,fun ⟨h,m,p,q⟩ => ⟨⟨h,m,p⟩,h,m,q⟩⟩

private theorem variable_prefix (x : subtermAt t p = some (.var i)) (y : subtermAt t q = some (.var j))
    (same : p ++ rest = q ++ tail) : p = q := by
  induction p generalizing t q with
  | nil =>
    obtain rfl : t = .var i := by simpa [subtermAt] using x
    cases q with
    | nil => rfl
    | cons b _ => cases b <;> cases y
  | cons b p ih =>
    cases q with
    | nil =>
      obtain rfl : t = .var j := by simpa [subtermAt] using y
      cases b <;> cases x
    | cons d q =>
      obtain ⟨rfl,suffix⟩ := List.cons.inj same
      cases t <;> cases b <;> first | exact congrArg _ (ih x y suffix) | cases x

/-- Two different substituted variable leaves cannot contribute a common
    lexical wire, even if the focus subtrees themselves contain binders. -/
theorem same_use_of_wire (reachable : Reach (initial t) before) (fire : step before cut = some after_)
    (redex : subtree before cut = some (.app am (.lam lm body) arg)) (a b : Copy body arg)
    (shared : (v,l) ∈ (wires before after_ (a.socket cut)).filter (wires before after_ (b.socket cut)).contains) :
    a.use = b.use := by
  obtain ⟨_,_,x,y⟩ := (cell_iff reachable fire redex a b).mp shared
  obtain ⟨xs,hx⟩ := List.isPrefixOf_iff_prefix.mp x
  obtain ⟨ys,hy⟩ := List.isPrefixOf_iff_prefix.mp y
  apply variable_prefix a.bound b.bound (rest := a.object ++ xs) (tail := b.object ++ ys)
  exact List.append_cancel_left (by simpa [Copy.root,List.append_assoc] using hx.trans hy.symm :
    cut ++ (a.use ++ (a.object ++ xs)) = cut ++ (b.use ++ (b.object ++ ys)))

/-- An input variable bound inside the argument occurs below both foci.
    The cell is occupied exactly when the two substituted uses coincide.
    Neither the two use addresses nor the two focus addresses need agree
    as inputs to this theorem. -/
theorem occupied_iff (reachable : Reach (initial t) before) (fire : step before cut = some after_)
    (redex : subtree before cut = some (.app am (.lam lm body) arg)) (a b : Copy body arg)
    (owned : CopiedSourceBinder.Owns arg.erase owner inside)
    (marked : markAt arg (owner ++ .body :: inside) = some mark)
    (belowA : a.object <+: owner ++ .body :: inside) (belowB : b.object <+: owner ++ .body :: inside) :
    (∃ w, w ∈ (wires before after_ (a.socket cut)).filter (wires before after_ (b.socket cut)).contains) ↔
      a.use = b.use := by
  constructor
  · rintro ⟨⟨v,l⟩,shared⟩
    exact same_use_of_wire reachable fire redex a b shared
  · intro same
    let var := cut ++ (a.use ++ (owner ++ .body :: inside))
    let lam := cut ++ (a.use ++ owner)
    have lex := (SourceEventCells.lexical fire redex owned a.bound a.bound).mpr rfl
    have read := SourceEventOrigins.copied reachable fire redex a.bound a.atUse marked
    obtain ⟨_,pos,_⟩ := Option.bind_eq_some_iff.mp read
    refine ⟨(var,lam),(cell_iff reachable fire redex a b).mpr ⟨by simpa [var,lam,List.append_assoc] using lex,
      SourceMarkWords.address_mem pos,?_,?_⟩⟩
    · obtain ⟨tail,h⟩ := belowA
      exact List.isPrefixOf_iff_prefix.mpr ⟨tail,by simp [var,Copy.root,← h,List.append_assoc]⟩
    · obtain ⟨tail,h⟩ := belowB
      exact List.isPrefixOf_iff_prefix.mpr ⟨tail,by simp [var,Copy.root,same,← h,List.append_assoc]⟩

end S8S10.PortOrigin.CopiedSubtreeWires
