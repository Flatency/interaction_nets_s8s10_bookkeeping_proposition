import S8S10.ResidualInitialCut
import S8S10.AffineOccurrenceTransport
import S8S10.UniqueSourceUse

namespace S8S10.PortOrigin.ResidualCutDomain

open Development (Marked Mark)
open Source (Addr binderAt subtermAt)
open RepeatedSource (markAt)
open FiniteSourceHistory (initial step run)
open LampingResidualSockets (locate)
open LampingBinderCut (Window)
open PropagatedSocket (Socket)
open GroupedSocketDomain (Along)
open ResidualInitialCut (Exposure read move)

/-- A current position carries a real mark of the given input origin. -/
def At (s : Marked) (old now : Addr) : Prop := ∃ m, markAt s now = some m ∧ m.origin = old

def UniqueAt (s : Marked) (old now : Addr) : Prop :=
  At s old now ∧ ∀ p, At s old p → p = now

private theorem origin_iff : At s old p ↔ LampingResidualOrigins.originAt s p = some old :=
  Option.map_eq_some_iff.symm

/-- Uniqueness and existence are exactly the domain of the strict lookup,
    including when the marked state is unrelated to an initial term. -/
theorem locate_iff : UniqueAt s old p ↔ locate s old = some p := by
  constructor
  · rintro ⟨live,only⟩
    let xs := (FiniteSourceHistory.addresses s).filter fun q => LampingResidualOrigins.originAt s q == some old
    have inside : p ∈ xs := List.mem_filter.mpr ⟨SourceMarkWords.address_mem live.choose_spec.1,
      beq_iff_eq.mpr (origin_iff.mp live)⟩
    have single (q) (mem : q ∈ xs) : q = p :=
      only q (origin_iff.mpr (beq_iff_eq.mp (List.mem_filter.mp mem).2))
    have nd : xs.Nodup := List.filter_sublist.nodup (UniqueSourceUse.addresses_nodup s)
    have listEq : xs = [p] := by
      cases ev : xs with
      | nil => simp [ev] at inside
      | cons a rest =>
        have eq := single a (ev ▸ List.mem_cons_self)
        subst a
        cases rest with
        | nil => rfl
        | cons b rest =>
          have eq := single b (ev ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          subst b
          simp [ev] at nd
    unfold locate
    change (match xs with | [q] => some q | _ => none) = _
    rw [listEq]
  · intro h
    obtain ⟨here,only⟩ := LampingResidualSockets.locate_spec h
    exact ⟨origin_iff.mpr here,fun _ mem => only _ (origin_iff.mp mem)⟩

theorem affine_locate_iff (ran : run (initial t) pre = some s)
    (aff : AffineOccurrenceTransport.affine t pre = true) : At s old p ↔ locate s old = some p := by
  rw [← locate_iff]
  refine ⟨fun present => ⟨present,?_⟩,And.left⟩
  rintro q ⟨y,atY,ey⟩
  obtain ⟨x,atX,ex⟩ := present
  exact AffineOccurrenceTransport.unique ran aff atY atX (ey.trans ex.symm)

/-- The two lists are checked entry by entry in the actual arm order. -/
def PinMatches (R : Addr → Addr → Prop) (p q : Socket) : Prop :=
  Along R p.focus q.focus ∧ Along R p.uses q.uses

def Matches (R : Addr → Addr → Prop) (w cur : Window) : Prop :=
  cur.positive = w.positive ∧ ∀ i, PinMatches R (w.pins.pos.get i) (cur.pins.pos.get i) ∧
    PinMatches R (w.pins.neg.get i) (cur.pins.neg.get i)

private theorem pin_iff (law : ∀ a b, R a b ↔ locate s a = some b) (p q : Socket) :
    PinMatches R p q ↔
      (do return (⟨← p.focus.mapM (locate s),← p.uses.mapM (locate s)⟩ : Socket)) = some q := by
  cases q with
  | mk focus uses =>
    simp only [PinMatches,GroupedSocketDomain.map_iff law]
    cases p.focus.mapM (locate s) <;> cases p.uses.mapM (locate s) <;> simp

private theorem move_iff (law : ∀ a b, R a b ↔ locate s a = some b) :
    Matches R w cur ↔ move s w = some cur := by
  constructor
  · rintro ⟨role,axes⟩
    have a := (pin_iff law ..).mp (axes false).1
    have b := (pin_iff law ..).mp (axes true).1
    have c := (pin_iff law ..).mp (axes false).2
    have d := (pin_iff law ..).mp (axes true).2
    have rel : LampingResidualSockets.relocate s w.pins = some cur.pins := by
      exact Option.bind_eq_some_iff.mpr ⟨_,a,Option.bind_eq_some_iff.mpr ⟨_,b,
        Option.bind_eq_some_iff.mpr ⟨_,c,Option.bind_eq_some_iff.mpr ⟨_,d,rfl⟩⟩⟩⟩
    simp [move,rel,← role]
  · intro hit
    obtain ⟨_,rel,last⟩ := Option.bind_eq_some_iff.mp hit
    cases last
    obtain ⟨_,a,h⟩ := Option.bind_eq_some_iff.mp rel
    obtain ⟨_,b,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,c,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,d,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine ⟨rfl,fun i => ?_⟩
    cases i
    · exact ⟨(pin_iff law ..).mpr a,(pin_iff law ..).mpr c⟩
    · exact ⟨(pin_iff law ..).mpr b,(pin_iff law ..).mpr d⟩

/-- Every required use belongs to the contracting lambda. Every focus lies
    inside its argument. Both lists must provide at least one endpoint. -/
def AtCut (t : Term) (c : Addr) (p : Socket) : Prop :=
  p.uses ≠ [] ∧ (∀ v ∈ p.uses, binderAt t v = some (c ++ [.fn])) ∧
  p.focus ≠ [] ∧ ∀ q ∈ p.focus, (c ++ [Branch.arg]).isPrefixOf q = true

def SharedBeta (t : Term) (c : Addr) (w : Window) : Prop :=
  (∃ body arg, subtermAt t c = some (.app (.lam body) arg)) ∧
    ∀ i, AtCut t c (w.pins.pos.get i) ∧ AtCut t c (w.pins.neg.get i)

private theorem source_cut (redex : subtermAt t c = some (.app (.lam body) arg)) (atCut : AtCut t c pin) :
    LampingSocketAccess.sourceCut t pin = some c := by
  obtain ⟨nonempty,uses,live,focus⟩ := atCut
  cases h : pin.uses with
  | nil => contradiction
  | cons v vs =>
    have first := uses v (h ▸ List.mem_cons_self)
    have rest (a) (ha : a ∈ vs) := uses a (h ▸ List.mem_cons_of_mem v ha)
    have under (a) (ha : a ∈ pin.focus) := List.isPrefixOf_iff_prefix.mp (focus a ha)
    simp [LampingSocketAccess.sourceCut,h,first,redex,live,guard]
    rw [if_pos rest,if_pos under]
    rfl

theorem shared_iff : SharedBeta t c w ↔ w.pins.commonCut t = some c := by
  rw [ReturnCutExposure.common_iff]
  constructor
  · rintro ⟨⟨_,_,red⟩,ports⟩ i
    exact ⟨source_cut red (ports i).1,source_cut red (ports i).2⟩
  · intro cuts
    exact ⟨(LampingSocketAccess.cut_lexical (cuts false).1).1,fun i =>
      ⟨(LampingSocketAccess.cut_lexical (cuts i).1).2,(LampingSocketAccess.cut_lexical (cuts i).2).2⟩⟩

/-- The domain mentions only an original graph window, actual marked
    occurrences in the current syntax, and that syntax's common beta. -/
def Domain (R : Addr → Addr → Prop) (g : Net Tag) (k : ProducerBindingTransport.Key) (s : Marked) (c : Addr) : Prop :=
  ∃ old cur, LampingBinderCut.window g k = some old ∧ Matches R old cur ∧ SharedBeta s.erase c cur

private theorem domain_iff (law : ∀ a b, R a b ↔ locate s a = some b) :
    (∃ e, read g k s = some e ∧ e.cut = c) ↔ Domain R g k s c := by
  constructor
  · rintro ⟨e,hit,rfl⟩
    obtain ⟨⟨old,win,moved⟩,common,_,_⟩ := ResidualInitialCut.read_spec hit
    exact ⟨old,e.window,win,(move_iff law).mpr moved,shared_iff.mpr common⟩
  · rintro ⟨old,cur,win,axes,beta⟩
    have current := (move_iff law).mp axes
    have common := shared_iff.mp beta
    obtain ⟨fresh,fire⟩ := InitialCutDecision.fires _ common
    have one : run (initial s.erase) [c] = some fresh := by simp [run,fire]
    obtain ⟨u,other,_⟩ := SourceHistoryContext.replay_same_addresses (FiniteSourceHistory.initial_erase s.erase) one
    have actual : step s c = some u := by simpa [run] using other
    exact ⟨⟨cur,c,u,fresh⟩,by simp [ResidualInitialCut.read,win,current,common,actual,fire],rfl⟩

theorem read_iff : (∃ e, read g k s = some e ∧ e.cut = c) ↔ Domain (UniqueAt s) g k s c :=
  domain_iff fun _ _ => locate_iff

/-- On a legal affine prefix each actual mark suffices. No candidate
    successor, fuel bound, final table, or normal form is needed. -/
theorem affine_iff (ran : run (initial t) pre = some s) (aff : AffineOccurrenceTransport.affine t pre = true) :
    (∃ e, read g k s = some e ∧ e.cut = c) ↔ Domain (At s) g k s c :=
  domain_iff fun _ _ => affine_locate_iff ran aff

/-- The forward construction preserves the particular window supplied by
    the caller, including arm order, multiplicities and positive role. -/
theorem expose (ran : run (initial t) pre = some s) (aff : AffineOccurrenceTransport.affine t pre = true)
    (win : LampingBinderCut.window g k = some old) (axes : Matches (At s) old cur)
    (beta : SharedBeta s.erase c cur) :
    ∃ e, read g k s = some e ∧ e.window = cur ∧ e.cut = c := by
  obtain ⟨e,found,atC⟩ := (affine_iff ran aff).mpr ⟨old,cur,win,axes,beta⟩
  obtain ⟨⟨original,first,motion⟩,_,_,_⟩ := ResidualInitialCut.read_spec found
  cases Option.some.inj (win.symm.trans first)
  have planned := (move_iff (fun _ _ => affine_locate_iff ran aff)).mp axes
  exact ⟨e,found,Option.some.inj (motion.symm.trans planned),atC⟩

end S8S10.PortOrigin.ResidualCutDomain
