import S8S10.VisibleTerminalReference
import S8S10.LampingTerminalPaths

namespace S8S10.PortOrigin.AddressReadback

open Lamping
open LampingProjection (encode LampingResult)
open VisibleTerminalReference (Halt NormalHalts Frozen)

abbrev Query := Lambda.Path → Option AG.AccessShape

/-- Ask about the root constructor, then recurse only into its actual children.
    Fuel bounds syntax depth. The query itself may use a separate traversal. -/
def assemble (ask : Query) : Nat → Lambda.Path → Option Term
  | 0,_ => none
  | k+1,p => do
    match ← ask p with
    | .var i => return .var i
    | .lam => return .lam (← assemble ask k (p ++ [.body]))
    | .app => return .app (← assemble ask k (p ++ [.fn])) (← assemble ask k (p ++ [.arg]))

def Fits (ask : Query) (p : Lambda.Path) : Term → Prop
  | .var i => ask p = some (.var i)
  | .lam b => ask p = some .lam ∧ Fits ask (p ++ [.body]) b
  | .app f a => ask p = some .app ∧ Fits ask (p ++ [.fn]) f ∧ Fits ask (p ++ [.arg]) a

theorem fits_iff (t : Term) (p : Lambda.Path) : Fits ask p t ↔
    ∀ q s, Lambda.subtermAt (encode t) q = some s → ask (p ++ q) = some (AG.syntaxShape s) := by
  induction t generalizing p with
  | var i =>
    constructor
    · intro h q s sub
      cases q with
      | nil => cases sub; simpa using h
      | cons d q => cases d <;> cases sub
    · intro h; simpa using h [] _ rfl
  | lam b ih =>
    constructor
    · rintro ⟨here,body⟩ q s sub
      cases q with
      | nil => cases sub; simpa using here
      | cons d q =>
        cases d with
        | fn | arg => cases sub
        | body => simpa using (ih _).mp body q s sub
    · intro h
      exact ⟨by simpa using h [] _ rfl,(ih _).mpr (fun q s sub => by simpa using h (.body::q) s sub)⟩
  | app f a lf ra =>
    constructor
    · rintro ⟨here,fn,arg⟩ q s sub
      cases q with
      | nil => cases sub; simpa using here
      | cons d q =>
        cases d with
        | body => cases sub
        | fn => simpa using (lf _).mp fn q s sub
        | arg => simpa using (ra _).mp arg q s sub
    · intro h
      exact ⟨by simpa using h [] _ rfl,(lf _).mpr (fun q s sub => by simpa using h (.fn::q) s sub),
        (ra _).mpr (fun q s sub => by simpa using h (.arg::q) s sub)⟩

def depth : Term → Nat
  | .var _ => 1
  | .lam b => depth b + 1
  | .app f a => max (depth f) (depth a) + 1

theorem assembled (k : Nat) (t : Term) (p : Lambda.Path) :
    assemble ask k p = some t ↔ Fits ask p t ∧ depth t ≤ k := by
  induction k generalizing t p with
  | zero => cases t <;> simp [assemble,depth]
  | succ k ih =>
    cases pick : ask p with
    | none => cases t <;> simp [assemble,pick,Fits]
    | some shape =>
      cases shape <;> cases t <;>
        simp [assemble,pick,Fits,depth,Option.bind_eq_some_iff,
          ih, Nat.max_le,and_assoc,and_left_comm,and_comm]

/-- Check the ancestors of the requested address before consulting the
    final cell. A reply on the wrong side of a variable is ignored. -/
def lookup (ask : Query) (p : Lambda.Path) : Lambda.Path → Option AG.AccessShape
  | [] => ask p
  | d::q => match ask p, d with
    | some .lam, .body | some .app, .fn | some .app, .arg => lookup ask (p ++ [d]) q
    | _,_ => none

theorem lookup_of_fits (t : Term) (fit : Fits ask p t) (q : Lambda.Path) :
    lookup ask p q = (Lambda.subtermAt (encode t) q).map AG.syntaxShape := by
  induction t generalizing p q with
  | var i => cases q with
    | nil => exact fit
    | cons d q => cases d <;> simp [lookup,show ask p = some (.var i) from fit,encode,Lambda.subtermAt]
  | lam b ih =>
    obtain ⟨here,body⟩ := fit
    cases q with
    | nil => exact here
    | cons d q => cases d <;> simp [lookup,here,encode,Lambda.subtermAt,ih body]
  | app f a lf ra =>
    obtain ⟨here,fn,arg⟩ := fit
    cases q with
    | nil => exact here
    | cons d q => cases d <;> simp [lookup,here,encode,Lambda.subtermAt,lf fn,ra arg]

theorem unique (left : Fits ask p t) (right : Fits ask p u) : t = u := by
  let k := max (depth t) (depth u)
  exact Option.some.inj (((assembled k t p).mpr ⟨left,Nat.le_max_left ..⟩).symm.trans
    ((assembled k u p).mpr ⟨right,Nat.le_max_right ..⟩))

abbrev View (V : Type u) := RefState → Lambda.Path → V
abbrev Decoder (V : Type u) := Lambda.Path → V → Option AG.AccessShape

def query (get : View V) (answer : Decoder V) (r : RefState) : Query := fun p => answer p (get r p)

def observe (get : View V) (answer : Decoder V) : ReferenceObservation :=
  ⟨fun r => Fits (query get answer r) [],fun h j => unique h j⟩

/-- Only addresses valid in both results can force contradictory answers.
    Costs, fan decisions, path absence, and other addresses are not inputs. -/
def Compatible (get : View V) (o : Oracle) : Prop :=
  ∀ (h j : Halt), h.accepted o → j.accepted o → ∀ {v w}, LampingResult h.term v → LampingResult j.term w →
    ∀ p a b, Lambda.subtermAt (encode v) p = some a → Lambda.subtermAt (encode w) p = some b →
      get h.last p = get j.last p → AG.syntaxShape a = AG.syntaxShape b

private def Seen (get : View V) (o : Oracle) (p : Lambda.Path) (x : V) (shape : AG.AccessShape) :=
  ∃ (h : Halt) (v : Term) (s : Lambda.Term), h.accepted o ∧ LampingResult h.term v ∧
    Lambda.subtermAt (encode v) p = some s ∧ get h.last p = x ∧ AG.syntaxShape s = shape

private theorem seen_unique {get : View V} (ok : Compatible get o) (l : Seen get o p x a) (r : Seen get o p x b) : a = b := by
  obtain ⟨h,v,s,ha,hv,atH,eq,rfl⟩ := l
  obtain ⟨j,w,t,ja,jw,atJ,eq',rfl⟩ := r
  exact ok h j ha ja hv jw p s t atH atJ (eq.trans eq'.symm)

/-- This existence construction gives no implementation or work bound. -/
noncomputable def decoder (get : View V) (o : Oracle) : Decoder V := fun p x => by
  classical
  exact if yes : ∃ s, Seen get o p x s then some yes.choose else none

theorem decoder_fits {get : View V} (ok : Compatible get o) (h : Halt) (accepted : h.accepted o) (res : LampingResult h.term v) :
    Fits (query get (decoder get o) h.last) [] v := by
  apply (fits_iff ..).mpr
  intro p s found
  have yes : Seen get o p (get h.last p) (AG.syntaxShape s) := ⟨h,v,s,accepted,res,found,rfl,rfl⟩
  have hit : ∃ shape, Seen get o p (get h.last p) shape := ⟨_,yes⟩
  simpa [query,decoder,hit] using seen_unique ok hit.choose_spec yes

theorem sound_iff (get : View V) (o : Oracle) :
    (∃ answer : Decoder V, LampingReferenceTraces.TerminalSound o (observe get answer)) ↔
      NormalHalts o ∧ Compatible get o := by
  constructor
  · rintro ⟨answer,sound⟩
    have atH (h : Halt) (ok : h.accepted o) := sound h.closed (h.accepted_iff.mp ok).steps ((ref_terminal_iff _ _).mpr h.stopped)
    refine ⟨fun h ok => (atH h ok).imp (fun _ => And.right),?_⟩
    intro h j ha ja v w hv jw p a b va wb same
    obtain ⟨v',fitsV,resV⟩ := atH h ha
    obtain ⟨w',fitsW,resW⟩ := atH j ja
    cases ((LampingProjection.lampingResult_iff h.closed).mp resV).unique ((LampingProjection.lampingResult_iff h.closed).mp hv)
    cases ((LampingProjection.lampingResult_iff j.closed).mp resW).unique ((LampingProjection.lampingResult_iff j.closed).mp jw)
    have l : answer p (get h.last p) = some (AG.syntaxShape a) := (fits_iff ..).mp fitsV p a va
    have r : answer p (get j.last p) = some (AG.syntaxShape b) := (fits_iff ..).mp fitsW p b wb
    exact Option.some.inj ((same ▸ l).symm.trans r)
  · rintro ⟨normal,ok⟩
    refine ⟨decoder get o,?_⟩
    intro t A k r ct pre stop
    obtain ⟨fs,tr,_⟩ := pre.labels
    let h := Halt.ofRun ct tr stop
    have ha := Halt.ofRun_accepted ct tr stop
    obtain ⟨v,res⟩ := normal h ha
    exact ⟨v,decoder_fits ok h ha res,res⟩

theorem reference_iff (meaning : Paired) (get : View V) (o : Oracle) :
    (∃ answer : Decoder V, ReferenceAdequate meaning o (observe get answer)) ↔
      Answers meaning o ∧ NormalHalts o ∧ Compatible get o ∧ Frozen o := by
  constructor
  · rintro ⟨answer,adequate⟩
    obtain ⟨answers,sound,done_⟩ := (LampingProjection.referenceAdequate_iff_lamping ..).mp adequate
    obtain ⟨norm,ok⟩ := (sound_iff get o).mp ⟨answer,sound⟩
    exact ⟨answers,norm,ok,fun ct nf => by obtain ⟨k,r,h,z,_⟩ := done_ ct nf; exact ⟨k,r,h,z⟩⟩
  · rintro ⟨answers,norm,ok,frozen⟩
    obtain ⟨answer,sound⟩ := (sound_iff get o).mpr ⟨norm,ok⟩
    refine ⟨answer,(LampingProjection.referenceAdequate_iff_lamping ..).mpr ⟨answers,sound,?_⟩⟩
    intro t v ct nf
    obtain ⟨k,r,pre,stop⟩ := frozen ct nf
    obtain ⟨w,seen,result⟩ := sound ct pre stop
    exact ⟨k,r,pre,stop,((LampingProjection.lampingResult_iff ct).mp result).unique ((LampingProjection.lampingResult_iff ct).mp nf) ▸ seen⟩

end S8S10.PortOrigin.AddressReadback
