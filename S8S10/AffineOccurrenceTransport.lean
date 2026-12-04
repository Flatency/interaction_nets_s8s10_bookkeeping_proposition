import S8S10.LampingWirePreimages
import S8S10.LampingCurrentFamily
import S8S10.SourceVariableHistory

namespace S8S10.PortOrigin.AffineOccurrenceTransport

open Lamping Lambda.Labelled
open LampingProjection (address direction encode)
open Source (Addr)
open Development (Mark Marked)
open FiniteSourceHistory (initial run)
open RepeatedSource (markAt)

def uses (b : Lambda.Term) := (Lambda.positions b).filter fun p =>
  Lambda.subtermAt b p == some (.var (Lambda.binderDepth p))

theorem use_iff : p ∈ uses b ↔ Lambda.ArgumentOccurrence b p := by
  simp only [uses,List.mem_filter,beq_iff_eq,Lambda.ArgumentOccurrence]
  exact ⟨And.right,fun h => ⟨(Lambda.mem_positions ..).mpr ⟨_,h⟩,h⟩⟩

def check (s : LTerm) : List Lambda.Path → Bool
  | [] => true
  | c :: cs => match s.subterm c, s.reduceAt c with
    | some (.app _ (.lam _ body) _), some u => (uses body.erase).length ≤ 1 && check u cs
    | _,_ => false

/-- Upstream preimages record each retained syntax node and the use at
    which each argument node was reinserted. For an affine step a given
    old node can have at most one successor, including beneath lambdas. -/
theorem step_unique (aff : (uses body.erase).length ≤ 1)
    (l : BetaNodePreimage body arg c p a) (r : BetaNodePreimage body arg c q d) (eq : a = d) : p = q := by
  have only {x y} (hx : Lambda.ArgumentOccurrence body.erase x) (hy : Lambda.ArgumentOccurrence body.erase y) : x = y := by
    have X := use_iff.mpr hx
    have Y := use_iff.mpr hy
    cases h : uses body.erase with
    | nil => simp_all
    | cons k ks => cases ks <;> simp_all
  cases l with
  | context out =>
    cases r with
    | context => exact eq
    | retained => exact (out ⟨_,by simpa [List.append_assoc] using eq⟩).elim
    | copied => exact (out ⟨_,by simpa [List.append_assoc] using eq⟩).elim
  | retained =>
    cases r with
    | context out => exact (out ⟨_,by simpa [List.append_assoc] using eq.symm⟩).elim
    | retained => simpa [List.append_assoc] using eq
    | copied => simp [List.append_assoc] at eq
  | copied occurs _ =>
    cases r with
    | context out => exact (out ⟨_,by simpa [List.append_assoc] using eq.symm⟩).elim
    | retained => simp [List.append_assoc] at eq
    | copied other _ =>
      cases only occurs other
      simpa [List.append_assoc] using eq

theorem history_unique {s u : LTerm} {h : History ps s u} (ok : check s ps = true)
    (l : BetaNodeHistoryPreimage h p a) (r : BetaNodeHistoryPreimage h q d) (eq : a = d) : p = q := by
  induction l generalizing q d with
  | nil => cases r; exact eq
  | @one c ps s mid dst body arg beta alpha fin current old one rest redex edge tail ih =>
    cases r with
    | @one _ _ _ mid' _ _ _ _ _ _ atMid _ second _ rx side more =>
      cases one.deterministic second
      cases Option.some.inj (redex.symm.trans rx)
      simp only [check,redex,one.reduceAt,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ih ok.2 more (step_unique ok.1 edge side eq)

def paths (xs : List Addr) := xs.map (List.map direction)
def affine (t : Term) (xs : List Addr) := check (initLabels (encode t)) (paths xs)

private theorem restore (p : Addr) : address (p.map direction) = p := by
  induction p with
  | nil => rfl
  | cons d p ih => cases d <;> exact congrArg (_ :: ·) ih

private theorem back (xs : List Addr) : (paths xs).map address = xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simpa [paths,restore] using congrArg (p :: ·) ih

private theorem labelled_run (ran : run (initial t) xs = some u) :
    ∃ target, History (paths xs) (initLabels (encode t)) target ∧ target.erase = encode u.erase := by
  obtain ⟨path,seq⟩ := LampingProjection.history_of_run ran
  have h := path.derivation.valid
  rw [seq,FiniteSourceHistory.initial_erase] at h
  exact lift_history h _ (erase_initLabels _)

private theorem in_term (s : Marked) (p : Addr) (m : Mark) (atM : markAt s p = some m) :
    ∃ v, Source.subtermAt s.erase p = some v := by
  induction p generalizing s with
  | nil => cases s <;> exact ⟨_,rfl⟩
  | cons d p ih => cases s <;> cases d <;> first | cases atM | exact ih _ atM

private theorem in_labelled {target : LTerm} {s : Marked} (e : target.erase = encode s.erase) (atM : markAt s p = some m) :
    ∃ v, target.subterm (p.map direction) = some v := by
  obtain ⟨v,part⟩ := in_term _ _ _ atM
  have h := LTerm.erase_subterm target (p.map direction)
  rw [e,LampingProjection.lookup,part] at h
  exact Option.isSome_iff_exists.mp (by simpa using congrArg Option.isSome h)

/-- Look up old source addresses directly in a reached marked tree. No
    assumption that the surviving marks have equal copy histories. -/
theorem unique (ran : run (initial t) xs = some s) (ok : affine t xs = true)
    (left : markAt s p = some m) (right : markAt s q = some n) (both : m.origin = n.origin) : p = q := by
  obtain ⟨lab,h,e⟩ := labelled_run ran
  obtain ⟨v,hv⟩ := in_labelled e left
  obtain ⟨w,hw⟩ := in_labelled e right
  have run_ : run (initial t) ((paths xs).map address) = some s := by rwa [back]
  have one := LampingWirePreimages.coordinate_iff h (erase_initLabels _) run_ (q := m.origin.map direction) hv
  have two := LampingWirePreimages.coordinate_iff h (erase_initLabels _) run_ (q := n.origin.map direction) hw
  have eq := history_unique ok (one.mpr (by simp [restore,LampingResidualOrigins.originAt,left]))
    (two.mpr (by simp [restore,LampingResidualOrigins.originAt,right])) (congrArg (List.map direction) both)
  simpa only [restore] using congrArg address eq

/-- Search for a surviving old position in the current tree. Uniqueness
    is proved from the trace, rather than enforced by the search order. -/
def where? (s : Marked) (a : Addr) : Option Addr := (FiniteSourceHistory.addresses s).find? fun p =>
  (markAt s p).map Mark.origin == some a

def residual? (s : Marked) (a : Addr) : Option Mark := (where? s a).bind (markAt s)

theorem residual_sound (hit : residual? s a = some x) : x.origin = a ∧ ∃ p, markAt s p = some x := by
  obtain ⟨p,found,atX⟩ := Option.bind_eq_some_iff.mp hit
  have test := beq_iff_eq.mp (List.find?_some (p := fun p => (markAt s p).map Mark.origin == some a) found)
  exact ⟨by simpa [atX] using test,_,atX⟩

theorem locate (ran : run (initial t) xs = some s) (ok : affine t xs = true) (live : markAt s p = some x) :
    where? s x.origin = some p := by
  have some_ : (where? s x.origin).isSome := List.find?_isSome.mpr ⟨p,SourceMarkWords.address_mem live,by simp [live]⟩
  obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp some_
  have test := beq_iff_eq.mp (List.find?_some (p := fun p => (markAt s p).map Mark.origin == some x.origin) found)
  obtain ⟨y,atY,e⟩ := Option.map_eq_some_iff.mp test
  exact (unique ran ok atY live e) ▸ found

theorem residual_iff (ran : run (initial t) xs = some s) (ok : affine t xs = true) :
    residual? s a = some x ↔ x.origin = a ∧ ∃ p, markAt s p = some x := by
  constructor
  · exact residual_sound
  · rintro ⟨rfl,p,atX⟩
    simp [residual?,locate ran ok atX,atX]

/-- Lexical binding pulls back along *any* finite script. This direction
    needs no restriction on copying and no closedness hypothesis. -/
theorem old_binder (ran : run (initial t) xs = some s) (v : markAt s p = some x)
    (b : markAt s q = some y) (lex : Source.binderAt s.erase p = some q) :
    Source.binderAt t x.origin = some y.origin := by
  obtain ⟨lab,h,e⟩ := labelled_run ran
  obtain ⟨vl,atV⟩ := in_labelled e v
  obtain ⟨bl,atB⟩ := in_labelled e b
  have run_ : run (initial t) ((paths xs).map address) = some s := by rwa [back]
  have orig {p : Addr} {x : Mark} {v} (atP : lab.subterm (p.map direction) = some v) (m : markAt s p = some x) :
      BetaNodeHistoryPreimage h (p.map direction) (x.origin.map direction) :=
    (LampingWirePreimages.coordinate_iff h (erase_initLabels _) run_ atP).mpr
      (by simp [restore,LampingResidualOrigins.originAt,m])
  exact (LampingWirePreimages.binds_iff (erase_initLabels _)).mp (LampingWirePreimages.history_binds
    (orig atV v) (orig atB b) ((LampingWirePreimages.binds_iff e).mpr lex))

/-- On a surviving variable the original lexical binder's unique residual
    is exactly the dynamic binder. In particular, moving the variable
    beneath an unrelated lambda never rebinds it. -/
theorem binding (ct : t.Closed) (ran : run (initial t) xs = some s) (ok : affine t xs = true)
    (live : VariableCopyBirth.Var s x) :
    VariablePortReference.owner s x = (Source.binderAt t x.origin).bind (residual? s) := by
  obtain ⟨h,real,rfl⟩ := SourceVariableHistory.complete ran live
  obtain ⟨b,_,edge⟩ := real.sound ct
  obtain ⟨p,q,v,atB,lex⟩ := (VariablePortReference.owner_iff ran).mp edge
  simp [edge,old_binder ran v atB lex,(residual_iff ran ok).mpr ⟨rfl,q,atB⟩]

end S8S10.PortOrigin.AffineOccurrenceTransport
