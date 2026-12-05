import S8S10.NativeLamGuardedEndpoint

/-! First contact of an actual event-labelled reader path with a given pair
of physical owners. The guarded prefix is extracted from the old path;
it is not an input certificate and requires no successful whole read. -/
namespace S8S10.PortOrigin.NativeEventsFirstContact

open NativeBalancedFanRead (rawMove)
open NativeRetainedFanNames (labelKey)
open NativeRelationalRead (Point)
open NativeLamFanEvents (Event)
open NativeLamFanTrace (Events)
open NativeLamEventSurvival (Key Clear Guarded)
open NativeLamNonfrontPath (Child)

/-- The actual inspected mate belongs to one of the two distinguished owners. -/
def Contact (r : RefState) (f : Frame) (e : Endpoint) : Prop :=
  ∃ n slot, Readback.mate r.net e = some (.port n slot) ∧
    (n = f.positiveId ∨ n = f.negativeId)

/-- A clear inspected layer cannot already contact either distinguished owner. -/
theorem clear_not_contact (clear : Clear r f e) : ¬ Contact r f e := by
  obtain ⟨_,n,slot,_,mate,_,hp,hn⟩ := clear
  rintro ⟨other,otherSlot,otherMate,hit⟩
  have ids : n = other := (Endpoint.port.inj (Option.some.inj (mate.symm.trans otherMate))).1
  subst other
  exact hit.elim hp hn

private theorem contact_or_clear
    (initial : e.away f.positiveId f.negativeId)
    (move : rawMove r.net (labelKey r) e ctx = (view,next)) (child : Child view out) :
    Contact r f e ∨ Clear r f e := by
  have good : view ≠ .stuck := by cases child <;> intro bad <;> cases bad
  obtain ⟨n,slot,tag,mate,label⟩ := NativeLamObservedGeometry.raw_nonstuck move good
  by_cases hit : n = f.positiveId ∨ n = f.negativeId
  · exact .inl ⟨n,slot,mate,hit⟩
  · exact .inr ⟨initial,n,slot,tag,mate,label,
      fun hp => hit (.inl hp),fun hn => hit (.inr hn)⟩

/-- Prefix and suffix are actual paths through the same point c. Event
words concatenate in traversal order and owner words in environment order.
Every inspected prefix layer is clear, so c is the first contact. -/
def FirstContact (r : RefState) (f : Frame) (target : Key)
    (p : Point Key) (owners : List Nat) (word : List Event) (z : Point Key) : Prop :=
  ∃ c beforeOwners beforeWord afterOwners afterWord,
    Guarded r f target p beforeOwners beforeWord c ∧ Contact r f c.cursor.1 ∧
    Events r.net (labelKey r) target c afterOwners afterWord z ∧
    word = beforeWord ++ afterWord ∧ owners = afterOwners ++ beforeOwners ∧
    c.cursor.1.away f.positiveId f.negativeId

/-- An arbitrary actual finite path either remains guarded throughout its
inspected layers, or factors at its first inspected contact. The endpoint
of the first alternative is intentionally not required to be non-contact. -/
theorem guarded_or_first_contact
    (path : Events r.net (labelKey r) target p owners word z)
    (initial : p.cursor.1.away f.positiveId f.negativeId) :
    Guarded r f target p owners word z ∨ FirstContact r f target p owners word z := by
  revert initial
  induction path with
  | refl => exact fun _ => .inl .refl
  | follow move tail ih =>
    intro initial
    rcases contact_or_clear initial move Child.follow with hit | clear
    · exact .inr ⟨_,[],[],_,_,.refl,hit,.follow move tail,rfl,by simp,initial⟩
    · rcases ih (clear.child_away move Child.follow) with guarded | split
      · exact .inl (.follow clear move guarded)
      · obtain ⟨c,bo,bw,ao,aw,prefixPath,hit,suffix,words,owners,away⟩ := split
        refine .inr ⟨c,bo,_,ao,aw,.follow clear move prefixPath,hit,suffix,?_,owners,away⟩
        simp only [List.cons_append,words]
  | lam move tail ih =>
    intro initial
    rcases contact_or_clear initial move Child.lam with hit | clear
    · exact .inr ⟨_,[],[],_,_,.refl,hit,.lam move tail,rfl,by simp,initial⟩
    · rcases ih (clear.child_away move Child.lam) with guarded | split
      · exact .inl (.lam clear move guarded)
      · obtain ⟨c,bo,bw,ao,aw,prefixPath,hit,suffix,words,owners,away⟩ := split
        refine .inr ⟨c,_,_,ao,aw,.lam clear move prefixPath,hit,suffix,?_,?_,away⟩
        · simp only [List.cons_append,words]
        · simp only [owners,List.append_assoc]
  | app_fn move tail ih =>
    intro initial
    rcases contact_or_clear initial move Child.app_fn with hit | clear
    · exact .inr ⟨_,[],[],_,_,.refl,hit,.app_fn move tail,rfl,by simp,initial⟩
    · rcases ih (clear.child_away move Child.app_fn) with guarded | split
      · exact .inl (.app_fn clear move guarded)
      · obtain ⟨c,bo,bw,ao,aw,prefixPath,hit,suffix,words,owners,away⟩ := split
        refine .inr ⟨c,bo,_,ao,aw,.app_fn clear move prefixPath,hit,suffix,?_,owners,away⟩
        simp only [List.cons_append,words]
  | app_arg move tail ih =>
    intro initial
    rcases contact_or_clear initial move Child.app_arg with hit | clear
    · exact .inr ⟨_,[],[],_,_,.refl,hit,.app_arg move tail,rfl,by simp,initial⟩
    · rcases ih (clear.child_away move Child.app_arg) with guarded | split
      · exact .inl (.app_arg clear move guarded)
      · obtain ⟨c,bo,bw,ao,aw,prefixPath,hit,suffix,words,owners,away⟩ := split
        refine .inr ⟨c,bo,_,ao,aw,.app_arg clear move prefixPath,hit,suffix,?_,owners,away⟩
        simp only [List.cons_append,words]

/-- If the actual final point contacts the pair, a first contact always
exists. It may be the final point itself, with the entire path guarded and
a reflexive suffix; its exterior-entry guard is still derived. -/
theorem first_contact
    (path : Events r.net (labelKey r) target p owners word z)
    (initial : p.cursor.1.away f.positiveId f.negativeId)
    (terminal : Contact r f z.cursor.1) :
    FirstContact r f target p owners word z := by
  rcases guarded_or_first_contact path initial with guarded | split
  · exact ⟨z,owners,word,[],[],guarded,terminal,.refl,by simp,rfl,guarded.end_away initial⟩
  · exact split

end S8S10.PortOrigin.NativeEventsFirstContact
