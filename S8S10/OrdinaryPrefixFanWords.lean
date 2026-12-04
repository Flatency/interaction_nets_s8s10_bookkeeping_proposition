import S8S10.FixedReference

namespace S8S10.OrdinaryPrefixFanWords

open Schedule (Trace Terminal)
open FixedReference (State)

/-- A structural execution can make a fresh choice at each fan.
    This relation contains no source-level validity test for that choice. -/
def Edge (g : State) (a : Action) (h : State) := ∃ bit, FixedReference.Step bit g a h

def word (as_ : List Action) := as_.filterMap Action.pairing

def Ordinary (as_ : List Action) := ∀ a ∈ as_, a.pairing = none

private theorem ordinary_step (edge : Edge s a u) (off : a.pairing = none) (bit : Bool) :
    FixedReference.Step bit s a u := by
  obtain ⟨g,same,wf⟩ := s.property
  let r : RefState := ⟨g,[]⟩
  have rep : FixedReference.state r wf = s := Subtype.ext same
  obtain ⟨_,old⟩ := edge
  obtain ⟨f,v,fire,act,net⟩ := FixedReference.replay wf (rep.symm ▸ old)
  have move := FixedReference.switch_nonfan fire (act ▸ off) (FixedReference.oracle bit)
  have endEq : FixedReference.state v (FixedReference.wellFormed wf move) = u := Subtype.ext net
  exact rep ▸ endEq ▸ act ▸ FixedReference.project wf move

private theorem square (first : Edge s a x) (off : a.pairing = none) (other : Edge s b y) :
    (x = y ∧ a = b) ∨ ∃ z, Edge x b z ∧ Edge y a z := by
  obtain ⟨bit,step⟩ := other
  rcases FixedReference.square bit (ordinary_step first off bit) step with eq | ⟨z,l,r⟩
  · exact Or.inl eq
  · exact Or.inr ⟨z,⟨bit,l⟩,⟨bit,r⟩⟩

private theorem strip (run : Trace Edge ys s y) (one : Edge s a x) (off : a.pairing = none) :
    ∃ z us vs, Trace Edge us x z ∧ Trace Edge vs y z ∧ us.Sublist ys ∧ vs.Sublist [a] ∧
      (a :: us).Perm (ys ++ vs) ∧ word us = word ys := by
  induction run generalizing x with
  | nil => exact ⟨_,[],[a],.nil,.cons one .nil,.slnil,.refl _,.refl _,rfl⟩
  | @cons s b m ys y head tail ih =>
    rcases square one off head with ⟨rfl,rfl⟩ | ⟨w,across,afterHead⟩
    · exact ⟨y,ys,[],tail,.nil,.cons _ (.refl _),.cons _ .slnil,by simp,by simp [word,off]⟩
    · obtain ⟨z,us,vs,left,right,short,remain,perm,same⟩ := ih afterHead
      refine ⟨z,b::us,vs,.cons across left,right,.cons₂ b short,remain,
        (List.Perm.swap ..).trans (perm.cons b),?_⟩
      cases h : b.pairing <;> simp [word,h] at same ⊢ <;> exact same

/-- Move an entire ordinary prefix ahead of any finite execution, even one
    that mixes ANN and COMM. Only ordinary actions may disappear from the
    replayed schedule. The fan decisions keep their original order. -/
theorem align (pre : Trace Edge xs s x) (plain : Ordinary xs) (run : Trace Edge ys s y) :
    ∃ z us vs, Trace Edge us x z ∧ Trace Edge vs y z ∧ us.Sublist ys ∧ vs.Sublist xs ∧
      (xs ++ us).Perm (ys ++ vs) ∧ word us = word ys := by
  induction pre generalizing ys y with
  | nil => exact ⟨_,ys,[],run,.nil,.refl _,.slnil,by simp,rfl⟩
  | @cons s a m xs x head tail ih =>
    obtain ⟨w,bs,cs,toW,fromY,subB,subC,perm,wordB⟩ := strip run head (plain a (.head _))
    obtain ⟨z,ds,es,left,right,subD,subE,perm',wordD⟩ :=
      ih (fun b mem => plain b (.tail _ mem)) toW
    refine ⟨z,ds,cs ++ es,left,fromY.append right,subD.trans subB,subC.append subE,?_,wordD.trans wordB⟩
    simpa only [List.cons_append,List.append_assoc] using
      ((perm'.cons a).trans (perm.append_right es))

def Admits (s : State) (answers : List Bool) : Prop :=
  ∃ ys y, Trace Edge ys s y ∧ word ys = answers

private theorem empty_word (off : Ordinary xs) : word xs = [] := by
  induction xs with
  | nil => rfl
  | cons a as_ ih =>
    have rest := ih (fun b mem => off b (.tail _ mem))
    simpa [word,off a (.head _)] using rest

private theorem word_append (plain : Ordinary xs) (ys) : word (xs ++ ys) = word ys := by
  simp only [word,List.filterMap_append,show xs.filterMap Action.pairing = [] from empty_word plain,List.nil_append]

theorem admits_iff (pre : Trace Edge xs s x) (plain : Ordinary xs) : Admits s bits ↔ Admits x bits := by
  constructor
  · rintro ⟨ys,y,path,rfl⟩
    obtain ⟨_,us,_,left,_,_,_,_,same⟩ := align pre plain path
    exact ⟨us,_,left,same⟩
  · rintro ⟨ys,y,path,rfl⟩
    exact ⟨xs ++ ys,y,pre.append path,word_append plain ys⟩

/-- A completed run fixes its whole terminal graph, exact work and fan
    word. Ordinary preprocessing subtracts exactly its own work from any
    such witness. Different meetings may still choose different patches. -/
def Finishes (s z : State) (n : Nat) (bits : List Bool) := ∃ ys,
  Trace Edge ys s z ∧ Terminal (Schedule.Unlabelled Edge) z ∧ ys.length = n ∧ word ys = bits

theorem finishes_iff (pre : Trace Edge xs s x) (plain : Ordinary xs) :
    Finishes s z n bits ↔ ∃ m, n = xs.length + m ∧ Finishes x z m bits := by
  constructor
  · rintro ⟨ys,run,halt,rfl,rfl⟩
    obtain ⟨u,us,vs,left,right,_,_,perm,same⟩ := align pre plain run
    cases right with
    | nil => exact ⟨_,by simpa using perm.length_eq.symm,us,left,halt,rfl,same⟩
    | cons edge _ => exact (halt _ ⟨_,edge⟩).elim
  · rintro ⟨_,rfl,ys,run,stop,rfl,rfl⟩
    exact ⟨_,pre.append run,stop,List.length_append,word_append plain ys⟩

end S8S10.OrdinaryPrefixFanWords
