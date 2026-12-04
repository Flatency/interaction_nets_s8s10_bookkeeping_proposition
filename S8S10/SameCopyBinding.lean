import S8S10.SourceSuffixWords
import S8S10.SourceVariableHistory

namespace S8S10.PortOrigin.SameCopyBinding

open Development (Mark Marked)
open Source (Addr binderAt)
open SourceMarkWords (Word words code Free)
open FiniteSourceHistory (Reach initial run)
open SourceVariableHistory (History Realized)
open RepeatedSource (markAt)

def atOrigin (x : Mark) (a : Addr) : Mark := ⟨a,x.copies⟩

private theorem injective {x y : Mark} (eq : code x = code y) : x = y := by
  obtain ⟨a,p⟩ := x
  obtain ⟨b,q⟩ := y
  obtain ⟨rfl,last⟩ := List.append_inj' eq (by simp)
  cases List.singleton_inj.mp last; rfl

private theorem inserted (m x : Mark) : code (Lineage.inserted m x) = code m ++ code x := by
  simp [Lineage.inserted,code,List.append_assoc]

private theorem before_last {b : Mark} (eq : code b = l ++ r) (ne : r ≠ []) : l <+: b.copies := by
  have pref : l <+: code b := eq ▸ List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix pref (List.prefix_append b.copies [b.origin]) with done_ | rev
  · exact done_
  · have size := congrArg List.length eq
    simp only [code,List.length_append,List.length_singleton] at size
    have h := List.length_pos_iff.mpr ne
    rw [rev.eq_of_length_le (by omega)]
    exact List.prefix_refl _

private theorem not_in_trail (free : Free (words s)) (live : code x ∈ words s)
    (old : w ∈ words s) (pref : w <+: x.copies) : False := by
  have eq := SourceMarkWords.comparable_eq free old live (pref.trans (List.prefix_append _ _))
  have size := pref.length_le
  rw [eq] at size
  simp [code] at size
  omega

/-- A surviving occurrence prevents a name with that same trail from being
    newly assembled along the intervening run. -/
theorem already_present (free : Free (words s)) (live : code x ∈ words s) (suffix_ : Reach s u)
    (later : code (atOrigin x a) ∈ words u) : code (atOrigin x a) ∈ words s := by
  obtain ⟨ws,ne,mem,joined⟩ := SourceMarkWords.factors suffix_ later
  cases ws with
  | nil => contradiction
  | cons w ws =>
    cases ws with
    | nil => exact (by simpa using joined : w = _) ▸ mem w (.head _)
    | cons v tail =>
      have h := SourceMarkWords.words_nonempty s v (mem v (.tail _ (.head _)))
      exact (not_in_trail free live (mem w (.head _)) (before_last (b := atOrigin x a)
        (by simpa using joined.symm) (by simp [h]))).elim

private theorem in_argument {s u arg body : Marked}
    (start : Reach (initial t) s) (fire : FiniteSourceHistory.step s cut = some u)
    (red : RepeatedLocalHistory.subtree s cut = some (.app ap (.lam lm body) arg))
    (use : code m ∈ words s) (newBinder : code (Lineage.inserted m b) ∈ words u) :
    code b ∈ words arg := by
  have free := SourceMarkWords.preserves start (SourceMarkWords.initial_free _)
  rcases SourceSuffixWords.factor_at fire red newBinder with old | ⟨l,hl,r,hr,eq⟩
  · exact (not_in_trail free old use (List.prefix_append (code m) b.copies)).elim
  · rw [inserted] at eq
    have first := SourceMarkWords.prefix_unique free use hl (List.prefix_append (code m) (code b))
      (show l <+: code m ++ code b from eq ▸ List.prefix_append l r)
    subst l
    exact (List.append_cancel_left eq).symm ▸ hr

/-- If the lambda at the original binding address still exists with the
    variable's full copy trail, it is that variable's actual lexical owner.
    Mere equality of the original addresses is insufficient. -/
theorem history (ct : t.Closed) (h : Realized t ps s hist)
    (lex : binderAt t hist.variable.origin = some a) (resident : code (atOrigin hist.variable a) ∈ words s) :
    VariablePortReference.owner s hist.variable = some (atOrigin hist.variable a) := by
  induction h with
  | source leaf =>
    obtain ⟨_,val,edge⟩ := (Realized.source leaf).sound ct
    simp only [History.variable] at lex ⊢
    simp only [History.binding,lex,Option.map_some] at val
    cases Option.some.inj val
    exact edge
  | @keep ps s h cut u prior fire still ih =>
    have reach := FiniteSourceHistory.reach_of_run prior.runs
    have free := SourceMarkWords.preserves reach (SourceMarkWords.initial_free _)
    have suffix_ : Reach s u := .cons fire (.refl _)
    obtain ⟨_,val,old⟩ := prior.sound ct
    obtain ⟨_,_,atX,_,_⟩ := (VariablePortReference.owner_iff prior.runs).mp old
    have known := ih lex (already_present free (SourceMarkWords.word_mem atX) suffix_ resident)
    obtain ⟨_,val',new_⟩ := (Realized.keep prior fire still).sound ct
    cases Option.some.inj (val.symm.trans val')
    exact new_.trans (old.symm.trans known)
  | @copy ps s h cut u m prior fire birth ih =>
    obtain ⟨ap,lm,body,arg,v,q,_,red,use,atM,atX,_⟩ := birth
    have oldUse := (DynamicBinderPorts.under red (.fn :: .body :: v)).trans atM
    have reach := FiniteSourceHistory.reach_of_run prior.runs
    have located := in_argument (b := atOrigin h.variable a) reach fire red (SourceMarkWords.word_mem oldUse) resident
    obtain ⟨atB,b,read,eq⟩ := SourceMarkWords.exists_read_of_mem located
    cases injective eq
    have oldBinder := (DynamicBinderPorts.under red (.arg :: atB)).trans read
    have known := ih lex (SourceMarkWords.word_mem oldBinder)
    have bound := SourceCopyOwner.at_beta prior.runs fire red use atM atX known
    have apart : ¬ MarkedScopeOrder.path (atOrigin h.variable a) <+: MarkedScopeOrder.path m := by
      rw [MarkedScopeOrder.prefix_iff (MarkedScopeOrder.reachable reach) oldBinder oldUse]
      simp
    rw [SourceCopyOwner.copiedOwner,if_neg apart] at bound
    exact bound

theorem owner (ct : t.Closed) (start : run (initial t) ps = some s) (var_ : VariableCopyBirth.Var s x)
    (lex : binderAt t x.origin = some a) (resident : code (atOrigin x a) ∈ words s) :
    VariablePortReference.owner s x = some (atOrigin x a) := by
  obtain ⟨h,real,rfl⟩ := SourceVariableHistory.complete start var_
  exact history ct real lex resident

end S8S10.PortOrigin.SameCopyBinding
