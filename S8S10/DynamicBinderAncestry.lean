import S8S10.DynamicBinderRecords

namespace S8S10.PortOrigin.DynamicBinderAncestry

open Development (Mark)
open DynamicBinderPorts (Fork Label)
open DynamicBinderRecords (Describes Single)
open GroupedRequestOrigins (Request History)
open GroupedRequestMachine (Record)
open SocketCausality (Tree feasible physical)

def lamOut (slot : Nat) (obj req : Tree) := Tree.output (actionOf .lam .dupNeg false) slot obj req
def lappOut (slot : Nat) (obj req : Tree) := Tree.output (actionOf .lapp .dupNeg false) slot obj req
def commOut (slot : Nat) (pos neg : Tree) := Tree.output (actionOf .dupPos .dupNeg false) slot pos neg

/-- Producer grammar for singleton lexical forks, lambda copies and the
    copies of the negative fork made by an earlier COMM. Slot numbers are
    relative to the native patch. A proof mentions no candidate records. -/
inductive Derives (g : Net Tag) : Tree → Label → Prop where
  | lam (a : Source.Addr) : Derives g (.input (.lambda a)) (.object ⟨a,[]⟩)
  | fork {a cut l r}
      (left : SocketCausality.groups g (.input (.fork a cut)) false = some [l])
      (right : SocketCausality.groups g (.input (.fork a cut)) true = some [r]) :
      Derives g (.input (.fork a cut)) (.fork ⟨⟨a,[]⟩,⟨⟨l,[]⟩,⟨r,[]⟩⟩⟩)
  | copyLam {obj req m f} (h : Derives g obj (.object m)) (k : Bool) (q : Derives g req (.negative k f)) (i : Bool) :
      Derives g (lamOut i.toNat obj req) (.object (Lineage.inserted (f.uses.get i) m))
  | binder {obj req m f} (h : Derives g obj (.object m)) (k : Bool) (q : Derives g req (.negative k f)) :
      Derives g (lamOut 2 obj req) (.front m f)
  | body {obj req m f} (h : Derives g obj (.object m)) (k : Bool) (q : Derives g req (.negative k f)) :
      Derives g (lamOut 3 obj req) (.moving f)
  | lapp {obj req f} (k : Bool) (q : Derives g req (.negative k f)) (i : Bool) :
      Derives g (lappOut (2+i.toNat) obj req) (.moving f)
  | copyFork {pos neg m f z} (p : Derives g pos (.front m f)) (k : Bool) (n : Derives g neg (.negative k z)) (i : Bool) :
      Derives g (commOut i.toNat pos neg) (.negative k (z.copy (f.uses.get i)))

theorem decoded (h : Derives g tree l) : DynamicBinderPorts.decode g tree = some l := by
  induction h with
  | lam => rfl
  | fork a b => simp [DynamicBinderPorts.decode,a,b]
  | copyLam _ k _ i ih jh => cases k <;> cases i <;> simp only [lamOut,DynamicBinderPorts.decode,ih,jh] <;> rfl
  | binder _ k _ ih jh => cases k <;> simp only [lamOut,DynamicBinderPorts.decode,ih,jh] <;> rfl
  | body _ k _ ih jh => cases k <;> simp only [lamOut,DynamicBinderPorts.decode,ih,jh] <;> rfl
  | lapp k _ i ih => cases k <;> cases i <;> simp only [lappOut,DynamicBinderPorts.decode,ih] <;> rfl
  | copyFork _ k _ i ih jh => cases k <;> cases i <;> simp only [commOut,DynamicBinderPorts.decode,ih,jh] <;> rfl

private abbrev Result (g : Net Tag) (tree : Tree) := {l // Derives g tree l}

private def parent (g : Net Tag) (tree : Tree) (x : Result g tree) :
    Option ((k : Bool) × (f : Fork) ×' Derives g tree (.negative k f)) :=
  match x with
  | ⟨.fork f,q⟩ => some ⟨false,f,q⟩
  | ⟨.moving f,q⟩ => some ⟨true,f,q⟩
  | _ => none

private theorem parent_neg (q : Derives g tree (.negative k f)) :
    parent g tree ⟨_,q⟩ = some ⟨k,f,q⟩ := by cases k <;> rfl

/-- Parse requests first. At a LAPP front only the requesting parent is
    needed. The rest of the represented tree is still checked by extraction. -/
def parse (g : Net Tag) : (tree : Tree) → Option (Result g tree)
  | .input (.lambda a) => some ⟨_,.lam a⟩
  | .input (.fork a cut) =>
    match hl : SocketCausality.groups g (.input (.fork a cut)) false,
          hr : SocketCausality.groups g (.input (.fork a cut)) true with
    | some [l], some [r] => some ⟨_,.fork hl hr⟩
    | _,_ => none
  | .input _ => none
  | .output a slot x y => do
    let ⟨k,f,hn⟩ ← parent g y (← parse g y)
    if eq : a = actionOf .lapp .dupNeg false then
      match slot with
      | 2 => return ⟨.moving f,by subst a; exact Derives.lapp k hn false⟩
      | 3 => return ⟨.moving f,by subst a; exact Derives.lapp k hn true⟩
      | _ => none
    else
      let pos ← parse g x
      match pos with
      | ⟨.object m,hp⟩ =>
        if eq : a = actionOf .lam .dupNeg false then
          match slot with
          | 0 => return ⟨.object (Lineage.inserted f.uses.first m),by subst a; exact Derives.copyLam hp k hn false⟩
          | 1 => return ⟨.object (Lineage.inserted f.uses.second m),by subst a; exact Derives.copyLam hp k hn true⟩
          | 2 => return ⟨.front m f,by subst a; exact Derives.binder hp k hn⟩
          | 3 => return ⟨.moving f,by subst a; exact Derives.body hp k hn⟩
          | _ => none
        else none
      | ⟨.front _ rows,hp⟩ =>
        if eq : a = actionOf .dupPos .dupNeg false then
          match slot with
          | 0 => return ⟨.negative k (f.copy rows.uses.first),by subst a; exact Derives.copyFork hp k hn false⟩
          | 1 => return ⟨.negative k (f.copy rows.uses.second),by subst a; exact Derives.copyFork hp k hn true⟩
          | _ => none
        else none
      | _ => none

theorem parse_complete (h : Derives g tree l) : parse g tree = some ⟨l,h⟩ := by
  have lam : actionOf .lam .dupNeg false ≠ actionOf .lapp .dupNeg false := by decide
  have fan : actionOf .dupPos .dupNeg false ≠ actionOf .lapp .dupNeg false := by decide
  induction h with
  | lam => rfl
  | fork a b => unfold parse; split <;> grind
  | copyLam _ _ _ i ih jh => cases i <;> simp [lamOut,parse,ih,jh,parent_neg,lam,Branches.get]
  | binder _ _ _ ih jh => simp [lamOut,parse,ih,jh,parent_neg,lam]
  | body _ _ _ ih jh => simp [lamOut,parse,ih,jh,parent_neg,lam]
  | lapp _ _ i ih => cases i <;> simp [lappOut,parse,ih,parent_neg]
  | copyFork _ _ _ i ih jh => cases i <;> simp [commOut,parse,ih,jh,parent_neg,fan,Branches.get]

def tag : Label → Tag
  | .object _ => .lam
  | .fork _ | .moving _ => .dupNeg
  | .front .. => .dupPos

def Models (rec : Record) : Label → Prop
  | .object m => ∃ h : History, rec = some (.syntax h) ∧ h.marks = [m] ∧ Single h
  | .fork f => ∃ q : Request, rec = some (.fork q) ∧ Describes q f ∧ Single q.owner ∧
      f.uses.first.origin ≠ f.uses.second.origin
  | .moving f => ∃ q : Request, ∃ anchor, rec = some (.front q anchor) ∧ Describes q f ∧ Single q.owner ∧
      f.uses.first.origin ≠ f.uses.second.origin
  | .front m f => ∃ q : Request, ∃ obj : History, rec = some (.front q (some (obj,.binder))) ∧
      Describes q f ∧ obj.marks = [m] ∧ f.uses.first.origin ≠ f.uses.second.origin

private def negativeRecord (moving : Bool) (q : Request) (anchor : Option (History × LamSide)) : Record :=
  if moving then some (.front q anchor) else some (.fork q)

private theorem negative_models : Models rec (.negative k f) ↔ ∃ q a, rec = negativeRecord k q a ∧
    Describes q f ∧ Single q.owner ∧ f.uses.first.origin ≠ f.uses.second.origin := by
  cases k with
  | false =>
    constructor
    · rintro ⟨q,h,d,s,e⟩
      exact ⟨q,none,h,d,s,e⟩
    · rintro ⟨q,_,h,d,s,e⟩
      exact ⟨q,h,d,s,e⟩
  | true => rfl

theorem negative_tag (k : Bool) (f : Fork) : tag (.negative k f) = .dupNeg := by cases k <;> rfl

private theorem branch_single (d : Describes q f) (i : Bool) (obj : History) : Single (q.through i obj) := by
  change (q.uses.get i).length = 1
  rw [d.origins]
  rfl

theorem inputs (h : feasible g (.output a slot x y) z = true) :
    feasible g x a.positive = true ∧ feasible g y a.negative = true :=
  ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2,(Bool.and_eq_true_iff.mp h).2⟩

/-- For every placement, initial source and prior oracle, each generated
    tree has the physical mark interpretation given by its source fold. -/
theorem physical_models (ct : t.Closed) (pre : Schedule.Steps (RefStep o) k (refInit A t) r)
    (der : Derives r.initialNet tree l) (ok : feasible r.initialNet tree (tag l) = true) :
    Models (physical r.initialNet (FrontCopySeed.seed r) tree) l := by
  induction der with
  | lam a => exact ⟨.source a,SocketCausality.lambda_seed ct pre ok,rfl,trivial⟩
  | @fork a cut l n left right =>
    obtain ⟨q,rec,own,groups,apart⟩ := SocketCausality.fork_seed ct pre ok
    have lo := Option.some.inj ((groups false).symm.trans left)
    have hi := Option.some.inj ((groups true).symm.trans right)
    have distinct : l ≠ n := by
      change q.uses.first = [l] at lo
      change q.uses.second = [n] at hi
      simpa [lo,hi] using apart
    exact ⟨q,rec,⟨by rw [own]; rfl,fun b => by cases b <;> assumption,fun b => by cases b <;> rfl⟩,
      by rw [own]; trivial,distinct⟩
  | copyLam _ k _ i ih jh =>
    obtain ⟨obj,hobj,mark,single⟩ := ih (inputs ok).1
    obtain ⟨q,a,hq,d,_⟩ := negative_models.mp (jh ((negative_tag ..) ▸ (inputs ok).2))
    refine ⟨q.through i obj,?_,?_,branch_single d i obj⟩
    · cases k <;> cases i <;> simp only [lamOut,physical,hobj,hq] <;> rfl
    · have expand := GroupedRequestOrigins.through_marks_single q i d.marks
        ((DynamicBinderRecords.copy_base d single).symm ▸ mark)
      simpa [d.origins i,← d.copies i] using expand
  | binder _ k _ ih jh =>
    obtain ⟨obj,hobj,mark,_⟩ := ih (inputs ok).1
    obtain ⟨q,a,hq,d,_,apart⟩ := negative_models.mp (jh ((negative_tag ..) ▸ (inputs ok).2))
    exact ⟨q,obj,by cases k <;> simp only [lamOut,physical,hobj,hq] <;> rfl,d,mark,apart⟩
  | body _ k _ ih jh =>
    obtain ⟨obj,hobj,_,_⟩ := ih (inputs ok).1
    obtain ⟨q,a,hq,d,s,apart⟩ := negative_models.mp (jh ((negative_tag ..) ▸ (inputs ok).2))
    exact ⟨q,some (obj,.body),by cases k <;> simp only [lamOut,physical,hobj,hq] <;> rfl,d,s,apart⟩
  | lapp k _ i ih =>
    obtain ⟨q,a,hq,d,s,apart⟩ := negative_models.mp (ih ((negative_tag ..) ▸ (inputs ok).2))
    exact ⟨q,none,by cases k <;> cases i <;> simp only [lappOut,physical,hq] <;> rfl,d,s,apart⟩
  | copyFork _ k _ i ih jh =>
    obtain ⟨q,obj,hq,d,_⟩ := ih (inputs ok).1
    obtain ⟨z,a,hz,e,single,apart⟩ := negative_models.mp (jh ((negative_tag ..) ▸ (inputs ok).2))
    apply negative_models.mpr
    refine ⟨{z with owner := q.through i z.owner},a,?_,DynamicBinderRecords.described_copy d e single i,
      branch_single d i z.owner,apart⟩
    cases k <;> cases i <;> simp only [commOut,physical,hq,hz] <;> rfl

end S8S10.PortOrigin.DynamicBinderAncestry
