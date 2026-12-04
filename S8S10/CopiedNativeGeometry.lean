import S8S10.CopiedReturnDecisions

namespace S8S10.PortOrigin.CopiedNativeGeometry

open SocketCausality (Tree)
open FrozenSocketOrigins (Origin Object locate)
open DynamicCopySockets (pin)
open DynamicBinderPorts (Label)

/-- Follow the passive parent at each duplication back to an input object. -/
private def lambdaRoot : Tree → Bool
  | .input (.lambda _) => true
  | .input _ => false
  | .output a _ l r => if a.positive == .dupPos then lambdaRoot r else lambdaRoot l

private def lamObject : Object → Bool
  | .node .lam _ => true
  | _ => false

private theorem passive (a : Action) (s : Nat) (l r : Tree) : lambdaRoot (.output a s l r) =
    lambdaRoot (if a.positive == .dupPos then r else l) := by
  dsimp only [lambdaRoot]; split <;> rfl

private theorem frozen_root (hit : locate g tree = some (.object obj)) : lambdaRoot tree = lamObject obj := by
  induction tree generalizing obj with
  | input name =>
    obtain ⟨⟨_,tag⟩,_,h⟩ := Option.bind_eq_some_iff.mp hit
    cases name with
    | application =>
      obtain ⟨_,good,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      cases tag <;> first | rfl | contradiction
    | lambda =>
      obtain ⟨_,good,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      cases tag <;> first | rfl | contradiction
    | fork =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rfl
  | output a slot l r ih ij =>
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
    unfold FrozenSocketOrigins.birth at h
    dsimp only at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i original originalEq
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨route,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases route with
    | front => cases h
    | copy b =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have eq : lamObject (original.copied q b) = lamObject original := by
        cases original with
        | splitter => rfl
        | node tag _ => cases tag <;> rfl
      rw [eq,passive]
      split at originalEq <;> rename_i side
      · rw [if_pos side]
        exact ij (hn.trans (congrArg some originalEq))
      · rw [if_neg side]
        exact ih (hp.trans (congrArg some originalEq))

private theorem guard_true {b : Bool} (h : (guard (b = true) : Option Unit) = some z) : b = true := by
  cases b <;> simp_all [guard]

private theorem application_root (hit : DynamicCopySockets.application g tree = some m) : lambdaRoot tree = false := by
  induction tree generalizing m with
  | input name => cases name <;> first | rfl | contradiction
  | output a slot l r ih ij =>
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp hit
    have valid := guard_true ok
    simp only [Bool.or_eq_true,beq_iff_eq] at valid
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨way,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases way with
    | front => contradiction
    | copy b =>
      rcases valid with rfl | rfl
      · change ((DynamicCopySockets.request g l).bind fun q => (DynamicCopySockets.application g r).bind
          fun v => some (Lineage.inserted (q.uses.get b) v)) = some m at h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,obj,_⟩ := Option.bind_eq_some_iff.mp h
        exact ij obj
      · change ((DynamicCopySockets.request g r).bind fun q => (DynamicCopySockets.application g l).bind
          fun v => some (Lineage.inserted (q.uses.get b) v)) = some m at h
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,obj,_⟩ := Option.bind_eq_some_iff.mp h
        exact ih obj

private theorem fork_root (hit : DynamicBinderPorts.decode g tree = some (.fork f)) : lambdaRoot tree = false := by
  induction tree generalizing f with
  | input name => cases name <;> first | rfl | cases hit
  | output a slot l r ih ij =>
    simp only [DynamicBinderPorts.decode] at hit
    split at hit
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases w <;> cases h
    · obtain ⟨pos,p,h⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨neg,n,h⟩ := Option.bind_eq_some_iff.mp h
      unfold DynamicBinderPorts.output at h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases w with
      | copy b =>
        dsimp only at h
        generalize parent : (if a.positive == Tag.dupPos then neg else pos) = obj at h
        cases obj <;> cases h
        rw [passive]
        split at parent <;> rename_i side
        · rw [if_pos side]
          exact ij (n.trans (congrArg some parent))
        · rw [if_neg side]
          exact ih (p.trans (congrArg some parent))
      | front aux bs =>
        dsimp only at h
        split at h <;> try contradiction
        obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        split at h <;> first | cases h | skip
        split at h <;> cases h

private theorem focus_zero (hit : DynamicCopySockets.focus g tree tag 0 = some m) : lambdaRoot tree = false := by
  cases tag <;> first
    | contradiction
    | (obtain ⟨_,lookup,_⟩ := Option.bind_eq_some_iff.mp hit; exact application_root lookup)
    | (obtain ⟨obj,lookup,h⟩ := Option.bind_eq_some_iff.mp hit; cases obj <;> first | exact fork_root lookup | cases h)

private theorem shared_birth (lay : PropagatedSocket.frontLayout a slot = some (left,aux,bs))
    (born : FrozenSocketOrigins.birth a slot p n = some o) :
    ∃ obj q, (if left then n else p) = .object obj ∧ o = .front obj aux q := by
  unfold PropagatedSocket.frontLayout at lay
  dsimp only at lay
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp lay
  obtain ⟨rhs,patch,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨way,route,h⟩ := Option.bind_eq_some_iff.mp h
  cases way with
  | copy => contradiction
  | front k order =>
    cases h
    unfold FrozenSocketOrigins.birth at born
    dsimp only at born
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp born
    obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i obj original
    obtain ⟨rhs',patch',h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj (patch.symm.trans patch')
    obtain ⟨way,route',h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj (route.symm.trans route')
    cases h
    exact ⟨_,_,original,rfl⟩

/-- A successfully located copied pin is a front, hence cannot be an original
    splitter or a copied splitter object. At auxiliary zero its passive object
    cannot descend from a lambda. No feasibility test is an assumption. -/
theorem frozen_front (read : pin g tree b = some m) (found : locate g tree = some o) :
    ∃ obj aux q, o = .front obj aux q ∧ (∀ h, obj = .node .lam h → aux ≠ 0) := by
  cases tree with
  | input => contradiction
  | output a slot l r =>
    obtain ⟨⟨side,aux,bs⟩,lay,h⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨focus,fc,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨n,hn,born⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨obj,q,original,rfl⟩ := shared_birth lay born
    refine ⟨_,_,_,rfl,?_⟩
    rintro hist eq zero
    subst obj aux
    have prev : locate g (if side then r else l) = some (.object (.node .lam hist)) := by
      rw [← original]
      split <;> assumption
    have lam := frozen_root prev
    exact Bool.noConfusion (lam.symm.trans (focus_zero fc))

theorem no_object (read : pin g tree b = some p) : locate g tree ≠ some (.object obj) := by
  intro h
  obtain ⟨_,_,_,eq,_⟩ := frozen_front read h
  contradiction

theorem no_lam_binder (read : pin g tree b = some p) : locate g tree ≠ some (.front (.node .lam h) 0 q) := by
  intro hit
  obtain ⟨_,_,_,eq,other⟩ := frozen_front read hit
  cases eq
  exact other _ rfl rfl

/-- A positive copied pin rules out the entire grouped lambda row decoder. -/
theorem no_grouped (pos : pin g k.1 b = some p) : GroupedLambdaSockets.fromKey g k = none := by
  cases found : GroupedLambdaSockets.fromKey g k with
  | none => rfl
  | some s =>
    obtain ⟨_,first,_⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨o,loc,h⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨obj,aux,q,rfl,notLam⟩ := frozen_front pos loc
    unfold GroupedLambdaSockets.front at first
    rw [loc] at first
    cases obj with
    | splitter => contradiction
    | node tag hist =>
      cases tag <;> try contradiction
      obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp h
      exact False.elim (notLam _ rfl (beq_iff_eq.mp (guard_true ok)))

/-- A negative copied pin rules out the old birth decoder. -/
theorem no_birth (neg : pin g k.2 b = some n) : BinderSocketBirth.decode t g k = none := by
  cases found : BinderSocketBirth.decode t g k with
  | none => rfl
  | some s =>
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨obj,hr,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    exact False.elim (no_object neg hr)

/-- Among the native binder socket geometries, only a splitter front facing
    a frozen application's front can coexist with copied pins on both producers.
    The positive restriction is exactly the selected source-use interval. -/
theorem native_shape (pos : pin g k.1 i = some p) (neg : pin g k.2 j = some n)
    (dec : NativeBinderSocketRead.decode t g k = some a) :
    ∃ fork aux q hist child v,
      locate g k.1 = some (.front (.splitter fork) aux q) ∧
      locate g k.2 = some (.front (.node .lapp hist) child v) ∧
      aux < 2 ∧ child < 2 ∧ a.restrictTo = some (fork.uses.get (aux == 1)) ∧
      NativeBinderSocketRead.negative t (.front (.node .lapp hist) child v) = some a.variables := by
  obtain ⟨po,hl,h⟩ := Option.bind_eq_some_iff.mp dec
  obtain ⟨⟨binders,scope⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ne,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vars,hn,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨x,aux,q,rfl,notLam⟩ := frozen_front pos hl
  obtain ⟨y,child,v,rfl,_⟩ := frozen_front neg hr
  cases x with
  | node tag hist =>
    cases tag <;> try contradiction
    cases aux with
    | zero => exact False.elim (notLam _ rfl rfl)
    | succ => contradiction
  | splitter fork =>
    obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp hp
    have slot : aux < 2 := by
      by_cases h : aux < 2
      · exact h
      · simp [guard,h] at ok
    cases eq
    cases y with
    | splitter => contradiction
    | node tag hist =>
      cases tag <;> try contradiction
      obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp hn
      have cell : child < 2 := by
        by_cases h : child < 2
        · exact h
        · simp [guard,h] at ok
      exact ⟨_,_,_,_,_,_,hl,hr,slot,cell,rfl,hn⟩

/-- A complete copied observation already supplies both pins on every arm. -/
theorem report_pins (read : CopiedProducerReports.reports t g k ps w) (i j : Bool) :
    (∃ p, pin g k.1 i = some p) ∧ (∃ n, pin g k.2 j = some n) := by
  obtain ⟨_,_,_,_,_,_,_,_,total,_⟩ := read
  obtain ⟨_,full_⟩ := Option.isSome_iff_exists.mp (total i j)
  obtain ⟨_,pr,rest⟩ := Option.bind_eq_some_iff.mp full_
  obtain ⟨_,nr,_⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨p,hp,_⟩ := Option.bind_eq_some_iff.mp pr
  obtain ⟨n,hn,_⟩ := Option.bind_eq_some_iff.mp nr
  exact ⟨⟨p,hp⟩,n,hn⟩

/-- Every copied report, including one that makes no decision, excludes the
    grouped lambda reader and the native binder-birth reader on this key. -/
theorem excludes (read : CopiedProducerReports.reports t g k ps w) :
    GroupedLambdaSockets.fromKey g k = none ∧ BinderSocketBirth.decode t g k = none := by
  obtain ⟨⟨_,p⟩,_,n⟩ := report_pins read false false
  exact ⟨no_grouped p,no_birth n⟩

/-- The surviving native table reads the copied splitter owner's marks on its
    positive side and the corresponding frozen application child on its negative
    side. The restriction is the original splitter interval on this auxiliary. -/
theorem native_lists (pos : pin g k.1 i = some p) (neg : pin g k.2 j = some n)
    (dec : NativeBinderSocketRead.decode t g k = some a) :
    ∃ fork aux q hist child v,
      locate g k.1 = some (.front (.splitter fork) aux q) ∧
      locate g k.2 = some (.front (.node .lapp hist) child v) ∧
      aux < 2 ∧ child < 2 ∧ a.restrictTo = some (fork.uses.get (aux == 1)) ∧
      (∀ b, a.binders.get b = (q.through b fork.owner).marks) ∧
      ∀ b, a.variables.get b = (v.through b hist).marks.map fun m =>
        (⟨m.origin ++ [if child == 0 then .arg else .fn],m.copies⟩ : Development.Mark) := by
  obtain ⟨fork,aux,q,hist,child,v,hl,hr,ia,ic,restriction,hneg⟩ := native_shape pos neg dec
  refine ⟨_,_,_,_,_,_,hl,hr,ia,ic,restriction,?_,?_⟩
  · obtain ⟨po,pl,h⟩ := Option.bind_eq_some_iff.mp dec
    cases Option.some.inj (pl.symm.trans hl)
    obtain ⟨⟨_,_⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp hp
    cases eq
    cases h
    intro b
    cases b <;> rfl
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hneg
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
    have rows := (Option.some.inj eq).symm
    intro b
    rw [rows]
    cases b <;> rfl

end S8S10.PortOrigin.CopiedNativeGeometry
