import S8S10.HistoryWireReference

namespace S8S10.PortOrigin.OrderedCopyHistories

open Source (Addr)
open Development (Mark)
open FiniteSourceHistory (run initial)
open SourceVariableHistory (Realized History)
open VariableCopyBirth (Var From)
open MarkedScopeOrder (before path)
open VariablePortReference (owner)

inductive Tree where
  | source (p : Addr)
  | copy (use object : Tree)
  deriving Repr, DecidableEq

def Tree.name : Tree → Mark
  | .source p => ⟨p,[]⟩
  | .copy use object => Lineage.inserted use.name object.name

def Tree.history : Tree → History
  | .source p => .source p
  | .copy use object => .copy use.name object.history

@[simp] theorem history_name (a : Tree) : a.history.variable = a.name := by
  induction a with
  | source => rfl
  | copy u o _ ih => simp [Tree.history,History.variable,ih,Tree.name]

def Tree.ordered : Tree → Bool
  | .source _ => true
  | .copy u o => before (path u.name) (path o.name) && u.ordered && o.ordered

private theorem use_var (e : From s cut m y) : Var s m := by
  obtain ⟨app,lam,body,arg,v,_,_,redex,use,atM,_,_⟩ := e
  have atCut : Source.subtermAt s.erase cut = some (.app (.lam body.erase) arg.erase) := by
    rw [CompiledIdentityWindows.erased_subtree,redex]; rfl
  exact VariableCopyBirth.var_iff.mpr ⟨cut ++ .fn :: .body :: v,_,(DynamicBinderPorts.under redex _).trans atM,
    (LampingProjection.descend atCut _).trans use⟩

private theorem birth_order (ran : run (initial t) ps = some s) (e : From s cut m y) : before (path m) (path y) = true := by
  obtain ⟨_,_,_,_,p,_,_,redex,_,atM,atY,_⟩ := e
  exact MarkedScopeOrder.across_application (p := .body::p)
    (MarkedScopeOrder.ordered_subtree (MarkedScopeOrder.reachable (FiniteSourceHistory.reach_of_run ran)) redex) atM atY

/-- Both subtrees of a birth must be realized in the very same pre-state.
    The constructor records no binder, patch, or independently chosen traces. -/
inductive Occurs (t : Term) : List Addr → Development.Marked → Tree → Prop
  | source (v : Source.subtermAt t p = some (.var k)) : Occurs t [] (initial t) (.source p)
  | keep (prev : Occurs t ps s a) (fire : FiniteSourceHistory.step s q = some u) (live : Var u a.name) :
      Occurs t (ps ++ [q]) u a
  | copy (left : Occurs t ps s l) (right : Occurs t ps s r) (fire : FiniteSourceHistory.step s q = some u)
      (event : From s q l.name r.name) : Occurs t (ps ++ [q]) u (.copy l r)

theorem Occurs.spine (h : Occurs t xs s a) : Realized t xs s a.history := by
  induction h with
  | source hit => exact .source hit
  | keep _ fire live ih => exact .keep ih fire (by simpa using live)
  | copy _ _ fire event _ ih => exact .copy ih fire (by simpa using event)

theorem Occurs.order (h : Occurs t xs s a) : a.ordered = true := by
  induction h with
  | source => rfl
  | keep _ _ _ ih => exact ih
  | copy l _ _ event hl hr => simp [Tree.ordered,birth_order l.spine.runs event,hl,hr]

/-- A variable copied into a function-body use lies in that redex's argument.
    This constraint also applies to the prior copies which produced the use. -/
theorem realization (ran : run (initial t) xs = some s) (present : Var s x) :
    ∃ a : Tree, Occurs t xs s a ∧ a.name = x := by
  let All (ps : List Addr) (s : Development.Marked) := ∀ x, Var s x →
    ∃ a : Tree, Occurs t ps s a ∧ a.name = x
  have first : All [] (initial t) := by
    intro x live
    obtain ⟨p,k,atX,leaf⟩ := VariableCopyBirth.var_iff.mp live
    rw [FiniteSourceHistory.initial_erase] at leaf
    exact ⟨.source p,.source leaf,Option.some.inj ((SourceVariableHistory.at_source leaf).symm.trans atX)⟩
  have go {ps s} (start : run (initial t) ps = some s) (base : All ps s) (ys : List Addr)
      {u} (trace : run s ys = some u) : All (ps ++ ys) u := by
    induction ys generalizing s ps with
    | nil => cases Option.some.inj trace; simpa using base
    | cons k tail ih =>
      obtain ⟨v,fire,rest⟩ := Option.bind_eq_some_iff.mp trace
      have next : All (ps ++ [k]) v := by
        intro x live
        rcases VariableCopyBirth.cases_step fire live with old | ⟨m,y,birth,rfl⟩
        · obtain ⟨a,past,rfl⟩ := base x old
          exact ⟨a,.keep past fire live,rfl⟩
        · obtain ⟨l,hl,rfl⟩ := base m (use_var birth)
          obtain ⟨r,hr,rfl⟩ := base y (VariableCopyBirth.parent_var birth)
          exact ⟨.copy l r,.copy hl hr fire birth,rfl⟩
      have step_ : run (initial t) (ps ++ [k]) = some v := by simp [FiniteSourceHistory.run_append,start,run,fire]
      simpa [List.append_assoc] using ih step_ next rest
  exact go (ps := []) rfl first xs ran x present

/-- Only ordered binary decompositions are generated. No physical graph,
    schedule or endpoint readback is an input to this finite enumeration. -/
def trees : Nat → Mark → List Tree
  | _,⟨p,[]⟩ => [.source p]
  | 0,⟨_,_::_⟩ => []
  | n+1,⟨p,a::xs⟩ => (HistoryPortAgreement.splits [] (a::xs)).flatMap fun (use,tail) =>
    let object : Mark := ⟨p,tail⟩
    if before (path use) (path object) then
      (trees n use).flatMap fun l => (trees n object).map (.copy l)
    else []

theorem enumerated (a : Tree) (ok : a.ordered = true) (enough : a.name.copies.length ≤ n) : a ∈ trees n a.name := by
  induction a generalizing n with
  | source p => cases n <;> simp [Tree.name,trees]
  | copy l r hl hr =>
    simp only [Tree.ordered,Bool.and_eq_true] at ok
    simp only [Tree.name,Lineage.inserted,List.length_append,List.length_singleton] at enough
    cases n with
    | zero => omega
    | succ n =>
      let m := l.name
      have choice := HistoryPortAgreement.split_at [] m.copies m.origin r.name.copies
      simp only [List.nil_append] at choice
      change Tree.copy l r ∈ trees (n+1) ⟨r.name.origin,(m.copies ++ [m.origin]) ++ r.name.copies⟩
      rw [List.append_assoc]
      change Tree.copy l r ∈ trees (n+1) ⟨r.name.origin,m.copies ++ m.origin :: r.name.copies⟩
      have nz : m.copies ++ m.origin :: r.name.copies ≠ [] := by simp
      generalize eq : m.copies ++ m.origin :: r.name.copies = all_ at choice nz ⊢
      cases all_ with
      | nil => contradiction
      | cons head xs =>
        apply List.mem_flatMap.mpr
        refine ⟨(m,r.name.copies),choice,?_⟩
        change Tree.copy l r ∈ (if before (path l.name) (path r.name) then _ else [])
        rw [if_pos ok.1.1]
        exact List.mem_flatMap.mpr ⟨l,hl ok.1.2 (by omega),List.mem_map.mpr ⟨r,hr ok.2 (by omega),rfl⟩⟩

theorem tree_name {x : Mark} (hit : a ∈ trees n x) : a.name = x := by
  induction n generalizing a x with
  | zero => obtain ⟨p,cp⟩ := x; cases cp <;> simp_all [trees,Tree.name]
  | succ n ih =>
    obtain ⟨p,cp⟩ := x
    cases cp with
    | nil => cases List.mem_singleton.mp hit; rfl
    | cons hd xs =>
      obtain ⟨⟨m,tail⟩,part,hit⟩ := List.mem_flatMap.mp hit
      change a ∈ (if before (path m) (path ⟨p,tail⟩) then _ else []) at hit
      split at hit <;> try contradiction
      obtain ⟨l,left,hit⟩ := List.mem_flatMap.mp hit
      obtain ⟨r,right,rfl⟩ := List.mem_map.mp hit
      obtain ⟨pre,eq,cp⟩ := HistoryPortAgreement.from_split part
      simp only [List.nil_append] at cp
      simp [Tree.name,ih left,ih right,Lineage.inserted,cp,eq,List.append_assoc]

/-- Exact per run. Arbitrarily long traces may witness feasibility of a
    finite tree. Distinct port variables must use the same run in a report. -/
theorem exact_owner (ct : t.Closed) (ran : run (initial t) xs = some s) :
    owner s x = some b ↔ ∃ a ∈ trees x.copies.length x, Occurs t xs s a ∧ a.history.binding t = some b := by
  constructor
  · intro edge
    obtain ⟨v,owner_,atX,_,lex⟩ := (VariablePortReference.owner_iff ran).mp edge
    obtain ⟨_,p,rfl,atLam,atV⟩ := LexicalSubterm.binder_iff.mp lex
    obtain ⟨a,occ,rfl⟩ := realization ran (VariableCopyBirth.var_iff.mpr
      ⟨_,_,atX,(LampingProjection.descend atLam (.body::p)).trans atV⟩)
    obtain ⟨z,pred,actual⟩ := occ.spine.sound ct
    rw [history_name] at actual
    cases Option.some.inj (actual.symm.trans edge)
    exact ⟨a,enumerated a occ.order (Nat.le_refl _),occ,pred⟩
  · rintro ⟨a,mem,occ,pred⟩
    obtain ⟨z,val,actual⟩ := occ.spine.sound ct
    rw [history_name,tree_name mem] at actual
    cases Option.some.inj (val.symm.trans pred)
    exact actual

def candidates (t : Term) (x : Mark) := (trees x.copies.length x).filterMap (fun a => a.history.binding t)

theorem member (ct : t.Closed) (ran : run (initial t) xs = some s) (edge : owner s x = some b) :
    b ∈ candidates t x := by
  obtain ⟨h,mem,_,val⟩ := (exact_owner ct ran).mp edge
  exact List.mem_filterMap.mpr ⟨h,mem,val⟩

/-- All port histories are realized together on the given trace. Choosing
    four independently feasible runs would not establish this condition. -/
def Joint (t : Term) (xs : List Addr) (s : Development.Marked) (p : VariablePortReference.Ports)
    (value : Mark → Option Mark) : Prop :=
  ∀ x ∈ p.all, ∃ a ∈ trees x.copies.length x, ∃ b, Occurs t xs s a ∧
    a.history.binding t = some b ∧ value x = some b

theorem table_iff (ct : t.Closed) (ran : run (initial t) xs = some s) :
    VariablePortReference.observe? p s = some rows ↔
      ∃ value, Joint t xs s p value ∧ HistoryWireReference.table p value = rows := by
  rw [HistoryWireReference.observe_iff ct ran]
  apply exists_congr
  intro value
  apply and_congr_left
  intro _
  constructor
  · intro cert x mem
    obtain ⟨h,b,real,name,val,ref⟩ := cert x mem
    obtain ⟨a,member,ok,bind⟩ := (exact_owner ct ran).mp ((HistoryWireReference.edge_iff ct ran).mp ⟨h,real,name,val⟩)
    exact ⟨a,member,b,ok,bind,ref⟩
  · intro joint x mem
    obtain ⟨a,member,b,real,val,ref⟩ := joint x mem
    exact ⟨a.history,b,real.spine,(history_name _).trans (tree_name member),val,ref⟩

/-- This agreement test makes no exposure claim. When an arm is read
    successfully its actual owner must belong to the computed list. -/
def agrees (t : Term) (p : VariablePortReference.Ports) : Bool :=
  p.all.all fun x =>
    let bs := candidates t x
    bs.all fun a => bs.all fun b => a == b

theorem same_rows (ct : t.Closed) (check : agrees t p = true)
    (l : run (initial t) xs = some s) (r : run (initial t) ys = some u)
    (one : VariablePortReference.observe? p s = some a) (two : VariablePortReference.observe? p u = some b) : a = b := by
  apply Option.some.inj
  rw [← one,← two]
  apply SurvivingMarkedWires.observe_congr
  intro x mem
  obtain ⟨a,la⟩ := Option.isSome_iff_exists.mp ((VariablePortReference.observed one).1 x mem)
  obtain ⟨b,rb⟩ := Option.isSome_iff_exists.mp ((VariablePortReference.observed two).1 x mem)
  have test := List.all_eq_true.mp check x mem
  have eq := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp test a (member ct l la)) b (member ct r rb))
  exact la.trans ((congrArg some eq).trans rb.symm)

end S8S10.PortOrigin.OrderedCopyHistories
