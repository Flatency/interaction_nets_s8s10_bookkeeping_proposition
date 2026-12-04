import S8S10.NativeReadCorridorTransfer

/-! A relation between two native read cursors. Transparent corridors may
have different finite lengths on the two sides. Lambda owner numbers
may differ; variable agreement is on lexical indices, not owner IDs. -/
namespace S8S10.PortOrigin.NativeRelationalRead

open NativeReadCorridorTransfer (Cursor Move Skip mono)
open NativeBalancedFanRead (positions)

structure Point (K : Type u) where
  env : List Nat
  cursor : Cursor K

def reposition (p : Point K) (c : Cursor K) : Point K := ⟨p.env,c⟩
def under (p : Point K) (n : Nat) (ctx : FanContext.Context K) : Point K :=
  ⟨n :: p.env,(.port n 2,ctx)⟩

abbrev step (m : Move K) (p : Point K) := m p.cursor.1 p.cursor.2
abbrev read (m : Move K) (k : Nat) (p : Point K) :=
  NativeReadCorridorTransfer.read m k p.env p.cursor.2 p.cursor.1

/-- Matching syntax layers, with recursive hypotheses about new cursors
rather than about the terms those cursors eventually read. -/
inductive Layer (l : Move K) (r : Move L) (R : Point K → Point L → Prop)
    (p : Point K) (q : Point L) : Prop where
  | stuck (left : step l p = (.stuck,c)) (right : step r q = (.stuck,d))
  | binder (left : step l p = (.binder i,c)) (right : step r q = (.binder j,d))
      (indices : positions p.env i = positions q.env j)
  | lam (left : step l p = (.abstraction i,c)) (right : step r q = (.abstraction j,d))
      (body : R (under p i c) (under q j d))
  | app (left : step l p = (.application f a,c)) (right : step r q = (.application h b,d))
      (fn : R (reposition p (f,c)) (reposition q (h,d))) (arg : R (reposition p (a,c)) (reposition q (b,d)))
  | follow (left : step l p = (.follow e,c)) (right : step r q = (.follow f,d))
      (tail : R (reposition p (e,c)) (reposition q (f,d)))

/-- Each related pair admits finite actual reader hops to matching layers.
There is no uniform bound on either hop count. -/
def Alignment (l : Move K) (r : Move L) (R : Point K → Point L → Prop) : Prop :=
  ∀ p q, R p q →
    ∃ n m pc qc, Skip l n p.cursor pc ∧ Skip r m q.cursor qc ∧
      Layer l r R (reposition p pc) (reposition q qc)

private theorem Layer.swap (h : Layer l r R p q) : Layer r l (fun x y => R y x) q p := by
  cases h with
  | stuck l r => exact .stuck r l
  | binder l r eq => exact .binder r l eq.symm
  | lam l r next => exact .lam r l next
  | app l r fn arg => exact .app r l fn arg
  | follow l r next => exact .follow r l next

theorem Alignment.swap (sim : Alignment l r R) :
    Alignment r l (fun x y => R y x) := by
  intro q p pair
  obtain ⟨n,m,pc,qc,skipL,skipR,rel⟩ := sim p q pair
  exact ⟨m,n,qc,pc,skipR,skipL,rel.swap⟩

private theorem jump (path : Skip m n p.cursor c)
    (seen : read m k (reposition p c) = some t) : read m (k+n) p = some t :=
  (path.add k p.env).trans seen

/-- Any successful finite read can be transferred. The resulting fuel can
depend on the input stacks, branching, and traversal length. -/
theorem forward (sim : Alignment l r R) (pair : R p q)
    (hit : read l k p = some t) : ∃ f, read r f q = some t := by
  induction k using Nat.strongRecOn generalizing p q t with
  | ind k ih =>
    obtain ⟨n,m,pc,qc,walkL,walkR,layer⟩ := sim p q pair
    obtain ⟨rest,spent,hit⟩ := walkL.consume hit
    cases rest with
    | zero => contradiction
    | succ f =>
      have small : f < k := by omega
      suffices there : ∃ u, read r u (reposition q qc) = some t by
        obtain ⟨v,cert⟩ := there
        exact ⟨v+m,jump walkR cert⟩
      change read l f.succ (reposition p pc) = some t at hit
      cases layer with
      | stuck left _ =>
        simp only [read,NativeBalancedFanRead.decode.eq_2,left] at hit
        contradiction
      | binder left right indices =>
        refine ⟨1,?_⟩
        simp only [read,NativeBalancedFanRead.decode.eq_2,left] at hit
        simp only [read,NativeBalancedFanRead.decode.eq_2,right,← indices]
        exact hit
      | lam left right body =>
        simp only [read,NativeBalancedFanRead.decode.eq_2,left] at hit
        obtain ⟨b,old,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨u,new⟩ := ih f small body old
        refine ⟨u+1,?_⟩
        simpa only [read,under,NativeBalancedFanRead.decode.eq_2,right,Option.map_eq_some_iff] using
          (show ∃ z, read r u _ = some z ∧ z.lam = b.lam from ⟨b,new,rfl⟩)
      | app left right fn arg =>
        simp only [read,NativeBalancedFanRead.decode.eq_2,left] at hit
        obtain ⟨a,oldfn,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨b,oldarg,rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨u,newfn⟩ := ih f small fn oldfn
        obtain ⟨v,newarg⟩ := ih f small arg oldarg
        have fn' := mono newfn (Nat.le_max_left u v)
        have arg' := mono newarg (Nat.le_max_right u v)
        refine ⟨max u v+1,?_⟩
        change NativeBalancedFanRead.decode r (max u v).succ q.env qc.2 qc.1 = _
        change r qc.1 qc.2 = _ at right
        rw [NativeBalancedFanRead.decode.eq_2,right]
        simp only [reposition] at fn' arg'
        simp only [fn',arg',Option.bind_some,Option.map_some]
      | follow left right next =>
        simp only [read,NativeBalancedFanRead.decode.eq_2,left] at hit
        obtain ⟨u,new⟩ := ih f small next hit
        refine ⟨u+1,?_⟩
        change NativeBalancedFanRead.decode r u.succ q.env qc.2 qc.1 = _
        change r qc.1 qc.2 = _ at right
        rw [NativeBalancedFanRead.decode.eq_2,right]
        exact new

theorem iff_readable (sim : Alignment l r R) (pair : R p q) :
    (∃ k, read l k p = some t) ↔ (∃ k, read r k q = some t) :=
  ⟨fun ⟨_,hit⟩ => forward sim pair hit,fun ⟨_,hit⟩ => forward sim.swap pair hit⟩

/-- The bounded same-owner ANN proof is a special case of the relational
interface. This also specifies how to reuse existing layer certificates. -/
theorem of_layers (sim : NativeReadCorridorTransfer.Layers l r ok bound) :
    Alignment l r (fun p q => p = q ∧ ok p.cursor.1) := by
  rintro p q ⟨rfl,valid⟩
  obtain ⟨n,pc,_,walk,agree,children⟩ := sim p.cursor.1 p.cursor.2 valid
  refine ⟨n,0,pc,p.cursor,walk,.nil,?_⟩
  rcases move : r p.cursor.1 p.cursor.2 with ⟨v,c⟩
  rw [move] at agree children
  cases v with
  | stuck => exact .stuck agree move
  | binder => exact .binder agree move rfl
  | abstraction => exact .lam agree move ⟨rfl,children⟩
  | application => exact .app agree move ⟨rfl,children.1⟩ ⟨rfl,children.2⟩
  | follow => exact .follow agree move ⟨rfl,children⟩

end S8S10.PortOrigin.NativeRelationalRead
