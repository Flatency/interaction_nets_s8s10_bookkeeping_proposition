import S8S10.GroupedSocketDomain

namespace S8S10.PortOrigin.GroupedShellAgreement

open GroupedLambdaSockets (Sockets Axis Shell accepts shells unique piece columns locate)
open FiniteSourceHistory (addresses)
open Development (Mark Marked)
open RepeatedLocalHistory (subtree)
open Source (Addr)

/-- Only the addresses visited and the lambdas passing the given selector
    matter to enumeration. All rejected marks and variable indices may vary. -/
structure Same (t : Term) (w : Mark) (s u : Marked) : Prop where
  shape : addresses s = addresses u
  atLambda : ∀ p m b, accepts t w m = true → (subtree s p = some (.lam m b) ↔ subtree u p = some (.lam m b))

theorem Same.refl (s : Marked) : Same t w s s := ⟨rfl,fun _ _ _ _ => Iff.rfl⟩
theorem Same.var : Same t w (.var m a) (.var n b) := by
  refine ⟨rfl,?_⟩; intro p k v _; cases p <;> simp [subtree]

theorem Same.app (f : Same t w s u) (a : Same t w v z) : Same t w (.app m s v) (.app n u z) := by
  refine ⟨by simp [addresses,f.shape,a.shape],?_⟩
  intro p k part test
  cases p with
  | nil => simp [subtree]
  | cons d ds => cases d with
    | body => rfl
    | fn => exact f.atLambda _ _ _ test
    | arg => exact a.atLambda _ _ _ test

theorem Same.lam (f : Same t w s u) (l : accepts t w m = false) (r : accepts t w n = false) :
    Same t w (.lam m s) (.lam n u) := by
  refine ⟨by simp [addresses,f.shape],?_⟩
  intro p k part test
  cases p with
  | nil =>
    constructor <;> intro eq <;> cases eq <;> simp_all
  | cons d ds => cases d with
    | body => exact f.atLambda _ _ _ test
    | fn | arg => rfl

private def probe (t : Term) (s : Marked) (w : Mark) (region p : Addr) : Option Shell := do
  guard (region.isPrefixOf p)
  let .lam m b ← subtree s p | none
  guard (accepts t w m)
  return (p,m,b)
private theorem probe_iff : probe t s w region p = some (a,m,b) ↔
    p = a ∧ region.isPrefixOf p = true ∧ subtree s p = some (.lam m b) ∧ accepts t w m = true := by
  by_cases pre : region.isPrefixOf p = true
  · cases h : subtree s p with
    | none => simp [probe,pre,h,guard]
    | some z => cases z with
      | app | var => simp [probe,pre,h,guard]
      | lam k v =>
        by_cases ok : accepts t w k = true <;> simp [probe,pre,h,ok,guard,bind,Option.bind] <;> grind
  · simp [probe,pre,guard,bind,Option.bind]

theorem Same.shells (same : Same t w s u) : shells t s w region = shells t u w region := by
  change (addresses s).filterMap (probe t s w region) = (addresses u).filterMap (probe t u w region)
  rw [same.shape]; apply congrArg (fun f => (addresses u).filterMap f)
  funext p; apply Option.ext; rintro ⟨a,m,b⟩
  simp only [probe_iff]
  by_cases pass : accepts t w m = true
  · simp only [pass,and_true,same.atLambda p m b pass]
  · simp [pass]

private theorem traverse (xs : List α) {f g : α → Option β} (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons,h _ (.head _),ih (fun _ m => h _ (.tail _ m))]

def allTickets (k : Sockets) := k.positive.first ++ k.positive.second ++ k.negative.first ++ k.negative.second

theorem locate_eq (all : ∀ w ∈ allTickets k, Same t w s u) : locate t s k i = locate t u k i := by
  have un {w} (mem : w ∈ allTickets k) (reg : Addr) : unique t s w reg = unique t u w reg := by
    unfold unique; rw [(all w mem).shells]
  have col (p : Mark) (a : Addr) (ls : List Mark) (incl : ∀ w ∈ ls, w ∈ allTickets k) :
      columns t s p a ls = columns t u p a ls := by
    unfold columns; rw [traverse ls (fun w m => un (incl w m) (LambdaSocketRows.scope p w a))]
  have pcs := traverse (k.positive.get i) (f := piece t s k.negative) (g := piece t u k.negative) (fun w m => by
    have mem : w ∈ allTickets k := by cases i <;> simp_all [allTickets,Branches.get]
    unfold piece
    rw [un mem]
    simp only [col w _ k.negative.first (fun _ h => by simp [allTickets,h]),col w _ k.negative.second (fun _ h => by simp [allTickets,h])])
  simp only [locate,pcs]

end S8S10.PortOrigin.GroupedShellAgreement
