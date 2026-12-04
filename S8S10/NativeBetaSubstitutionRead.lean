import S8S10.NativeBetaSubstitutionWires
import S8S10.NativeBetaSubstitutionFragments
import S8S10.LambdaSubstitution

namespace S8S10.PortOrigin.NativeBetaSubstitution.Firing

open Compiler (SyntaxAt)
open DemandTransparentRead (ReadsAt)
open DemandSkeletonRead (socket)

def Binders (w : Firing) (env : List Nat) := ∀ i ∈ env, (i,Tag.lam) ∈ w.input.nodes ∧ w.Away i
def Free (w : Firing) (z : Fragment w.input w.placement t) := ∀ i, z.lo ≤ i → i < z.hi → w.Away i

theorem Binders.cons {w : Firing} (old : w.Binders env) (lam : (i,Tag.lam) ∈ w.input.nodes) (away : w.Away i) :
    w.Binders (i :: env) :=
  fun _ h => (List.mem_cons.mp h).elim (fun eq => eq ▸ ⟨lam,away⟩) (old _)

private theorem Binders.names {w : Firing} (safe : w.Binders env) (atN : n ∈ env) : w.name (w.resid n) = n :=
  (w.lam (safe _ atN).1 (safe _ atN).2).2

private theorem maps_apart {w : Firing} (safe : w.Binders env) (right : w.name (w.resid n) = n)
    (outside : n ∉ env) : w.resid n ∉ env.map w.resid := by
  rintro member
  obtain ⟨m,occurs,eq⟩ := List.mem_map.mp member
  have same := (safe.names occurs).symm.trans ((congrArg w.name eq).trans right)
  exact outside (same ▸ occurs)

private theorem position {w : Firing} (safe : w.Binders locals) (nd : locals.Nodup)
    (lookup : locals[i]? = some n) (extra : List Nat) :
    ((locals.map w.resid) ++ extra).idxOf? (w.resid n) = some i := by
  induction locals generalizing i with
  | nil => simp at lookup
  | cons x xs ih =>
    obtain ⟨different,ds⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => cases lookup; simp [List.idxOf?_cons]
    | succ i =>
      change xs[i]? = some n at lookup
      obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp lookup
      have inTail : n ∈ xs := eq ▸ List.getElem_mem bound
      have nameX := safe.names (List.mem_cons_self (a := x) (l := xs))
      have nameN := safe.names (List.mem_cons_of_mem x inTail)
      have no : w.resid x ≠ w.resid n := fun eq => different
        ((nameX.symm.trans ((congrArg w.name eq).trans nameN)).symm ▸ inTail)
      have sub := ih (fun j h => safe j (List.mem_cons_of_mem _ h)) ds lookup
      simp [List.idxOf?_cons,no,sub]

private theorem prefix_position {n : Nat} (pre : List Nat) (missing : n ∉ pre) (known : tail.idxOf? n = some i) :
    (pre ++ tail).idxOf? n = some (pre.length + i) := by
  induction pre with
  | nil => simpa using known
  | cons a xs ih =>
    have ne : a ≠ n := by rintro rfl; exact missing List.mem_cons_self
    have absent : n ∉ xs := fun h => missing (List.mem_cons_of_mem _ h)
    simp [List.idxOf?_cons,ne,ih absent,Nat.add_assoc,Nat.add_comm]

private theorem varAt (w : Firing) {id : Nat} (sign : Sink w.output e) (loc : w.Located e (.port id 1))
    (tag : (id,Tag.lam) ∈ w.input.nodes) (away : w.Away id) (index : env.idxOf? (w.resid id) = some i) :
    ReadsAt w.output env e (.var i) := by
  rw [List.idxOf?_eq_map_finIdxOf?_val,Option.map_eq_some_iff] at index
  obtain ⟨k,h,rfl⟩ := index
  exact w.binder sign loc tag away k h

def lifts (σ : Nat → Term) : Nat → Nat → Term
  | 0 => σ
  | n+1 => Term.liftSubst (lifts σ n)

private theorem lift_local (σ : Nat → Term) (short : i < n) : lifts σ n i = .var i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with
    | zero => rfl
    | succ i => simp [lifts,Term.liftSubst,ih (Nat.lt_of_succ_lt_succ short),Term.rename]

private theorem rename_self (t : Term) : t.rename (fun i => i) = t := by
  simpa only [Term.substitute_var] using Term.substitute_after_rename t (fun i => i) Term.var

theorem lift_outer (σ : Nat → Term) (n i : Nat) : lifts σ n (n+i) = (σ i).rename (fun j => j+n) := by
  induction n with
  | zero => simp [lifts,rename_self]
  | succ n ih =>
    rw [Nat.succ_add]
    change (lifts σ n (n+i)).rename Nat.succ = _
    rw [ih,Term.rename_compose]
    rfl

theorem Free.body {w : Firing} {z : Fragment w.input w.placement (.lam b)} (free : w.Free z) (reg) :
    w.Free (z.body reg) := fun i le hi => free i (Nat.le_trans (Nat.le_succ _) le) (Nat.lt_of_lt_of_le hi (z.body_upper reg))

theorem Free.left {w : Firing} {z : Fragment w.input w.placement (.app f a)} (free : w.Free z) (reg) :
    w.Free (z.left reg) := fun i le hi => free i (Nat.le_trans (Nat.le_succ _) le) (Nat.lt_of_lt_of_le hi (z.right reg).bounds)

theorem Free.right {w : Firing} {z : Fragment w.input w.placement (.app f a)} (free : w.Free z) (reg) :
    w.Free (z.right reg) := fun i le hi => free i (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (z.left reg).bounds le)) hi

theorem render (w : Firing) (t : Term) (outer extra : List Nat) (σ : Nat → Term)
    (value : ∀ (locals : List Nat), w.Binders locals → (locals ++ outer).Nodup →
      ∀ i id, outer[i]? = some id → ∀ e, Sink w.output e → w.Located e (.port id 1) →
        ReadsAt w.output (locals.map w.resid ++ extra) e (lifts σ locals.length (locals.length+i)))
    (z : Fragment w.input w.placement t) (locals : List Nat) (ctx : z.env = locals ++ outer)
    (safe : w.Binders locals) (free : w.Free z) (src : Sink w.output e) (loc : w.Located e z.entry) :
    ReadsAt w.output (locals.map w.resid ++ extra) e (t.substitute (lifts σ locals.length)) := by
  let reg := FanNativeWires.Regular.of_wellFormed w.wf
  induction t generalizing e locals with
  | var k =>
    cases z.tree with
    | @var _ _ _ id distinct lookup live tree =>
      rw [ctx] at distinct lookup
      apply w.uses tree src loc
      intro q neg reach
      by_cases short : k < locals.length
      · have found := (List.getElem?_append_left short).symm.trans lookup
        obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp found
        have owner := safe id (eq ▸ List.getElem_mem bound)
        change ReadsAt _ _ _ (lifts σ locals.length k)
        rw [lift_local σ short]
        exact varAt w neg reach live owner.2 (position safe (List.nodup_append.mp distinct).1 found extra)
      · have ge := Nat.le_of_not_gt short
        have found := (List.getElem?_append_right ge).symm.trans lookup
        simpa only [Term.substitute,show locals.length + (k-locals.length) = k by omega] using
          value locals safe distinct _ id found q neg reach
  | lam b ih =>
    have lower : w.Away z.lo := free _ (Nat.le_refl _) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (z.body reg).bounds (z.body_upper reg)))
    apply w.abstraction src (loc.along z.lambda_header.2) z.lambda_header.1 lower
    intro q neg link
    exact ih (z.body reg) (z.lo::locals) (congrArg (z.lo :: ·) ctx) (safe.cons z.lambda_header.1 lower)
      (free.body reg) neg link
  | app f a left right =>
    have lower : w.Away z.lo := free _ (Nat.le_refl _) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (z.left reg).bounds (z.right reg).bounds))
    apply w.application src (z.result_socket ▸ loc.along z.head_live.2) z.head_live.1 z.app_kind lower
    · intro q neg link
      rw [← z.callee_socket] at link
      exact left (z.left reg) locals ctx safe (free.left reg) neg link
    · intro q neg link
      rw [← z.operand_socket] at link
      exact right (z.right reg) locals ctx safe (free.right reg) neg link

/-- Read an arbitrary open subtree with intervening physical binders inserted
    before its original environment. Precisely its free indices are shifted. -/
theorem shifted (w : Firing) (z : Fragment w.input w.placement t) (extra : List Nat)
    (safe : w.Binders z.env) (extraSafe : w.Binders extra) (apart : ∀ n ∈ z.env, n ∉ extra)
    (free : w.Free z) (src : Sink w.output e) (loc : w.Located e z.entry) :
    ReadsAt w.output (extra.map w.resid ++ z.env.map w.resid) e (t.rename (fun i => i+extra.length)) := by
  let σ (i : Nat) := Term.var (i+extra.length)
  have liftValue (locals : List Nat) (fresh : w.Binders locals) (nd : (locals ++ z.env).Nodup)
      (i id : Nat) (found : z.env[i]? = some id) (q : Endpoint) (neg : Sink w.output q) (reach : w.Located q (.port id 1)) :
      ReadsAt w.output (locals.map w.resid ++ (extra.map w.resid ++ z.env.map w.resid)) q (lifts σ locals.length (locals.length+i)) := by
    obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp found
    have member : id ∈ z.env := eq ▸ List.getElem_mem bound
    have resident := safe id member
    have noLocal : id ∉ locals := fun atL => (List.nodup_append.mp nd).2.2 _ atL _ member rfl
    have nk := safe.names member
    have leftAbsent := maps_apart fresh nk noLocal
    have extraAbsent := maps_apart extraSafe nk (apart id member)
    have old : (z.env.map w.resid).idxOf? (w.resid id) = some i := by
      simpa using position safe z.nd found []
    have after := prefix_position (locals.map w.resid) leftAbsent (prefix_position (extra.map w.resid) extraAbsent old)
    rw [lift_outer]
    exact varAt w neg reach resident.1 resident.2 (by simpa [σ,Term.rename,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using after)
  have result := w.render t z.env (extra.map w.resid ++ z.env.map w.resid) σ liftValue z [] rfl (by simp [Binders]) free src loc
  have sh : t.substitute σ = t.rename (fun i => i+extra.length) := by
    have identity := Term.substitute_after_rename t (fun i => i+extra.length) Term.var
    simpa only [Term.substitute_var,σ] using identity.symm
  simpa only [List.map_nil,List.nil_append,List.length_nil,lifts,sh] using result

theorem unchanged (w : Firing) (z : Fragment w.input w.placement t) (safe : w.Binders z.env)
    (free : w.Free z) (src : Sink w.output e) (loc : w.Located e z.entry) :
    ReadsAt w.output (z.env.map w.resid) e t := by
  simpa [rename_self] using w.shifted z [] safe (by simp [Binders]) (by simp) free src loc

private def substitution (x : Term) : Nat → Term
  | 0 => x
  | i+1 => .var i

private theorem above_cut (w : Firing) (z : Fragment w.input w.placement (.app (.lam b) x)) (reg)
    (owner : (z.left reg).lo = w.fn) (app : z.lo = w.ap) :
    w.Free ((z.left reg).body reg) ∧ w.Free (z.right reg) := by
  have index : z.lo+1 = w.fn := owner
  have safe (n : Nat) (high : z.lo+2 ≤ n) : w.Away n := by unfold Away; omega
  refine ⟨fun n bound _ => safe n bound,fun n bound _ => safe n ?_⟩
  exact Nat.le_trans (Nat.le_trans ((z.left reg).body reg).bounds ((z.left reg).body_upper reg)) bound

/-- Render the complete open operand at any occurrence reached through the
    consumed lambda's original use tree. The lexical shift counts precisely
    the new binders between the application and that use. -/
theorem argument_at_use (w : Firing) (z : Fragment w.input w.placement (.app (.lam b) x))
    (reg : FanNativeWires.Regular w.input) (owner : (z.left reg).lo = w.fn) (app : z.lo = w.ap)
    (safe : w.Binders z.env) (locals : List Nat) (fresh : w.Binders locals)
    (disjoint : ∀ n ∈ z.env, n ∉ locals) (src : Sink w.output e) (loc : w.Located e old)
    (use_ : Compiler.BinderReadPath w.input old (.port w.fn 1)) :
    ReadsAt w.output (locals.map w.resid ++ z.env.map w.resid) e (x.rename (fun i => i+locals.length)) := by
  apply w.uses use_ src loc
  intro q neg link
  have head : (w.ap,z.tag) ∈ w.input.nodes := by simpa only [← app] using z.head_live.1
  have plugged := (w.seam head z.app_kind 1).mpr link
  rw [← app,← z.operand_socket] at plugged
  exact w.shifted (z.right reg) locals safe fresh disjoint (above_cut w z reg owner app).2 neg plugged

theorem redex (w : Firing) (z : Fragment w.input w.placement (.app (.lam b) x))
    (reg : FanNativeWires.Regular w.input) (owner : (z.left reg).lo = w.fn) (app : z.lo = w.ap)
    (safe : w.Binders z.env) (src : Sink w.output e) (loc : w.Located e z.entry) :
    ReadsAt w.output (z.env.map w.resid) e (b.instantiate x) := by
  obtain ⟨bodyFree,argFree⟩ := above_cut w z reg owner app
  let σ := substitution x
  let gamma := z.env
  have node : (w.ap,z.tag) ∈ w.input.nodes := by simpa only [← app] using z.head_live.1
  have fromRoot : w.Located e (socket z.tag w.ap 2) := by simpa only [← app,← z.result_socket] using loc.along z.head_live.2
  have bodyLoc := (w.seam node z.app_kind 2).mp fromRoot
  have outerValue (locals : List Nat) (fresh : w.Binders locals) (nd : (locals ++ (w.fn :: gamma)).Nodup)
      (i id : Nat) (lookup : (w.fn :: gamma)[i]? = some id) (q : Endpoint) (neg : Sink w.output q) (bind : w.Located q (.port id 1)) :
      ReadsAt w.output (locals.map w.resid ++ gamma.map w.resid) q (lifts σ locals.length (locals.length+i)) := by
    have apart (j : Nat) (inGamma : j ∈ gamma) : j ∉ locals := fun atL =>
      (List.nodup_append.mp nd).2.2 _ atL _ (List.mem_cons_of_mem _ inGamma) rfl
    rw [lift_outer]
    cases i with
    | zero =>
      obtain rfl : id = w.fn := by simpa using lookup.symm
      have argLoc := (w.seam node z.app_kind 1).mpr bind
      rw [← app,← z.operand_socket] at argLoc
      exact w.shifted (z.right reg) locals safe fresh apart argFree neg argLoc
    | succ i =>
      change gamma[i]? = some id at lookup
      obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp lookup
      have mem : id ∈ gamma := eq ▸ List.getElem_mem bound
      have resident := safe id mem
      have old : (gamma.map w.resid).idxOf? (w.resid id) = some i := by simpa using position safe z.nd lookup []
      have idx := prefix_position (locals.map w.resid) (maps_apart fresh (safe.names mem) (apart id mem)) old
      exact varAt w neg bind resident.1 resident.2 (by simpa [σ,substitution,Term.rename,Nat.add_comm] using idx)
  let body := (z.left reg).body reg
  have ctx : body.env = [] ++ (w.fn :: gamma) := by change (z.left reg).lo :: gamma = _; rw [owner]; rfl
  have produced := w.render b (w.fn :: gamma) (gamma.map w.resid) σ outerValue body [] ctx (by simp [Binders])
    bodyFree src (by simpa only [body,← owner] using bodyLoc)
  exact produced

end S8S10.PortOrigin.NativeBetaSubstitution.Firing
