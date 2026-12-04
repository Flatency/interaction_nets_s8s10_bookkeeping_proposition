import S8S10.NativeStandardSemanticCorrespondence

namespace S8S10.PortOrigin.NativeBetaSubstitution

open Compiler (Builder emit ContainsBuilder SyntaxAt)
open DemandSkeletonRead (socket)
open CompiledSiteNames (termIndex)

private theorem restrictTo (inside : ContainsBuilder g t) (more : Compiler.CompiledForks.Extends s t) :
    ContainsBuilder g s := ⟨fun v hv => inside.nodes v (more.nodes hv),fun e h => inside.wires e (more.wires h)⟩

theorem bind_grows (s : Builder) (sink : Endpoint) (uses : List Endpoint) :
    s.next ≤ (Compiler.bindTree s sink uses).next := by
  have delta := (Compiler.BinderUsePartition.build_layout (id : Endpoint → Endpoint) s sink uses).1
  simp only [List.map_id] at delta
  rw [delta]; omega

theorem emit_grows (t : Term) (A : Placement) (p : List Branch) (e : Endpoint) (s : Builder) :
    s.next ≤ (emit A p e s t).1.next := by
  induction t generalizing p e s with
  | var => exact Nat.le_refl _
  | lam b ih =>
    let st := (s.cell .lam).link e (.port s.next 0)
    have h := ih (p ++ [.body]) (.port s.next 2) st
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans h (bind_grows ..))
  | app f x hf hx =>
    let st := (s.cell (if A p then .app else .lapp)).link e (.port s.next (if A p then 2 else 0))
    let fn := Endpoint.port s.next (if A p then 0 else 2)
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (hf (p ++ [.fn]) fn st) (hx ..))

/-- A subtree of this particular compilation, with its actual incoming socket,
    allocation interval, and enclosing physical lambdas. -/
structure Fragment (g : Net Tag) (A : Placement) (t : Term) where
  path : List Branch
  entry : Endpoint
  start : Builder
  env : List Nat
  inside : ContainsBuilder g (emit A path entry start t).1
  tree : SyntaxAt g env entry t
  older : ∀ i ∈ env, i < start.next

namespace Fragment

abbrev lo (z : Fragment g A t) := z.start.next
abbrev hi (z : Fragment g A t) := (emit A z.path z.entry z.start t).1.next
abbrev index (z : Fragment g A t) := termIndex A z.path z.entry z.start t
abbrev reg {g : Net Tag} := FanNativeWires.Regular g
abbrev branchStart (z : Fragment g A (.lam b)) := (z.start.cell .lam).link z.entry (.port z.lo 0)
abbrev tag (z : Fragment g A (.app f x)) : Tag := if A z.path then .app else .lapp
abbrev callee (z : Fragment g A (.app f x)) := Endpoint.port z.lo (if A z.path then 0 else 2)
abbrev receiver (z : Fragment g A (.app f x)) := Endpoint.port z.lo (if A z.path then 2 else 0)
abbrev appStart (z : Fragment g A (.app f x)) := (z.start.cell z.tag).link z.entry z.receiver
abbrev middle (z : Fragment g A (.app f x)) := (emit A (z.path ++ [.fn]) z.callee z.appStart f).1

theorem bounds (z : Fragment g A t) : z.lo ≤ z.hi := emit_grows ..

def base (A : Placement) (t : Term) (ct : t.Closed) : Fragment (compileRoot A t) A t :=
  ⟨[],.port 0 0,⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩,[],
    ⟨fun _ h => List.mem_reverse.mpr h,fun _ h => .inl (List.mem_reverse.mpr h)⟩,Compiler.compileRoot_syntax A t ct,by simp⟩

theorem lambda_header (z : Fragment g A (.lam b)) : (z.lo,Tag.lam) ∈ g.nodes ∧ g.HasWire z.entry (.port z.lo 0) := by
  have inside := restrictTo z.inside (Compiler.CompiledForks.bind_extends ..)
  have before : ContainsBuilder g z.branchStart := restrictTo inside (Compiler.CompiledForks.emit_extends _ _ _ _ b)
  exact ⟨before.nodes _ List.mem_cons_self,before.wires _ List.mem_cons_self⟩

def body (z : Fragment g A (.lam b)) (r : reg (g := g)) : Fragment g A b where
  path := z.path ++ [.body]
  entry := .port z.lo 2
  start := z.branchStart
  env := z.lo :: z.env
  inside := restrictTo z.inside (Compiler.CompiledForks.bind_extends ..)
  tree := by
    cases z.tree with
    | lam node wire b =>
      obtain ⟨eq,_⟩ := Endpoint.port.inj (unique_mate r.unique wire z.lambda_header.2)
      simpa only [eq] using b
  older := by
    intro i mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact Nat.lt_succ_self _
    · exact Nat.lt.step (z.older i old)

theorem body_upper (z : Fragment g A (.lam b)) (r : reg (g := g)) : (z.body r).hi ≤ z.hi := bind_grows ..

theorem head_live (z : Fragment g A (.app f x)) : (z.lo,z.tag) ∈ g.nodes ∧ g.HasWire z.entry z.receiver := by
  have left : ContainsBuilder g z.middle := restrictTo z.inside (Compiler.CompiledForks.emit_extends _ _ _ _ x)
  have header : ContainsBuilder g z.appStart := restrictTo left (Compiler.CompiledForks.emit_extends _ _ _ _ f)
  exact ⟨header.nodes _ List.mem_cons_self,header.wires _ List.mem_cons_self⟩

theorem app_kind (z : Fragment g A (.app f x)) : z.tag = .app ∨ z.tag = .lapp := by
  cases h : A z.path <;> simp [tag,h]

theorem callee_socket (z : Fragment g A (.app f x)) : z.callee = socket z.tag z.lo 0 := by
  cases h : A z.path <;> simp [callee,tag,h,socket,AffineAdminPatch.syntaxSlot]

theorem result_socket (z : Fragment g A (.app f x)) : z.receiver = socket z.tag z.lo 2 := by
  cases h : A z.path <;> simp [receiver,tag,h,socket,AffineAdminPatch.syntaxSlot]

theorem operand_socket (z : Fragment g A (.app f x)) : Endpoint.port z.lo 1 = socket z.tag z.lo 1 := by
  cases h : A z.path <;> simp [tag,h,socket,AffineAdminPatch.syntaxSlot]

private theorem children (z : Fragment g A (.app f x)) (r : reg (g := g)) :
    SyntaxAt g z.env z.callee f ∧ SyntaxAt g z.env (.port z.lo 1) x := by
  have wire := z.head_live.2
  cases z.tree <;> rename_i nd link fn arg <;>
    obtain ⟨eq,slot⟩ := Endpoint.port.inj (unique_mate r.unique wire link) <;>
    cases act : A z.path <;> simp [act] at slot <;>
    exact ⟨by simpa only [callee,act,eq] using fn,by simpa only [eq] using arg⟩

def left (z : Fragment g A (.app f x)) (r : reg (g := g)) : Fragment g A f :=
  ⟨z.path ++ [.fn],z.callee,z.appStart,z.env,restrictTo z.inside (Compiler.CompiledForks.emit_extends _ _ _ _ x),
    (z.children r).1,fun i h => Nat.lt.step (z.older i h)⟩

def right (z : Fragment g A (.app f x)) (r : reg (g := g)) : Fragment g A x :=
  ⟨z.path ++ [.arg],.port z.lo 1,z.middle,z.env,z.inside,(z.children r).2,
    fun i h => Nat.lt_of_lt_of_le (show i < z.appStart.next from Nat.lt.step (z.older i h))
      (emit_grows f A (z.path ++ [Branch.fn]) z.callee z.appStart)⟩

theorem nd (z : Fragment g A t) : z.env.Nodup := by
  have stack {ctx q v} (tree : SyntaxAt g ctx q v) : ctx.Nodup := by
    induction tree with
    | var distinct _ _ _ => exact distinct
    | lam _ _ _ child => exact (List.nodup_cons.mp child).2
    | app _ _ _ _ fn _ | lapp _ _ _ _ fn _ => exact fn
  exact stack z.tree

theorem site_range (t : Term) (z : Fragment g A t) (r : reg (g := g)) (p : List Branch)
    (found : z.index.read (p,.syntax) = some (n,kind)) : z.lo ≤ n ∧ n < z.hi := by
  induction t generalizing p with
  | var => cases found
  | lam b ih =>
    cases p with
    | nil =>
      have eq : n = z.lo := congrArg Prod.fst (Option.some.inj found).symm
      rw [eq]
      exact ⟨Nat.le_refl _,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (z.body r).bounds (z.body_upper r))⟩
    | cons d p =>
      cases d <;> try cases found
      obtain ⟨low,high⟩ := ih (z.body r) p found
      exact ⟨Nat.le_trans (Nat.le_succ _) low,Nat.lt_of_lt_of_le high (z.body_upper r)⟩
  | app f x fn arg =>
    cases p with
    | nil =>
      have eq : n = z.lo := congrArg Prod.fst (Option.some.inj found).symm
      rw [eq]
      exact ⟨Nat.le_refl _,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (z.left r).bounds (z.right r).bounds)⟩
    | cons d p =>
      cases d with
      | body => cases found
      | fn =>
        obtain ⟨lower,upper⟩ := fn (z.left r) p found
        exact ⟨Nat.le_trans (Nat.le_succ _) lower,Nat.lt_of_lt_of_le upper ((z.right r).bounds)⟩
      | arg =>
        obtain ⟨lower,upper⟩ := arg (z.right r) p found
        exact ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_trans (z.left r).bounds lower),upper⟩

end Fragment
end S8S10.PortOrigin.NativeBetaSubstitution
