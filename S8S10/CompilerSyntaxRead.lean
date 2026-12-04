import S8S10.BinderReadPath
import S8S10.CompilerWellFormed
import S8S10.CompiledForks

namespace S8S10.Compiler

/-- The compiler's syntax sockets in a containing net. A variable records the
    actual lexical owner and a path through the owner's physical use tree. -/
inductive SyntaxAt (g : Net Tag) : List Nat → Endpoint → Term → Prop where
  | var {id : Nat} (distinct : env.Nodup) (lookup : env[i]? = some id) (tag : (id,.lam) ∈ g.nodes)
      (bound : BinderReadPath g sink (.port id 1)) : SyntaxAt g env sink (.var i)
  | lam {id : Nat} (tag : (id,.lam) ∈ g.nodes) (link : g.HasWire sink (.port id 0))
      (body : SyntaxAt g (id :: env) (.port id 2) b) : SyntaxAt g env sink (.lam b)
  | app {id : Nat} (tag : (id,.app) ∈ g.nodes) (link : g.HasWire sink (.port id 2))
      (fn : SyntaxAt g env (.port id 0) f) (arg : SyntaxAt g env (.port id 1) a) :
      SyntaxAt g env sink (.app f a)
  | lapp {id : Nat} (tag : (id,.lapp) ∈ g.nodes) (link : g.HasWire sink (.port id 0))
      (fn : SyntaxAt g env (.port id 2) f) (arg : SyntaxAt g env (.port id 1) a) :
      SyntaxAt g env sink (.app f a)

structure ContainsBuilder (g : Net Tag) (s : Builder) : Prop where
  nodes : ∀ n ∈ s.nodes, n ∈ g.nodes
  wires : ∀ w ∈ s.wires, g.HasWire w.1 w.2

private theorem ContainsBuilder.of_extends (inc : ContainsBuilder g t) (sub : CompiledForks.Extends s t) :
    ContainsBuilder g s := ⟨fun n h => inc.nodes n (sub.nodes h),fun w h => inc.wires w (sub.wires h)⟩

private theorem emit_next_mono (t : Term) (A : Placement) (path : List Branch) (sink : Endpoint) (s : Builder) :
    s.next ≤ (emit A path sink s t).1.next := by
  induction t generalizing path sink s with
  | var => exact Nat.le_refl _
  | lam b ih =>
    have bound (st : Builder) (src : Endpoint) (uses : List Endpoint) : st.next ≤ (bindTree st src uses).next := by
      have size := (BinderUsePartition.build_layout (id : Endpoint → Endpoint) st src uses).1
      simp only [List.map_id] at size
      rw [size]
      omega
    have body := ih (path ++ [.body]) (.port s.next 2) ((s.cell .lam).link sink (.port s.next 0))
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans body (bound ..))
  | app f a hf ha =>
    let tag := if A path then Tag.app else .lapp
    let start := (s.cell tag).link sink (.port s.next (if A path then 2 else 0))
    have left := hf (path ++ [.fn]) (.port s.next (if A path then 0 else 2)) start
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans left (ha ..))

/-- The surrounding net discharges each still-open variable through a binder
    in the supplied lexical environment, at its actual pending socket. -/
def PendingBound (g : Net Tag) (env : List Nat) (uses : Uses) : Prop :=
  ∀ i sink, (i,sink) ∈ uses → ∃ id, env[i]? = some id ∧ (id,.lam) ∈ g.nodes ∧
    BinderReadPath g sink (.port id 1)

theorem emit_syntax (t : Term) (A : Placement) (path : List Branch) (sink : Endpoint) (s : Builder)
    (g : Net Tag) (env : List Nat) (distinct : env.Nodup) (older : ∀ id ∈ env, id < s.next)
    (inside : ContainsBuilder g (emit A path sink s t).1)
    (pending : PendingBound g env (emit A path sink s t).2) :
    SyntaxAt g env sink t := by
  induction t generalizing path sink s env with
  | var i =>
    obtain ⟨id,lookup,tag,bound⟩ := pending i sink (by simp [emit])
    exact .var distinct lookup tag bound
  | lam b ih =>
    let start := (s.cell .lam).link sink (.port s.next 0)
    let body := emit A (path ++ [.body]) (.port s.next 2) start b
    let uses := binderSinks body.2
    change ContainsBuilder g (bindTree body.1 (.port s.next 1) uses) at inside
    change PendingBound g env (outerUses body.2) at pending
    have bodyIn := inside.of_extends (CompiledForks.bind_extends ..)
    have startIn : ContainsBuilder g start := bodyIn.of_extends (CompiledForks.emit_extends _ _ _ _ b)
    have tag := startIn.nodes (s.next,.lam) (by simp [start,Builder.link,Builder.cell])
    have link := startIn.wires (sink,.port s.next 0) (by simp [start,Builder.link])
    refine .lam tag link (ih _ _ start (s.next :: env) ?_ ?_ bodyIn ?_)
    · exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (older _ h),distinct⟩
    · intro id live
      change id < s.next+1
      rcases List.mem_cons.mp live with rfl | live
      · omega
      · exact Nat.lt.step (older _ live)
    · intro i e mem
      change (i,e) ∈ body.2 at mem
      cases i with
      | zero =>
        have used : e ∈ uses := List.mem_filterMap.mpr ⟨(0,e),mem,rfl⟩
        exact ⟨s.next,rfl,tag,bindTree_read_path _ _ _ inside.nodes inside.wires used⟩
      | succ i =>
        obtain ⟨id,lookup,tag,bound⟩ := pending i e (List.mem_filterMap.mpr ⟨(i+1,e),mem,rfl⟩)
        exact ⟨id,lookup,tag,bound⟩
  | app f a hf ha =>
    let active := A path
    let fn := Endpoint.port s.next (if active then 0 else 2)
    let target := Endpoint.port s.next (if active then 2 else 0)
    let tag : Tag := if active then .app else .lapp
    let start := (s.cell tag).link sink target
    let left := emit A (path ++ [.fn]) fn start f
    let right := emit A (path ++ [.arg]) (.port s.next 1) left.1 a
    change ContainsBuilder g right.1 at inside
    change PendingBound g env (left.2 ++ right.2) at pending
    have leftIn : ContainsBuilder g left.1 := inside.of_extends (CompiledForks.emit_extends _ _ _ _ a)
    have grows := emit_next_mono f A (path ++ [.fn]) fn start
    have startIn : ContainsBuilder g start := leftIn.of_extends (CompiledForks.emit_extends _ _ _ _ f)
    have live := startIn.nodes (s.next,tag) (by simp [start,Builder.link,Builder.cell])
    have link := startIn.wires (sink,target) (by simp [start,Builder.link])
    have allocated : ∀ id ∈ env, id < start.next := fun id h => Nat.lt.step (older id h)
    have lf := hf _ _ start env distinct allocated leftIn
      (fun i e h => pending i e (List.mem_append_left _ h))
    have rt := ha _ _ left.1 env distinct (fun id h => Nat.lt_of_lt_of_le (allocated id h) grows) inside
      (fun i e h => pending i e (List.mem_append_right _ h))
    cases h : active
    · exact .lapp (by simpa [tag,h] using live) (by simpa [target,h] using link)
        (by simpa [fn,h] using lf) rt
    · exact .app (by simpa [tag,h] using live) (by simpa [target,h] using link)
        (by simpa [fn,h] using lf) rt

theorem compileRoot_syntax (A : Placement) (t : Term) (closed : t.Closed) :
    SyntaxAt (compileRoot A t) [] (.port 0 0) t := by
  apply emit_syntax t A [] (.port 0 0) ⟨1,[(0,.nfrcNeg)],[(.pin 0,.port 0 1)]⟩ _ [] (by simp) (by simp)
  · constructor
    · intro n live
      exact List.mem_reverse.mpr live
    · intro w live
      exact .inl (List.mem_reverse.mpr live)
  · change PendingBound _ [] (rootFragment A t).2
    rw [(no_unresolved_iff_closed A t).mpr closed]
    exact fun _ _ h => nomatch h

end S8S10.Compiler

