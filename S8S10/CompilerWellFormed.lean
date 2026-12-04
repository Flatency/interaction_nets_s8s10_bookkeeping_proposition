import S8S10.BuilderPorts
import S8S10.BindTreePorts

namespace S8S10.Compiler

def useSockets (uses : Uses) : List Socket :=
  uses.map fun x => (x.2, .neg)

private theorem split_uses (uses : Uses) :
    (useSockets uses).Perm (negSockets (binderSinks uses) ++ useSockets (outerUses uses)) := by
  induction uses with
  | nil => exact .nil
  | cons head uses ih =>
    obtain ⟨i,u⟩ := head
    cases i with
    | zero => exact ih.cons _
    | succ i =>
      exact (ih.cons (u,.neg)).trans List.perm_middle.symm

/-- Consume the designated port of the allocated cell and expose its other
    ports in the order needed by the compiler's recursion. -/
private theorem attach (h : Partial s ((src,p) :: rest)) (tag : Tag)
    (order : (sockets s.next tag).Perm ((target,p.flip) :: extra)) :
    Partial ((s.cell tag).link src target) (extra ++ rest) := by
  apply Partial.link
  apply (h.cell tag).perm
  exact (order.append_right _).trans
    ((List.perm_middle.cons _).trans (.swap _ _ _))

private theorem bindTree_partial (h : Partial s ((src,.pos) :: (negSockets uses ++ rest))) :
    Partial (bindTree s src uses) rest := by
  apply bindTree_transfer Partial (fun h eq => h.perm eq) _ (fun h => h.link) _ h
  · intro s src rest h
    exact attach (extra := []) h .eraNeg (.refl _)
  · intro s src rest h
    exact attach (extra := [(.port s.next 1,.pos),(.port s.next 2,.pos)]) h .dupNeg (.refl _)

/-- Every open variable leaves precisely its negative use socket. The
    remaining sockets belong to the surrounding translation and are preserved. -/
theorem emit_partial (t : Term) (place : Placement) (path : List Branch)
    (sink : Endpoint) (s : Builder) (rest : List Socket) (start : Partial s ((sink,.neg) :: rest)) :
    let out := emit place path sink s t
    Partial out.1 (useSockets out.2 ++ rest) := by
  induction t generalizing path sink s rest with
  | var i => exact start
  | lam b ih =>
    let s' := (s.cell .lam).link sink (.port s.next 0)
    let body := emit place (path ++ [.body]) (.port s.next 2) s' b
    have fresh : Partial s' ((.port s.next 2,.neg) :: (.port s.next 1,.pos) :: rest) :=
      attach (extra := [(.port s.next 2,.neg),(.port s.next 1,.pos)]) start .lam
        (.cons _ (.swap _ _ _))
    have bodyOK : Partial body.1 (useSockets body.2 ++ (.port s.next 1,.pos) :: rest) := ih _ _ _ _ fresh
    apply bindTree_partial
    apply bodyOK.perm
    exact List.perm_middle.trans (.cons _ (by simpa only [List.append_assoc] using (split_uses body.2).append_right rest))
  | app f a hf ha =>
    let active := place path
    let id := s.next
    let tag : Tag := if active then .app else .lapp
    let positive := Endpoint.port id (if active then 2 else 0)
    let fn := Endpoint.port id (if active then 0 else 2)
    let arg := Endpoint.port id 1
    let s' := (s.cell tag).link sink positive
    let fOut := emit place (path ++ [.fn]) fn s' f
    let aOut := emit place (path ++ [.arg]) arg fOut.1 a
    have order : (sockets id tag).Perm ((positive,Polarity.pos) :: [(fn,.neg),(arg,.neg)]) := by
      dsimp only [tag,positive,fn,arg]
      cases active with
      | false => exact .cons _ (.swap _ _ _)
      | true => exact List.perm_middle (l₁ := ([(.port id 0,.neg),(.port id 1,.neg)] : List Socket)) (l₂ := [])
    have fresh : Partial s' ((fn,.neg) :: (arg,.neg) :: rest) := attach start tag order
    have funOK : Partial fOut.1 (useSockets fOut.2 ++ (arg,.neg) :: rest) := hf _ _ _ _ fresh
    have argOK : Partial aOut.1 (useSockets aOut.2 ++ (useSockets fOut.2 ++ rest)) :=
      ha _ _ _ _ (funOK.perm List.perm_middle)
    change Partial aOut.1 (useSockets (fOut.2 ++ aOut.2) ++ rest)
    simpa only [useSockets,List.map_append,List.append_assoc] using
      argOK.perm (List.perm_append_comm_assoc (useSockets aOut.2) (useSockets fOut.2) rest)

end S8S10.Compiler

namespace S8S10

theorem rootFragment_partial (A : Placement) (t : Term) :
    Compiler.Partial (rootFragment A t).1 (Compiler.useSockets (rootFragment A t).2) := by
  simpa only [List.append_nil] using Compiler.emit_partial t A [] _ _ [] Compiler.root_seed

/-- Arbitrary APP/LAPP placement on a closed term produces a complete polarized
    net with one result pin. This includes the all-LAPP, root-NFRC− translation. -/
theorem compileRoot_wellFormed (A : Placement) (t : Term) (closed : t.Closed) :
    (compileRoot A t).WellFormed nativeSignature [.neg] := by
  have compiled := rootFragment_partial A t
  rw [(no_unresolved_iff_closed A t).2 closed] at compiled
  exact compiled.finish

/-- With a single result pin the compiler has nowhere to connect a free use.
    The two directions apply to the very same executable net checker. -/
theorem compileRoot_wellFormed_iff_closed (A : Placement) (t : Term) :
    (compileRoot A t).WellFormed nativeSignature [.neg] ↔ t.Closed := by
  refine ⟨fun wf => (no_unresolved_iff_closed A t).mp ?_,compileRoot_wellFormed A t⟩
  simpa [Compiler.useSockets] using (rootFragment_partial A t).holes_empty_of_wellFormed wf

end S8S10
