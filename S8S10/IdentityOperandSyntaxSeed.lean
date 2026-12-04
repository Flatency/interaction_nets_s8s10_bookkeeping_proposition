import S8S10.IdentityOperandReduction
import S8S10.IdentitySyntaxLocations
import S8S10.FrontCopyAddressMap

namespace S8S10.PortOrigin.IdentityOperandSyntaxSeed

open IdentityOperandReduction (operandPlacement program fragment rootBuilder header entry)
open IdentitySyntaxLocations (location IsSyntax)
open Compiler.IdentityOperandEmission (mapNode mapWire)

abbrev small (A : Placement) (t : Term) := compileRoot (operandPlacement A) t
abbrev large (A : Placement) (t : Term) := compileRoot A (program t)

theorem root (A : Placement) (t : Term) : (0,Tag.nfrcNeg) ∈ (small A t).nodes := by
  have ⟨_,ns,_,_,_,sn,_⟩ := fragment A t
  have eq : (small A t).nodes = (ns ++ rootBuilder.nodes).reverse := congrArg List.reverse sn
  simp [eq,rootBuilder]

theorem shifted (res : (n,a) ∈ (small A t).nodes) (pos : 0 < n) : (n+2,a) ∈ (large A t).nodes := by
  obtain ⟨_,ns,_,_,_,sn,bn,_⟩ := fragment A t
  have eq : (small A t).nodes = (ns ++ rootBuilder.nodes).reverse := congrArg List.reverse sn
  have eq' : (large A t).nodes = (ns.map (mapNode (·+2)) ++ (header (A [])).nodes).reverse := congrArg List.reverse bn
  rw [eq,List.mem_reverse,List.mem_append] at res
  rw [eq',List.mem_reverse,List.mem_append]
  exact Or.inl (List.mem_map.mpr ⟨(n,a),res.resolve_right (by simp [rootBuilder,Nat.ne_of_gt pos]),rfl⟩)

private theorem link (positive : 0 < n) (wire : (small A t).HasWire e (.port n k)) :
    (large A t).HasWire (entry e) (.port (n+2) k) := by
  obtain ⟨_,_,ws,_,_,_,_,sw,bw,_⟩ := fragment A t
  have little : (small A t).wires = (ws ++ rootBuilder.wires).reverse := congrArg List.reverse sw
  have big : (large A t).wires = (ws.map (mapWire entry) ++ (header (A [])).wires).reverse := congrArg List.reverse bw
  have send {v w} (h : (v,w) ∈ ws) : (entry v,entry w) ∈ (large A t).wires := by
    rw [big,List.mem_reverse,List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨(v,w),h,rfl⟩)
  rw [← IdentityOperandReduction.entry_port n k positive]
  unfold Net.HasWire at wire
  simp only [little,List.mem_reverse,List.mem_append] at wire
  rcases wire with (h | bad) | (h | bad)
  · exact Or.inl (send h)
  · simp [rootBuilder,Nat.ne_of_gt positive] at bad
  · exact Or.inr (send h)
  · simp [rootBuilder] at bad

theorem locations (ct : t.Closed) (A : Placement) :
    syntaxLocations (large A t) [.arg] (.port 1 1) t =
      (syntaxLocations (small A t) [] (.port 0 0) t).map
        (fun (l,p) => (location entry l,Branch.arg :: p)) := by
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed (operandPlacement A) t ct)
  have reg' := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed A (program t)
    (IdentityNormalDriver.source_closed ct))
  have pos {n a} (res : (n,a) ∈ (small A t).nodes) (syn : IsSyntax a) : 0 < n := by
    cases n with
    | zero =>
      rw [reg.tag_eq res (root A t)] at syn
      rcases syn with h | h | h <;> cases h
    | succ n => omega
  exact IdentitySyntaxLocations.locations reg reg' (Compiler.compileRoot_syntax (operandPlacement A) t ct)
    (fun res syn => shifted res (pos res syn)) (fun res syn k => IdentityOperandReduction.entry_port _ k (pos res syn))
    (fun res syn h => link (pos res syn) h) []

private def outer : List (Location × Source.Addr) :=
  [(.application 1,[]),(.lambda 2,[.fn]),(.variable (.port 2 2),[.fn,.body])]

theorem all_locations (ct : t.Closed) (A : Placement) :
    syntaxLocations (large A t) [] (.port 0 0) (program t) = outer ++
      (syntaxLocations (small A t) [] (.port 0 0) t).map
        (fun (l,p) => (location entry l,Branch.arg :: p)) := by
  have head := IdentityOperandReduction.compiled_head A t
  have reg := FanNativeWires.Regular.of_wellFormed (compileRoot_wellFormed A (program t)
    (IdentityNormalDriver.source_closed ct))
  have result := ReadbackSockets.mate_of_wire reg head.outer
  have fn := ReadbackSockets.mate_of_wire reg head.inner
  have app := IdentitySyntaxLocations.lookup_of_mem reg.nodes head.application
  have lam := IdentitySyntaxLocations.lookup_of_mem reg.nodes head.fn
  rw [←locations ct A]
  cases q : A [] <;> simp [q] at result fn app <;>
    simp [syntaxLocations,result,fn,app,lam,ReferenceExamples.idTerm,outer]


theorem nonfork (ct : t.Closed) (A : Placement) (pos : 0 < n)
    (res : (n,a) ∈ (small A t).nodes) (non : a ≠ .dupNeg) :
    GroupedRequestMachine.seed A (program t) (n+2) a =
      FrontCopyAddressMap.record (Branch.arg :: ·) (GroupedRequestMachine.seed (operandPlacement A) t n a) := by
  rw [IdentitySyntaxLocations.seed_nonfork (t := program t) (IdentityNormalDriver.source_closed ct) (shifted res pos) non,
    IdentitySyntaxLocations.seed_nonfork ct res non,all_locations ct A]
  let ls := syntaxLocations (small A t) [] (.port 0 0) t
  have keys := IdentitySyntaxLocations.key_lookup (entry := entry) ls n
  let big := ls.map (fun (l,p) => (location entry l,Branch.arg :: p))
  have lambda_ne : (Location.lambda (n+2) == .lambda 2) = false :=
    beq_eq_false_iff_ne.mpr (fun h => by have := Location.lambda.inj h; omega)
  have app_ne : (Location.application (n+2) == .application 1) = false :=
    beq_eq_false_iff_ne.mpr (fun h => by have := Location.application.inj h; omega)
  have lam : (outer ++ big).lookup (.lambda (n+2)) = (ls.lookup (.lambda n)).map (Branch.arg :: ·) := by
    simpa [outer,List.lookup_cons,lambda_ne] using keys.1
  have app : (outer ++ big).lookup (.application (n+2)) = (ls.lookup (.application n)).map (Branch.arg :: ·) := by
    simpa [outer,List.lookup_cons,app_ne] using keys.2
  have lift (x : Option Source.Addr) :
      (do let path ← x.map (Branch.arg :: ·); return GroupedRequestOrigins.Label.syntax (.source path)) =
      FrontCopyAddressMap.record (Branch.arg :: ·) (do let path ← x; return GroupedRequestOrigins.Label.syntax (.source path)) := by
    cases x <;> rfl
  cases a <;> first | rfl | exact (non rfl).elim | skip
  all_goals
    simp only [IdentitySyntaxLocations.syntaxKey,Option.bind_eq_bind,Option.bind_some]
    first | rw [lam]; exact lift _ | rw [app]; exact lift _

end S8S10.PortOrigin.IdentityOperandSyntaxSeed
