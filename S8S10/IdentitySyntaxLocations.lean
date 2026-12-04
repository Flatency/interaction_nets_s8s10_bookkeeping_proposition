import S8S10.ReadbackSockets
import S8S10.CompilerSyntaxRead
import S8S10.GroupedRequestMachine

namespace S8S10.PortOrigin.IdentitySyntaxLocations

open Compiler (SyntaxAt)
open FanNativeWires (Regular)
open Source (Addr)

def IsSyntax (a : Tag) : Prop := a = .lam ∨ a = .app ∨ a = .lapp

def location (entry : Endpoint → Endpoint) : Location → Location
  | .variable sink => .variable (entry sink)
  | .lambda n => .lambda (n+2)
  | .application n => .application (n+2)

theorem lookup_of_mem {ns : List (Nat × Tag)} (unique : (ns.map Prod.fst).Nodup)
    (node : (n,t) ∈ ns) : ns.lookup n = some t := by
  induction ns with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨i,a⟩ := x
    rcases List.mem_cons.mp node with eq | h
    · cases eq; simp
    · obtain ⟨absent,rest⟩ := List.nodup_cons.mp unique
      have ne : n ≠ i := fun eq => absent (eq ▸ List.mem_map_of_mem (a := (n,t)) (f := Prod.fst) h)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,ih rest h]

/-- Transport every syntax location, keeping both the order of occurrences
    and the physical sink of each variable. The root sink may map separately
    from the auxiliary ports of resident syntax cells. -/
theorem locations (small : Regular g) (large : Regular h) (syn : SyntaxAt g env sink t)
    (nodes : ∀ {n a}, (n,a) ∈ g.nodes → IsSyntax a → (n+2,a) ∈ h.nodes)
    (ports : ∀ {n a}, (n,a) ∈ g.nodes → IsSyntax a → ∀ k, entry (.port n k) = .port (n+2) k)
    (wire : ∀ {n a k e}, (n,a) ∈ g.nodes → IsSyntax a → g.HasWire e (.port n k) →
      h.HasWire (entry e) (.port (n+2) k)) (path : Addr) :
    syntaxLocations h (.arg :: path) (entry sink) t =
      (syntaxLocations g path sink t).map (fun (l,p) => (location entry l,.arg :: p)) := by
  have view {n a k e} (resident : (n,a) ∈ g.nodes) (kind : IsSyntax a) (link : g.HasWire e (.port n k)) :=
    And.intro (ReadbackSockets.mate_of_wire small link) (And.intro
      (ReadbackSockets.mate_of_wire large (wire resident kind link)) (And.intro
      (lookup_of_mem small.nodes resident) (lookup_of_mem large.nodes (nodes resident kind))))
  induction syn generalizing path with
  | var => rfl
  | lam tag edge _ ih =>
    have kind : IsSyntax .lam := .inl rfl
    obtain ⟨w,v,a,b⟩ := view tag kind edge
    simp only [syntaxLocations,w,v,a,b,beq_self_eq_true,if_true,List.map_cons,location]
    simpa only [ports tag kind] using congrArg (List.cons (_, _)) (ih (path ++ [.body]))
  | app tag edge _ _ hf ha =>
    have kind : IsSyntax .app := .inr (.inl rfl)
    obtain ⟨w,v,a,b⟩ := view tag kind edge
    have fn := hf (path ++ [.fn])
    have arg := ha (path ++ [.arg])
    simp only [ports tag kind] at fn arg
    simp [syntaxLocations,w,v,a,b,location,List.map_append] <;> rw [fn,arg] <;> rfl
  | lapp tag edge _ _ hf ha =>
    have kind : IsSyntax .lapp := .inr (.inr rfl)
    obtain ⟨w,v,a,b⟩ := view tag kind edge
    have fn := hf (path ++ [.fn])
    have arg := ha (path ++ [.arg])
    simp only [ports tag kind] at fn arg
    simp [syntaxLocations,w,v,a,b,location,List.map_append] <;> rw [fn,arg] <;> rfl

private def keep (data : Nat → Tag → Option α) (ns : List (Nat × Tag)) :=
  ns.filterMap fun (i,a) => (data i a).map (i,·)

private theorem kept_id {ns : List (Nat × Tag)} (mem : (i,x) ∈ keep data ns) : i ∈ ns.map Prod.fst := by
  obtain ⟨⟨j,a⟩,orig,found⟩ := List.mem_filterMap.mp mem
  cases dec : data j a with
  | none => simp [dec] at found
  | some q =>
    obtain ⟨rfl,_⟩ : j = i ∧ q = x := by simpa [dec] using found
    exact List.mem_map_of_mem orig

private theorem lookup_kept (data : Nat → Tag → Option α) {ns : List (Nat × Tag)}
    (ids : (ns.map Prod.fst).Nodup) (mem : (n,a) ∈ ns) : (keep data ns).lookup n = data n a := by
  induction ns with
  | nil => contradiction
  | cons head ns ih =>
    obtain ⟨j,b⟩ := head
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp ids
    rcases List.mem_cons.mp mem with eq | old
    · cases eq
      have empty : (keep data ns).lookup n = none := by
        apply List.lookup_eq_none_iff.mpr
        rintro ⟨k,x⟩ inside
        have ne : n ≠ k := fun e => fresh (e ▸ kept_id inside)
        simpa using ne
      cases val : data n a <;> simp [keep,val,keep] at empty ⊢ <;> assumption
    · have ne : n ≠ j := fun e => fresh (e ▸ List.mem_map_of_mem (a := (n,a)) (f := Prod.fst) old)
      have prior := ih rest old
      cases val : data j b <;> simpa [keep,val,List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using prior

def syntaxKey (n : Nat) : Tag → Option Location
  | .lam => some (.lambda n)
  | .app | .lapp => some (.application n)
  | _ => none

/-- The non-fork input record uses only the syntax lookup at a resident
    node; other administrative tags receive no record. -/
theorem seed_nonfork (ct : t.Closed) (mem : (n,a) ∈ (compileRoot A t).nodes) (non : a ≠ .dupNeg) :
    GroupedRequestMachine.seed A t n a = do
      let loc ← syntaxKey n a
      let path ← (syntaxLocations (compileRoot A t) [] (.port 0 0) t).lookup loc
      return GroupedRequestOrigins.Label.syntax (.source path) := by
  have ids := (Regular.of_wellFormed (compileRoot_wellFormed A t ct)).nodes
  simp only [GroupedRequestMachine.seed,non,if_false,Lineage.inputLabels]
  have lookup (data : Nat × Tag → Option Lineage.Label) :
      ((compileRoot A t).nodes.filterMap fun x => (data x).map (x.1,·)).lookup n = data (n,a) :=
    lookup_kept (fun j b => data (j,b)) ids mem
  dsimp only [LocalRequestImplementation.input]
  rw [lookup]
  have syntax_record (row : Option Addr) :
      (do let .syntax m ← row.map (fun p => Lineage.Label.syntax ⟨p,[]⟩) | none
          return GroupedRequestOrigins.Label.syntax (.source m.origin)) =
      (do let p ← row
          return GroupedRequestOrigins.Label.syntax (.source p)) := by cases row <;> rfl
  cases a <;> first | rfl | exact (non rfl).elim | exact syntax_record _


/-- Only the lambda or application ID can match a syntax key, regardless
    of how the transport maps variable sinks. -/
theorem key_lookup {entry : Endpoint → Endpoint} (ls : List (Location × Addr)) (n : Nat) :
    let big := ls.map (fun (l,p) => (location entry l,Branch.arg::p))
    big.lookup (.lambda (n+2)) = (ls.lookup (.lambda n)).map (Branch.arg :: ·) ∧
    big.lookup (.application (n+2)) = (ls.lookup (.application n)).map (Branch.arg :: ·) := by
  induction ls with
  | nil => exact ⟨rfl,rfl⟩
  | cons row tail ih =>
    obtain ⟨head,p⟩ := row
    obtain ⟨lam,app⟩ := ih
    cases head with
    | «variable» sink =>
      simpa only [List.map_cons,List.lookup_cons,location] using And.intro lam app
    | lambda id =>
      by_cases eq : n = id
      · subst id
        simpa [List.lookup_cons,location] using app
      · have one : Location.lambda n ≠ .lambda id := fun h => eq (Location.lambda.inj h)
        have two : Location.lambda (n+2) ≠ .lambda (id+2) := fun h => eq (Nat.add_right_cancel (Location.lambda.inj h))
        simpa [List.lookup_cons,location,beq_eq_false_iff_ne.mpr one,beq_eq_false_iff_ne.mpr two] using And.intro lam app
    | application id =>
      by_cases eq : n = id
      · subst id
        simpa [List.lookup_cons,location] using lam
      · have one : Location.application n ≠ .application id := fun h => eq (Location.application.inj h)
        have two : Location.application (n+2) ≠ .application (id+2) := fun h => eq (Nat.add_right_cancel (Location.application.inj h))
        simpa [List.lookup_cons,location,beq_eq_false_iff_ne.mpr one,beq_eq_false_iff_ne.mpr two] using And.intro lam app

end S8S10.PortOrigin.IdentitySyntaxLocations
