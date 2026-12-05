import S8S10.NativeBetaBodySubstitution
import S8S10.AffineBeta

namespace S8S10.PortOrigin.NativeBetaSupportInference
open DemandTransparentRead (readAt view ReadsAt)
open NativeBetaBodySubstitution
open NativeResidualBetaNonDirect (ReadSafe)

/-- Successful finite reads of the same old socket have the same syntax
size, even when their lexical environments and fuel are different. -/
theorem same_size (left : readAt g k env e = some t) (right : readAt g l other e = some s) :
    t.treeSize = s.treeSize := by
  induction k generalizing l env e t s other with
  | zero => contradiction
  | succ k ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      cases layer : view g e <;> simp only [readAt,layer] at left right
      case stuck => contradiction
      case binder =>
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp right
        rfl
      case abstraction =>
        obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨_,b,rfl⟩ := Option.map_eq_some_iff.mp right
        exact congrArg (· + 1) (ih a b)
      case application =>
        obtain ⟨_,f,rest⟩ := Option.bind_eq_some_iff.mp left
        obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp rest
        obtain ⟨_,f',rest⟩ := Option.bind_eq_some_iff.mp right
        obtain ⟨_,a',rfl⟩ := Option.map_eq_some_iff.mp rest
        simp only [Term.treeSize,ih f f',ih a a']
      case follow => exact ih left right

theorem read_seen (hit : readAt g (k+1) env e = some t) :
    ∃ n s tag, Readback.mate g e = some (.port n s) ∧ Readback.label g n = some tag := by
  have used : view g e ≠ .stuck := by intro eq; simp [readAt,eq] at hit
  cases mate : Readback.mate g e with
  | none => exact (used (by simp [view,Readback.view,mate])).elim
  | some ep => cases ep with
    | pin => exact (used (by simp [view,Readback.view,mate])).elim
    | port n s =>
      cases label : Readback.label g n with
      | some tag => exact ⟨n,s,tag,rfl,label⟩
      | none => exact (used (by rcases s with _|_|_|s <;> simp only [view,Readback.view,mate,label] <;> rfl)).elim

/-- Mate/label existence is supplied by successful reading, not history. -/
theorem headKept_iff (hit : readAt g (k+1) env e = some t) :
    headKept g i j e = true ↔
      ∀ n s, Readback.mate g e = some (.port n s) → n ≠ i ∧ n ≠ j := by
  obtain ⟨m,q,tag,mate,label⟩ := read_seen hit
  simp only [headKept,mate,label,Bool.and_eq_true, bne_iff_ne]
  constructor
  · intro away n s eq
    obtain ⟨rfl,rfl⟩ := Endpoint.port.inj (Option.some.inj eq)
    exact away
  · intro all
    exact all m q rfl

private theorem head_data (h : headKept g i j e = true) :
    ∃ n s tag, Readback.mate g e = some (.port n s) ∧ Readback.label g n = some tag ∧ n ≠ i ∧ n ≠ j := by
  unfold headKept at h
  split at h <;> try contradiction
  rename_i n s mate
  split at h <;> try contradiction
  rename_i tag label
  exact ⟨n,s,tag,mate,label,by simpa using h⟩

/-- Once the consulted node is retained, every recursive entry produced by
its view automatically survives. The explicit child guards are redundant. -/
theorem children_away (h : headKept g i j e = true) :
    match view g e with
    | .abstraction n => (Endpoint.port n 2).away i j
    | .application f a => f.away i j ∧ a.away i j
    | .follow q => q.away i j
    | _ => True := by
  obtain ⟨n,s,tag,mate,label,away⟩ := head_data h
  cases tag <;> rcases s with _|_|_|s <;>
    simp only [view,Readback.view,mate,label] <;>
    first | exact ⟨away,away⟩ | exact away | trivial

theorem active_view (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app) : view g (.port j 0) = .abstraction i := by
  simp only [view,Readback.view,
    ReadbackSockets.mate_of_wire (.of_wellFormed wf) live.2.2.2.2.2.symm,
    ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.1]
  rfl

/-- The old body cannot contain its own lambda or enclosing APP: either
would make that same body a proper subtree of itself. Binder i is allowed. -/
theorem body_head (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (limit : ∀ k env v, readAt g k env (.port i 2) = some v → budget ≤ v.treeSize)
    (hit : readAt g fuel env e = some t) (small : t.treeSize ≤ budget) :
    headKept g i j e = true ∨ view g e = .binder i := by
  cases fuel with
  | zero => contradiction
  | succ k =>
    obtain ⟨n,s,tag,mate,label⟩ := read_seen hit
    by_cases ni : n = i
    · subst n
      have lam := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.1
      rw [lam] at label
      cases label
      rcases s with _|_|s
      · have layer : view g e = .abstraction i := by simp only [view,Readback.view,mate,lam]; rfl
        simp only [readAt,layer] at hit
        obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
        have bound := limit _ _ _ read
        change b.treeSize+1 ≤ budget at small
        omega
      · exact .inr (by simp only [view,Readback.view,mate,lam]; rfl)
      · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,lam]; rfl
        simp [readAt,layer] at hit
    · by_cases nj : n = j
      · subst n
        have app := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.2.1
        rw [app] at label
        cases label
        rcases s with _|_|_|s
        · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,app]; rfl
          simp [readAt,layer] at hit
        · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,app]; rfl
          simp [readAt,layer] at hit
        · have layer : view g e = .application (.port j 0) (.port j 1) := by simp only [view,Readback.view,mate,app]; rfl
          simp only [readAt,layer] at hit
          obtain ⟨f,fn,rest⟩ := Option.bind_eq_some_iff.mp hit
          obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp rest
          cases k with
          | zero => contradiction
          | succ k =>
            simp only [readAt,active_view wf live] at fn
            obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp fn
            have bound := limit _ _ _ read
            change (b.treeSize+1)+a.treeSize+1 ≤ budget at small
            omega
        · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,app]; rfl
          simp [readAt,layer] at hit
      · exact .inl (by simp [headKept,mate,label,ni,nj])

private theorem argument_head (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (limit : ∀ k env v, readAt g k env (.port j 1) = some v → budget ≤ v.treeSize)
    (hit : readAt g fuel env e = some t) (small : t.treeSize ≤ budget)
    (fresh : i ∉ env) (entry : e ≠ .port j 0) : headKept g i j e = true := by
  cases fuel with
  | zero => contradiction
  | succ k =>
    obtain ⟨n,s,tag,mate,label⟩ := read_seen hit
    by_cases ni : n = i
    · subst n
      have lam := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.1
      rw [lam] at label
      cases label
      rcases s with _|_|s
      · exact (entry (unique_mate (ContractWirePath.ends_unique wf) (PassiveReadNormal.mate_wire mate).symm live.2.2.2.2.2)).elim
      · have layer : view g e = .binder i := by simp only [view,Readback.view,mate,lam]; rfl
        simp only [readAt,layer] at hit
        obtain ⟨idx,index,_⟩ := Option.map_eq_some_iff.mp hit
        have old : env.idxOf? i = some idx.val := by rw [List.idxOf?_eq_map_finIdxOf?_val,index]; rfl
        exact (fresh (List.isSome_idxOf?.mp (by simp [old]))).elim
      · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,lam]; rfl
        simp [readAt,layer] at hit
    · by_cases nj : n = j
      · subst n
        have app := ReadbackSockets.label_of_mem (.of_wellFormed wf) live.2.2.1
        rw [app] at label
        cases label
        rcases s with _|_|_|s
        · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,app]; rfl
          simp [readAt,layer] at hit
        · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,app]; rfl
          simp [readAt,layer] at hit
        · have layer : view g e = .application (.port j 0) (.port j 1) := by simp only [view,Readback.view,mate,app]; rfl
          simp only [readAt,layer] at hit
          obtain ⟨f,_,rest⟩ := Option.bind_eq_some_iff.mp hit
          obtain ⟨a,read,rfl⟩ := Option.map_eq_some_iff.mp rest
          have bound := limit _ _ _ read
          change f.treeSize+a.treeSize+1 ≤ budget at small
          omega
        · have layer : view g e = .stuck := by simp only [view,Readback.view,mate,app]; rfl
          simp [readAt,layer] at hit
      · simp [headKept,mate,label,ni,nj]

private theorem away_entry {e : Endpoint} (away : e.away i j) : e ≠ .port j 0 := by
  rintro rfl
  exact away.2 rfl

private theorem safe_bounded (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (limit : ∀ k env v, readAt g k env (.port j 1) = some v → budget ≤ v.treeSize)
    (hit : readAt g fuel env e = some t) (small : t.treeSize ≤ budget)
    (fresh : i ∉ env) (entry : e ≠ .port j 0) : ReadSafe g i j fuel e := by
  induction fuel generalizing env e t with
  | zero => contradiction
  | succ k ih =>
    have kept := argument_head wf live limit hit small fresh entry
    refine ⟨(headKept_iff hit).mp kept,?_⟩
    have away := children_away kept
    cases layer : view g e <;> simp only [layer] at away ⊢ <;> simp only [readAt,layer] at hit
    case abstraction n =>
      obtain ⟨b,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      have no : i ∉ n :: env := by simp only [List.mem_cons,not_or]; exact ⟨Ne.symm away.1,fresh⟩
      change b.treeSize+1 ≤ budget at small
      exact ⟨away,ih read (by omega) no (away_entry away)⟩
    case application f a =>
      obtain ⟨fn,left,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg,right,rfl⟩ := Option.map_eq_some_iff.mp rest
      change fn.treeSize+arg.treeSize+1 ≤ budget at small
      exact ⟨⟨away.1,ih left (by omega) fresh (away_entry away.1)⟩,
        ⟨away.2,ih right (by omega) fresh (away_entry away.2)⟩⟩
    case follow q => exact ⟨away,ih hit small fresh (away_entry away)⟩

/-- Argument safety follows from its finite successful old read whenever
its lexical stack does not bind the lambda being deleted. No identity-body
hypothesis is used; this covers arbitrary active beta bodies. -/
theorem argument_safe (wf : g.WellFormed nativeSignature bd)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (hit : readAt g fuel env (.port j 1) = some a) (fresh : i ∉ env) :
    ReadSafe g i j fuel (.port j 1) :=
  safe_bounded (budget := a.treeSize) wf live
    (fun _ _ _ read => Nat.le_of_eq (same_size hit read)) hit (Nat.le_refl _) fresh (by simp)

end S8S10.PortOrigin.NativeBetaSupportInference
