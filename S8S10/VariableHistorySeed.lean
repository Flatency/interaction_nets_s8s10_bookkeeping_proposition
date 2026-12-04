import S8S10.VariableHistorySearch
import S8S10.LampingBindingCursor

namespace S8S10.PortOrigin.VariableHistorySeed

open SourceVariableHistory (History)
open VariableHistorySearch (State Valid)
open Source (Addr binderAt subtermAt)
open Development (Mark)
open Lamping
open LampingProjection (encode)
open VariablePortReference (owner)
open SourceCopyOwner (copiedOwner)

/-- Apply only the actual copying uses reconstructed by the search. The
    original binder is queried exactly once, before this recursion. -/
def transport : History → Addr → Mark
  | .source _, b => ⟨b,[]⟩
  | .copy m h, b => copiedOwner m (transport h b)

theorem transport_eq (t : Term) (h : History) :
    (binderAt t h.variable.origin).map (transport h) = h.binding t := by
  induction h with
  | source => rfl
  | copy m h ih =>
    change (binderAt t h.variable.origin).map _ = (h.binding t).map _
    rw [← ih,Option.map_map]; rfl

def answer (base : Addr → Option Addr) (v : State) (x : Mark) : Option Mark := do
  let h ← (v.histories x).head?
  return transport h (← base x.origin)

private theorem live_of (v : Valid t ps s) (edge : owner s.term x = some b) : VariableCopyBirth.Var s.term x := by
  obtain ⟨p,a,atX,_,lex⟩ := (VariablePortReference.owner_iff v.ran).mp edge
  obtain ⟨body,rest,rfl,atLam,atLeaf⟩ := LexicalSubterm.binder_iff.mp lex
  exact VariableCopyBirth.var_iff.mpr ⟨_,_,atX,(LampingProjection.descend atLam (.body :: rest)).trans atLeaf⟩

theorem answer_eq (ct : t.Closed) (v : Valid t ps s) (same : base x.origin = binderAt t x.origin) :
    answer base s x = owner s.term x := by
  cases list : s.histories x with
  | nil =>
    have no : owner s.term x = none := by
      cases e : owner s.term x with
      | none => rfl
      | some b =>
        obtain ⟨h,mem⟩ := v.exists_hist x (live_of v e)
        rw [list] at mem; cases mem
    simp [answer,list,no]
  | cons h hs =>
    obtain ⟨real,hx⟩ := v.sound x h (list ▸ List.mem_cons_self ..)
    obtain ⟨b,binding,actual⟩ := real.sound ct
    have start := transport_eq t h
    rw [hx,binding] at start
    rw [hx] at actual
    rw [actual]
    simp [answer,list,same,Option.bind_eq_some_iff] at *
    exact start

abbrev Loop (t : Term) (p a : Addr) : Prop :=
  ∃ edges, LampingBindingCursor.LexicalLoop (AG.ActualNet.initial (encode t)).net (.inl ()) p a edges

theorem loop_iff (ct : t.Closed) : Loop t p a ↔ binderAt t p = some a :=
  (LampingBindingCursor.binding_iff (AG.encode_closed_matches (encode t) ((LampingProjection.index_scoped t 0).mpr ct) 0)).symm

/-- No graph representing the intermediate term occurs here. Each binding
    is certified by one literal graph loop of the initial encoding and one
    finite history returned by the search, even when the old lambda was
    outside the copied argument. -/
theorem wire_iff (ct : t.Closed) (v : Valid t ps s) :
    owner s.term x = some b ↔ ∃ h ∈ s.histories x, ∃ a, Loop t x.origin a ∧ transport h a = b := by
  constructor
  · intro edge
    obtain ⟨h,mem⟩ := v.exists_hist _ (live_of v edge)
    obtain ⟨real,hx⟩ := v.sound _ _ mem
    obtain ⟨_,bind,bound⟩ := real.sound ct
    rw [hx,edge] at bound
    cases Option.some.inj bound
    have found := transport_eq t h
    rw [hx,bind] at found
    obtain ⟨a,base,val⟩ := Option.map_eq_some_iff.mp found
    exact ⟨h,mem,a,(loop_iff ct).mpr base,val⟩
  · rintro ⟨h,mem,a,loop,rfl⟩
    obtain ⟨real,hx⟩ := v.sound _ _ mem
    obtain ⟨b,bind,bound⟩ := real.sound ct
    have found := transport_eq t h
    rw [hx,(loop_iff ct).mp loop,Option.map_some,bind] at found
    exact hx ▸ (Option.some.inj found ▸ bound)

/-- One entry per requested original variable, even when many different
    dynamic copies descend from it. Entries require no current port answer. -/
def roots : List Addr → List Addr
  | [] => []
  | p :: ps => (roots ps).insert p

@[simp] theorem mem_roots : p ∈ roots vs ↔ p ∈ vs := by
  induction vs with
  | nil => rfl
  | cons a vs ih => simp [roots,List.mem_insert_iff,ih]

theorem roots_nodup (xs : List Addr) : (roots xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    unfold roots List.insert
    split <;> first | exact ih | simp_all

def entries (t : Term) (needs : List Addr) : List (Addr × Addr) :=
  (roots needs).filterMap fun p => (binderAt t p).map (p,·)

private theorem lookup_filter (f : Addr → Option Addr) {vs : List Addr} (hp : p ∈ vs) :
    (vs.filterMap fun x => (f x).map (x,·)).lookup p = f p := by
  induction vs with
  | nil => cases hp
  | cons a vs ih =>
    by_cases eq : a = p
    · subst a
      cases e : f p with
      | some v => simp [e]
      | none =>
        simp only [List.filterMap_cons,e,Option.map_none]
        by_cases mem : p ∈ vs
        · simpa [e] using ih mem
        · apply List.lookup_eq_none_iff.mpr
          rintro ⟨v,b⟩ inside
          obtain ⟨x,member,h⟩ := List.mem_filterMap.mp inside
          obtain ⟨_,_,pair⟩ := Option.map_eq_some_iff.mp h
          cases pair
          exact bne_iff_ne.mpr (fun eq => mem (eq ▸ member))
    · have tail := ih ((List.mem_cons.mp hp).resolve_left (Ne.symm eq))
      have off : (p == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      cases e : f a <;> simpa [e,List.lookup_cons,off] using tail

theorem lookup_entries (hp : p ∈ needs) : (entries t needs).lookup p = binderAt t p :=
  lookup_filter _ (mem_roots.mpr hp)

theorem entry_loop (ct : t.Closed) (hit : (p,a) ∈ entries t needs) : p ∈ needs ∧ Loop t p a := by
  obtain ⟨x,mem,entry⟩ := List.mem_filterMap.mp hit
  obtain ⟨_,found,pair⟩ := Option.map_eq_some_iff.mp entry
  cases pair
  exact ⟨mem_roots.mp mem,(loop_iff ct).mpr found⟩

/-- The certificate concerns only original-variable addresses in the
    query. It is constructed for every closed term without any replay or
    normalisation precondition. -/
def Certifies (t : Term) (needs : List Addr) (env : List (Addr × Addr)) : Prop :=
  ∀ p ∈ needs, ∀ a, env.lookup p = some a ↔ Loop t p a

theorem certify (ct : t.Closed) (needs : List Addr) : Certifies t needs (entries t needs) :=
  fun _ hp _ => (lookup_entries hp ▸ (loop_iff ct).symm)

theorem certified_answer (ct : t.Closed) (v : Valid t ps s) (cert : Certifies t needs env) (hp : x.origin ∈ needs) :
    answer (fun p => env.lookup p) s x = owner s.term x := by
  apply answer_eq ct v
  apply Option.ext
  intro a
  exact (cert _ hp a).trans (loop_iff ct)

end S8S10.PortOrigin.VariableHistorySeed
