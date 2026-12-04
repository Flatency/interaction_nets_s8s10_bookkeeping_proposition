import S8S10.AmbientCopySpec
import S8S10.FrontCopyAddressReplay

namespace S8S10.PortOrigin.AmbientAddressRead

open Source (Addr)
open GroupedRequestMachine (Node erase eraseTag)
open GroupedRequestOrigins (History Request Label)
open FrontCopyAddressMap (node history request)
open AmbientCopyRead (hasEdge relative fromEnclosing enclosing pop)
open GroupedStackOrder (Key)

variable {f : Addr → Addr}

private theorem eq_test [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {m : α → β}
    (inj : Function.Injective m) (x y) : (m x == m y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,inj.eq_iff]

private theorem sites (inj : Function.Injective f) : Function.Injective (List.map f) := by
  intro x
  induction x with
  | nil => intro y h; cases y <;> simp_all
  | cons a l ih =>
    intro y h
    cases y with
    | nil => contradiction
    | cons b r => obtain ⟨x,y⟩ := List.cons.inj h; rw [inj x,ih y]

private theorem edge (inj : Function.Injective f) (h : History) (u : List Addr) (obj : History) :
    hasEdge (history f h) (u.map f) (history f obj) = hasEdge h u obj := by
  induction obj with
  | source => rfl
  | copy p s o _ ih =>
    simp only [history,hasEdge,eq_test (FrontCopyAddressMap.history_inj inj),eq_test (sites inj),ih]

private theorem relative_eq (inj : Function.Injective f) (env : List History) (h : History) :
    relative (env.map (history f)) (history f h) = history f (relative env h) := by
  induction h with
  | source => rfl
  | copy owner uses obj _ ih =>
    simp only [history,relative,List.any_map,Function.comp_def,edge inj]
    split <;> first | exact ih | rfl

private theorem contains_eq (inj : Function.Injective f) (xs : List Addr) (a : Addr) :
    (xs.map f).contains (f a) = xs.contains a := by
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_map,inj.eq_iff]

private theorem select_edge (inj : Function.Injective f) (q : Request) (h : History) :
    fromEnclosing (request f q) (history f h) = fromEnclosing q h := by
  induction h with
  | source => rfl
  | copy owner uses obj _ ih =>
    simp only [history,fromEnclosing,request,eq_test (FrontCopyAddressMap.history_inj inj),
      List.isEmpty_map,List.all_map,Function.comp_def,contains_eq inj]
    dsimp only [request] at ih
    rw [ih]

private def key (f : Addr → Addr) (k : Key) : Key := (history f k.1,f k.2)
private def pull (f : Addr → Addr) (s : FanContext.Context Key) : FanContext.Context Key := fun k => s (key f k)

private theorem key_inj (inj : Function.Injective f) : Function.Injective (key f) := by
  rintro ⟨x,c⟩ ⟨y,d⟩ eq
  obtain ⟨h,a⟩ := Prod.mk.inj eq
  exact Prod.ext (FrontCopyAddressMap.history_inj inj h) (inj a)

private theorem pushed (inj : Function.Injective f) (k : Key) (b : Bool) (s : FanContext.Context Key) :
    pull f (FanContext.push (key f k) b s) = FanContext.push k b (pull f s) := by
  funext j
  simp only [pull,FanContext.push,(key_inj inj).eq_iff]

private theorem popped (inj : Function.Injective f) (q : Request) (env : List History) (st : FanContext.Context Key) :
    (pop (request f q) (env.map (history f)) st).map (fun (b,s) => (b,pull f s)) = pop q env (pull f st) := by
  have rel := relative_eq inj env q.owner
  have found : (env.map (history f)).findSome? (fromEnclosing (request f q)) = env.findSome? (fromEnclosing q) := by
    simp only [List.findSome?_map,Function.comp_def,select_edge inj]
  let k : Key := (relative env q.owner,q.cut)
  have renamed : (relative (env.map (history f)) (request f q).owner,(request f q).cut) = key f k :=
    congrArg (fun x => (x,f q.cut)) rel
  simp only [pop,renamed,found]
  change _ = (match st (key f k) with
    | bit :: rest => some (bit,fun j => if j = k then rest else pull f st j)
    | [] => (env.findSome? (fromEnclosing q)).map (fun bit => (bit,pull f st)))
  cases st (key f k) with
  | nil => cases env.findSome? (fromEnclosing q) <;> rfl
  | cons b xs =>
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
    funext j
    simp only [pull,(key_inj inj).eq_iff]

private theorem erase_eq (g : Net Node) : erase (g.mapLabels (node f)) = erase g := by
  have same (x : Node) : eraseTag (node f x) = eraseTag x := by cases x with
    | core => rfl
    | manager _ m => exact nomatch m
  simp [erase,Net.mapLabels,List.map_map,Function.comp_def,same]

private theorem lookup_eq (ns : List (Nat × Node)) (i : Nat) :
    (ns.map (fun x => (x.1,node f x.2))).lookup i = (ns.lookup i).map (node f) := by
  induction ns with
  | nil => rfl
  | cons x ns ih =>
    obtain ⟨j,y⟩ := x
    by_cases eq : i = j
    · simp [eq]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ih]

private theorem record_eq (g : Net Node) (i : Nat) :
    AmbientCopyRead.record (g.mapLabels (node f)) i = FrontCopyAddressMap.record f (AmbientCopyRead.record g i) := by
  unfold AmbientCopyRead.record
  simp only [Net.mapLabels,lookup_eq]
  cases g.nodes.lookup i with
  | none => rfl
  | some a => cases a with
    | core => rfl
    | manager _ m => exact nomatch m

private theorem enclosing_eq (g : Net Node) (env : List Nat) :
    enclosing (g.mapLabels (node f)) env = (enclosing g env).map (history f) := by
  induction env with
  | nil => rfl
  | cons i ns ih =>
    simp only [enclosing,List.filterMap_cons,record_eq] at ih ⊢
    cases AmbientCopyRead.record g i with
    | none => exact ih
    | some l => cases l <;> first | exact ih | exact congrArg (List.cons _) ih

/-- An arbitrary stack on renamed keys restricts to a stack on the original
    keys. Entries outside the image never affect a traversal. -/
private theorem read_eq (inj : Function.Injective f) (g : Net Node) (k env st sink) :
    AmbientCopyRead.read (g.mapLabels (node f)) k env st sink = AmbientCopyRead.read g k env (pull f st) sink := by
  induction k generalizing env st sink with
  | zero => rfl
  | succ k ih =>
    simp only [AmbientCopyRead.read,erase_eq]
    cases Readback.view (erase g) sink with
    | binder => rfl
    | abstraction => simp only [ih]
    | application => simp only [ih]
    | follow out =>
      cases out with
      | pin => rfl
      | port n s => cases s with
        | succ => rfl
        | zero =>
          simp only [record_eq,FrontCopyAddressMap.requested,enclosing_eq]
          cases (AmbientCopyRead.record g n).bind Label.request with
          | none => rfl
          | some q =>
            simp only [Option.map_some,Option.bind_some,Option.bind_eq_bind,ih]
            simp only [request,relative_eq inj]
            exact congrArg (fun s => AmbientCopyRead.read g k env s (.port n 0)) (pushed inj (relative (enclosing g env) q.owner,q.cut) (GroupedStackOrder.branch (erase g) sink) st)
    | stuck =>
      cases Readback.mate (erase g) sink with
      | none => rfl
      | some p => cases p with
        | pin => rfl
        | port n s => cases s with
          | succ => rfl
          | zero =>
            by_cases tag : Readback.label (erase g) n = some .dupPos
            · simp only [tag,beq_self_eq_true,guard,if_true,Option.bind_eq_bind,
                record_eq,FrontCopyAddressMap.requested,enclosing_eq]
              cases (AmbientCopyRead.record g n).bind Label.request with
              | none => rfl
              | some q =>
                have popEq := popped inj q (enclosing g env) st
                cases next : pop (request f q) ((enclosing g env).map (history f)) st with
                | none => simp [next] at popEq; simp [next,←popEq]
                | some b => simp [next] at popEq; simp [next,←popEq,ih]
            · simp [tag,guard,failure]

theorem atFuel (inj : Function.Injective f) (g : Graph Node) (k : Nat) :
    AmbientCopyObservation.atFuel (FrontCopyAddressReplay.image f g) k = AmbientCopyObservation.atFuel g k := by
  induction g using Quot.ind with
  | _ raw =>
    change (if (((raw.mapLabels (node f)).nodes).map Prod.fst).Nodup then _ else none) =
      (if (raw.nodes.map Prod.fst).Nodup then _ else none)
    have ids : ((raw.mapLabels (node f)).nodes.map Prod.fst) = raw.nodes.map Prod.fst := by
      simp [Net.mapLabels,List.map_map,Function.comp_def]
    rw [ids]
    split <;> first | exact read_eq inj raw k [] (fun _ => []) (.pin 0) | rfl

theorem physical (inj : Function.Injective f) (g : Graph Node) (v : Term) :
    AmbientCopySpec.physical (FrontCopyAddressReplay.image f g) v ↔ AmbientCopySpec.physical g v := by
  have bare : Graph.mapLabels eraseTag (FrontCopyAddressReplay.image f g) = Graph.mapLabels eraseTag g := by
    induction g using Quot.ind with
    | _ raw => exact congrArg graphOf (erase_eq raw)
  simp only [AmbientCopySpec.physical,bare,RetainedRoot.atRoot,AmbientCopyObservation.observation,atFuel inj]

end S8S10.PortOrigin.AmbientAddressRead
