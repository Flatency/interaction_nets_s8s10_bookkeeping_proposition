import S8S10.FrontCopyMachine

namespace S8S10.PortOrigin.FrontCopyAddressMap

open Source (Addr)
open GroupedRequestOrigins (History Request Label)
open GroupedRequestMachine (Record Node decorate)

variable (f : Addr → Addr)

def history : History → History
  | .source a => .source (f a)
  | .copy parent sites obj => .copy (history parent) (sites.map f) (history obj)

def request (q : Request) : Request :=
  ⟨history f q.owner,f q.cut,⟨q.uses.first.map f,q.uses.second.map f⟩⟩

def label : Label → Label
  | .syntax h => .syntax (history f h)
  | .fork q => .fork (request f q)
  | .front q anchor => .front (request f q) (anchor.map fun (h,side) => (history f h,side))

def record (r : Record) : Record := r.map (label f)

def node : Node → Node
  | .core a r => .core a (record f r)
  | .manager _ m => nomatch m

def patch (k : Patch Record Empty) : Patch Record Empty := ⟨k.rhs.mapLabels (node f),k.commit⟩

variable {f}

private theorem sites_inj (inj : Function.Injective f) : Function.Injective (List.map f) := by
  intro x
  induction x with
  | nil => intro y h; cases y <;> simp_all
  | cons a xs ih =>
    intro y h
    cases y with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨left,right⟩ := List.cons.inj h
      rw [inj left,ih right]

theorem history_inj (inj : Function.Injective f) : Function.Injective (history f) := by
  intro x
  induction x with
  | source a =>
    intro y h
    cases y with
    | source b => rw [inj (History.source.inj h)]
    | copy => contradiction
  | copy a xs obj ha ho =>
    intro y h
    cases y with
    | source => contradiction
    | copy b ys next =>
      obtain ⟨parent,sites,sub⟩ := History.copy.inj h
      rw [ha parent,sites_inj inj sites,ho sub]

private theorem beq_map [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {g : α → β}
    (inj : Function.Injective g) (x y : α) : (g x == g y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,inj.eq_iff]

private theorem uses_get (q : Request) (i : Bool) :
    (request f q).uses.get i = (q.uses.get i).map f := by cases i <;> rfl

private theorem interval (inj : Function.Injective f) (h : History) (uses : List Addr) (obj : History) :
    History.intervalBase (history f h) (uses.map f) (history f obj) = history f (h.intervalBase uses obj) := by
  cases obj with
  | source => rfl
  | copy owner sites inner =>
    simp only [history,History.intervalBase,beq_map (history_inj inj),beq_map (sites_inj inj)]
    split <;> rfl

theorem through (inj : Function.Injective f) (q : Request) (i : Bool) (h : History) :
    (request f q).through i (history f h) = history f (q.through i h) := by
  have seg : (request f q).segment = q.segment.map f := (List.map_append ..).symm
  simp only [Request.through,Request.copyBase,seg,history,uses_get]
  exact congrArg _ (interval inj _ _ _)

private theorem copied (inj : Function.Injective f) (q : Request) (b : Bool) (x : Label) :
    (label f x).copied (request f q) b = label f (x.copied q b) := by
  cases x <;> simp [Label.copied,label,request] <;> exact through inj _ _ _

theorem requested (r : Record) :
    (record f r).bind Label.request = (r.bind Label.request).map (request f) := by
  cases r with
  | none => rfl
  | some l => cases l <;> rfl

theorem decision (inj : Function.Injective f) (a b : Tag) (p n : Record) :
    GroupedRequestOrigins.decision a b (record f p) (record f n) = GroupedRequestOrigins.decision a b p n := by
  simp only [GroupedRequestOrigins.decision,requested]
  split <;> try rfl
  cases x : p.bind Label.request <;> cases y : n.bind Label.request <;>
    simp [request,beq_map (history_inj inj),beq_map inj]

private theorem spread (inj : Function.Injective f) (rhs : Net Tag) (left : Bool) (a : Tag)
    (q : Request) (r : Record) (slot : Nat) :
    GroupedRequestOrigins.spread rhs left a (request f q) (record f r) slot =
    record f (GroupedRequestOrigins.spread rhs left a q r slot) := by
  unfold GroupedRequestOrigins.spread
  cases GroupedRequestOrigins.route rhs left a slot with
  | none => rfl
  | some route =>
    cases route with
    | copy branch =>
      cases r with
      | none => rfl
      | some x => exact congrArg some (copied inj q branch x)
    | front aux branches =>
      have order : (⟨(request f q).owner,(request f q).cut,
                  ⟨(request f q).uses.get branches.first,(request f q).uses.get branches.second⟩⟩ : Request) =
          request f {q with uses := ⟨q.uses.get branches.first,q.uses.get branches.second⟩} := by
        simp only [uses_get]; rfl
      cases r with
      | none => cases a <;> exact congrArg (fun req => some (Label.front req none)) order
      | some x =>
        cases x <;> cases a <;> first | exact congrArg (fun req => some (Label.front req _)) order

private theorem localNewborn (inj : Function.Injective f) (a b : Tag) (p n : Record) rhs slot :
    GroupedRequestOrigins.localNewborn a b (record f p) (record f n) rhs slot =
    record f (GroupedRequestOrigins.localNewborn a b p n rhs slot) := by
  unfold GroupedRequestOrigins.localNewborn
  split <;> try rfl
  split
  · cases left : (a == .dupPos) with
    | false =>
      cases hn : n.bind Label.request <;> simp [requested,hn,spread inj] <;> rfl
    | true =>
      cases hp : p.bind Label.request <;> simp [requested,hp,spread inj] <;> rfl
  · simp only [apply_ite (record f)]; rfl
theorem newborn (inj : Function.Injective f) (a b : Tag) (p n : Record) rhs slot :
    FrontCopyMachine.newborn a b (record f p) (record f n) rhs slot =
    record f (FrontCopyMachine.newborn a b p n rhs slot) := by
  have localEq := localNewborn inj a b p n rhs slot
  cases a <;> cases b <;> try exact localEq
  cases n with
  | none => exact localEq
  | some l =>
    cases l with
    | «syntax» h => exact localEq
    | fork q => exact localEq
    | front inner anchor =>
      change FrontCopyMachine.newborn .dupPos .dupNeg (record f p) (some (label f (.front inner anchor))) rhs slot = _
      simp only [FrontCopyMachine.newborn,label,requested]
      cases hp : p.bind Label.request with
      | none => exact localEq
      | some q =>
        cases route : GroupedRequestOrigins.route rhs true .dupNeg slot with
        | none => exact localEq
        | some choice =>
          cases choice with
          | front => exact localEq
          | copy b =>
            exact congrArg (fun h => some (Label.front {request f inner with owner := h} (anchor.map (fun a => (history f a.1,a.2)))))
              (through inj q b inner.owner)
/-- Local address renaming preserves the commit and every RHS wire and
    allocation. The newly allocated records carry their renamed histories. -/
theorem rule (inj : Function.Injective f) (p n : Node) :
    FrontCopyMachine.rule (node f p) (node f n) = (FrontCopyMachine.rule p n).map (patch f) := by
  cases p with
  | manager _ m => exact nomatch m
  | core a p =>
    cases n with
    | manager _ m => exact nomatch m
    | core b n =>
      have rhsMap (rhs : Net Tag) : decorate rhs (fun i _ => FrontCopyMachine.newborn a b (record f p) (record f n) rhs i) =
          (decorate rhs (fun i _ => FrontCopyMachine.newborn a b p n rhs i)).mapLabels (node f) := by
        simp [decorate,Net.mapLabels,List.map_map,Function.comp_def,newborn inj,node]
      cases choose : GroupedRequestOrigins.decision a b p n with
      | none => simp [FrontCopyMachine.rule,node,decision inj,choose]
      | some d =>
        cases hk : nativeRhs d a b <;> simp [FrontCopyMachine.rule,node,decision inj,choose,hk,patch,rhsMap]


theorem request_inj (inj : Function.Injective f) : Function.Injective (request f) := by
  rintro ⟨owner,cut,⟨left,right⟩⟩ ⟨other,atCut,⟨l,r⟩⟩ eq
  obtain ⟨ho,hc,hb⟩ := Request.mk.inj eq
  obtain ⟨hl,hr⟩ := Branches.mk.inj hb
  dsimp at ho hc hl hr
  rw [history_inj inj ho,inj hc,sites_inj inj hl,sites_inj inj hr]

private theorem anchor_inj (inj : Function.Injective f) :
    Function.Injective (Option.map (fun (a : History × LamSide) => (history f a.1,a.2))) := by
  rintro (_ | ⟨h,side⟩) (_ | ⟨h',side'⟩) eq
  all_goals first | rfl | contradiction | skip
  obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj eq)
  dsimp at a b
  rw [history_inj inj a,b]

theorem label_inj (inj : Function.Injective f) : Function.Injective (label f) := by
  intro a b h
  cases a <;> cases b <;> try contradiction
  · rw [history_inj inj (Label.syntax.inj h)]
  · rw [request_inj inj (Label.fork.inj h)]
  · obtain ⟨q,a⟩ := Label.front.inj h
    rw [request_inj inj q,anchor_inj inj a]

theorem record_inj (inj : Function.Injective f) : Function.Injective (record f) := by
  rintro (_ | a) (_ | b) eq
  all_goals first | rfl | contradiction | skip
  rw [label_inj inj (Option.some.inj eq)]

theorem node_inj (inj : Function.Injective f) : Function.Injective (node f) := by
  intro a b h
  cases a with
  | manager _ m => exact nomatch m
  | core a p =>
    cases b with
    | manager _ m => exact nomatch m
    | core b q =>
      obtain ⟨tag,rec⟩ := Cell.core.inj h
      rw [tag,record_inj inj rec]

end S8S10.PortOrigin.FrontCopyAddressMap
