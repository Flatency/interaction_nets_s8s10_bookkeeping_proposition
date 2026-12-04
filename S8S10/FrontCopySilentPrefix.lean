import S8S10.FiniteProducerJoin
import S8S10.FrontCopyAddressReplay
import S8S10.IdentityOperandDecorated

namespace S8S10.PortOrigin.FrontCopySilentPrefix

open Schedule (Trace Terminal)
open ProducerEventDiamond (Event Edge Formed)
open GroupedRequestMachine (Node Record)
open FrontCopyMachine (machine)
open FrontCopyAddressReplay (image)

def fan (c : Charge) : Option Bool := c.commit.bind Action.pairing
def word (cs : List Charge) : List Bool := cs.filterMap fan
def Silent (cs : List Charge) : Prop := ∀ c ∈ cs, fan c = none

private theorem selection {pre run rest delay : List α}
    (perm : (pre ++ rest).Perm (run ++ delay)) (sub : rest.Sublist run)
    (remaining : delay.Sublist pre) (pick : α → Option β) (off : ∀ x ∈ pre, pick x = none) :
    rest.filterMap pick = run.filterMap pick := by
  have pe := List.filterMap_eq_nil_iff.mpr off
  have de := List.filterMap_eq_nil_iff.mpr (fun x hx => off x (remaining.subset hx))
  apply (sub.filterMap pick).eq_of_length
  have len := (perm.filterMap pick).length_eq
  simpa only [List.filterMap_append,pe,de,List.nil_append,List.append_nil] using len

def fanEvent (e : Event R M) : Option (Event R M) :=
  (fan e.charge).map (fun _ => e)

/-- Reordering a prefix of ordinary firings preserves the competing
    schedule's ordered fan events, including both prior principal records. -/
theorem align_events {B : Machine R M} (wf : Formed boundary s)
    (first : Trace (Edge B) pre s x) (off : Silent (pre.map Event.charge))
    (other : Trace (Edge B) run s y) :
    ∃ z rest delay, Trace (Edge B) rest x z ∧ Trace (Edge B) delay y z ∧
      (pre ++ rest).Perm (run ++ delay) ∧ rest.Sublist run ∧ delay.Sublist pre ∧
      rest.filterMap fanEvent = run.filterMap fanEvent := by
  obtain ⟨z,rest,delay,left,right,perm,sub,remains⟩ :=
    ProducerEventDiamond.machine_join_sublists wf first other
  refine ⟨z,rest,delay,left,right,perm,sub,remains,selection perm sub remains fanEvent ?_⟩
  intro e he
  simp only [fanEvent,off e.charge (List.mem_map_of_mem he),Option.map_none]

theorem detail {B : Machine R M} (tr : Trace (Fire B) cs s t) :
    ∃ es, Trace (Edge B) es s t ∧ es.map Event.charge = cs := by
  induction tr with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons head _ ih =>
    obtain ⟨e,step,rfl⟩ := ProducerEventDiamond.detail head
    obtain ⟨es,tail,rfl⟩ := ih
    exact ⟨e :: es,.cons step tail,rfl⟩

private theorem forget {B : Machine R M} (tr : Trace (Edge B) es s t) :
    Trace (Fire B) (es.map Event.charge) s t := by
  induction tr with
  | nil => exact .nil
  | cons head _ ih => exact .cons head.forget ih

theorem align {B : Machine R M} (wf : Formed boundary s)
    (first : Trace (Fire B) pre s x) (off : Silent pre) (other : Trace (Fire B) run s y) :
    ∃ z rest delay, Trace (Fire B) rest x z ∧ Trace (Fire B) delay y z ∧
      (pre ++ rest).Perm (run ++ delay) ∧ rest.Sublist run ∧ delay.Sublist pre ∧ word rest = word run := by
  obtain ⟨p,pp,rfl⟩ := detail first
  obtain ⟨q,qq,rfl⟩ := detail other
  obtain ⟨z,us,vs,l,r,perm,sub,remains,_⟩ := align_events wf pp off qq
  have eq := perm.map Event.charge
  simp only [List.map_append] at eq
  exact ⟨z,_,_,forget l,forget r,eq,sub.map _,remains.map _,selection eq (sub.map _) (remains.map _) fan off⟩

/-- For any competing physical prefix of a closed wrapper, reflect its
    surviving events to the unwrapped operand. Appending only deferred
    ordinary wrapper charges brings the competing endpoint to its image. -/
theorem align_image (formed : Formed boundary s) (wf : g.WellFormed (cellSignature Record Empty) bd)
    (inj : Function.Injective f) (first : Trace (Fire machine) pre s (image f (graphOf g)))
    (off : Silent pre) (other : Trace (Fire machine) run s y) :
    ∃ u rest delay, Trace (Fire machine) rest (graphOf g) u ∧ Trace (Fire machine) delay y (image f u) ∧
      (pre ++ rest).Perm (run ++ delay) ∧ rest.Sublist run ∧ delay.Sublist pre ∧ word rest = word run := by
  obtain ⟨z,rest,delay,left,right,perm,sub,remains,eq⟩ := align formed first off other
  obtain ⟨u,path,rfl⟩ := (FrontCopyAddressReplay.reflect_iff inj wf).mp left
  exact ⟨u,rest,delay,path,right,perm,sub,remains,eq⟩

private theorem cost_perm {xs ys : List Charge} (h : xs.Perm ys) : Cost.work 0 xs = Cost.work 0 ys := by
  have sum {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ ih jk => exact ih.trans jk
  simp only [Cost.work,h.length_eq,sum (h.map Charge.managers)]

private theorem cost_append (xs ys : List Charge) : Cost.work 0 (xs ++ ys) = Cost.work 0 xs + Cost.work 0 ys := by
  simp [Cost.work,Cost.ofRun]
  omega

def Finishes (s z : Graph Node) (work : Nat) (bits : List Bool) :=
  ∃ cs, Trace (Fire machine) cs s z ∧ Terminal (PhysStep machine) z ∧ Cost.work 0 cs = work ∧ word cs = bits

/-- Completed schedules on either input have exactly corresponding terminal
    graphs, ordered fan answers, and work differing by the ordinary prefix. -/
theorem finishes_iff (formed : Formed boundary s) (wf : g.WellFormed (cellSignature Record Empty) bd)
    (inj : Function.Injective f) (first : Trace (Fire machine) pre s (image f (graphOf g))) (off : Silent pre) :
    Finishes s z n bits ↔ ∃ u m, z = image f u ∧ n = Cost.work 0 pre + m ∧ Finishes (graphOf g) u m bits := by
  constructor
  · rintro ⟨cs,tr,stop,rfl,rfl⟩
    obtain ⟨u,rest,delay,path,tail,perm,_,_,eq⟩ := align_image formed wf inj first off tr
    cases tail with
    | nil =>
      have stopped : Terminal (PhysStep machine) u := by
        rintro v ⟨c,edge⟩
        exact stop _ ⟨c,FrontCopyAddressReplay.forward_step inj edge⟩
      exact ⟨u,_,rfl,by simpa only [List.append_nil,cost_append] using (cost_perm perm).symm,
        rest,path,stopped,rfl,eq⟩
    | cons edge _ => exact (stop _ ⟨_,edge⟩).elim
  · rintro ⟨u,m,rfl,rfl,cs,path,stop,rfl,rfl⟩
    obtain ⟨h,rep,formedH⟩ := physical_wellFormed path.steps rfl wf
    have stopH := (FrontCopyAddressReplay.terminal_iff inj formedH).mpr (rep.symm ▸ stop)
    refine ⟨pre ++ cs,first.append (FrontCopyAddressReplay.forward inj path),rep ▸ stopH,cost_append _ _,?_⟩
    simp only [word,List.filterMap_append,List.filterMap_eq_nil_iff.mpr off,List.nil_append]

theorem fees_silent (A : Placement) : Silent (IdentityOperandDecorated.fees A) := by
  cases eq : A [] <;> simp [Silent,IdentityOperandDecorated.fees,eq,fan,actionOf]

theorem fees_work (A : Placement) :
    Cost.work 0 (IdentityOperandDecorated.fees A) = if A [] then 1 else 2 := by
  cases eq : A [] <;> simp [IdentityOperandDecorated.fees,eq,Cost.work,Cost.ofRun]

open IdentityOperandReduction (operandPlacement program)
open IdentityOperandDecorated (SeedRelation fees up)

private theorem up_injective : Function.Injective up := by
  intro a b eq; exact List.cons.inj eq |>.2

theorem identity_align (A : Placement) (ct : t.Closed) (seeds : SeedRelation A t)
    (run : Trace (Fire machine) ys (graphOf (GroupedRequestMachine.init A (program t))) y) :
    ∃ u rest delay, Trace (Fire machine) rest (graphOf (GroupedRequestMachine.init (operandPlacement A) t)) u ∧
      Trace (Fire machine) delay y (image up u) ∧ ((fees A) ++ rest).Perm (ys ++ delay) ∧
      rest.Sublist ys ∧ delay.Sublist (fees A) ∧ word rest = word ys := by
  have closed : (program t).Closed := ⟨Nat.zero_lt_succ _,ct⟩
  exact align_image ⟨_,rfl,FrontCopyMachine.implementation.initialWF A _ closed⟩
    (FrontCopyMachine.implementation.initialWF (operandPlacement A) t ct) up_injective
    (IdentityOperandDecorated.expose A ct seeds) (fees_silent A) run

theorem identity_finishes_iff (A : Placement) (ct : t.Closed) (seeds : SeedRelation A t) :
    Finishes (graphOf (GroupedRequestMachine.init A (program t))) z n bits ↔
    ∃ u m, z = image up u ∧ n = (if A [] then 1 else 2) + m ∧
      Finishes (graphOf (GroupedRequestMachine.init (operandPlacement A) t)) u m bits := by
  have closed : (program t).Closed := ⟨Nat.zero_lt_succ _,ct⟩
  simpa only [fees_work] using (finishes_iff (z := z) (n := n) (bits := bits)
    ⟨_,rfl,FrontCopyMachine.implementation.initialWF A _ closed⟩
    (FrontCopyMachine.implementation.initialWF (operandPlacement A) t ct) up_injective
    (IdentityOperandDecorated.expose A ct seeds) (fees_silent A))

end S8S10.PortOrigin.FrontCopySilentPrefix
