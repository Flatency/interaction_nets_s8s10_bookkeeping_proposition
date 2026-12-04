import S8S10.BilateralSiblingBindingSource

namespace S8S10.PortOrigin.BilateralSiblingBindingContext

open BilateralSiblingBindingSource (Inputs redex)
open Source (Addr subtermAt)
open SocketCausality (Tree feasible groups)
open ProducerBindingTransport (key)
open Compiler.CompiledForks (Origin rootLookup)
open GroupedRequestMachine (absoluteUses)
open ReferenceExamples (omega dupTerm)
open FiniteSourceHistory (initial step run)
open Development (Mark Marked)

def site (c : Addr) : Inputs := ⟨c ++ [.fn],c ++ [.fn,.body,.arg],c ++ [.arg],c ++ [.arg,.body,.arg],false⟩
def valAt (c : Addr) (side : Branch) (i : Bool) : Addr := c ++ [side,.body,if i then .arg else .fn]
private def appMark (c : Addr) (b : Bool) : Mark := ⟨c ++ [.arg,.body],[valAt c .fn b]⟩
def cutResult (c : Addr) : Marked := redex ⟨c ++ [.fn,.body],[]⟩ (appMark c false) (appMark c true)
  ⟨c ++ [.arg],[valAt c .fn false]⟩ ⟨c ++ [.arg],[valAt c .fn true]⟩ (valAt c .arg false) (valAt c .arg true)

/-- A full window in arbitrary source context is obtained by contracting
    the indicated original occurrence. The argument and function copies
    retain the addresses of the two original lexical uses. -/
theorem source_window (sub : subtermAt t c = some omega) :
    ∃ s, run (initial t) [c] = some s ∧ RepeatedLocalHistory.subtree s c = some (cutResult c) := by
  have stamped := (CompiledForkBeta.initial_subtree t c).trans (congrArg _ sub)
  obtain ⟨s,fire⟩ := CompiledForkBeta.step_here stamped
  refine ⟨s,by simp [run,fire],?_⟩
  rw [RepeatedLocalHistory.subtree_after_step fire,RepeatedLocalHistory.contractumAt,stamped]
  simp only [omega,dupTerm,CompiledForkBeta.stamp,Option.map_some,bind,Option.bind,
    cutResult,redex,BilateralSiblingBindingSource.body,appMark,valAt,BilateralSiblingBindingSource.vmark,List.append_assoc]
  rfl

private theorem ordered (src : Term) {id : Nat} (hit : Compiler.CompiledForks.lookup A id path sink s src = some d) :
    d.sites.map Prod.fst = Compiler.lexicalSites 0 d.body := by
  induction src generalizing path sink s d with
  | var => contradiction
  | lam b ih =>
    simp only [Compiler.CompiledForks.lookup] at hit
    split at hit
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact Compiler.location_paths ..
    · obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ih (d := c) h
  | app f a hf ha =>
    simp only [Compiler.CompiledForks.lookup] at hit
    cases mode : A path <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at hit <;>
      split at hit <;> obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp hit <;>
      first | exact hf (d := c) h | exact ha (d := c) h

private theorem only_two {pre l r post : List α} (head : [x,y] = pre ++ (l ++ r) ++ post) (hl : l ≠ []) (hr : r ≠ []) :
    l = [x] ∧ r = [y] := by
  have len := congrArg List.length head
  simp only [List.length_cons,List.length_nil,List.length_append] at len
  have lp := List.length_pos_iff.mpr hl
  have rp := List.length_pos_iff.mpr hr
  have pr : pre = [] := List.length_eq_zero_iff.mp (by omega)
  have po : post = [] := List.length_eq_zero_iff.mp (by omega)
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp (show r.length = 1 by omega)
  simp [pr,po,ha,hb] at head
  simp [ha,hb,head]

/-- In any compiled input, the resolved fork of a doubler lambda has a
    singleton on each arm in native compiler order. The result follows
    from the physical splitter's nonempty consecutive partition. -/
theorem groups_of_doubler (ct : t.Closed) (pre : Schedule.Steps (RefStep o) len (refInit A t) r)
    (ok : feasible r.initialNet (.input (.fork owner cut)) .dupNeg = true) (lambda : subtermAt t owner = some dupTerm) (i : Bool) :
    groups r.initialNet (.input (.fork owner cut)) i = some [owner ++ [.body,if i then .arg else .fn]] := by
  obtain ⟨id,d,hit,own,_,all_⟩ := SocketCausality.fork_origin ct pre ok
  have valid := CompiledForkCells.valid_lookup hit
  have eq : d.body = .app (.var 0) (.var 0) := by
    apply Term.lam.inj
    exact Option.some.inj ((own ▸ valid.lambda).symm.trans lambda)
  obtain ⟨l,r',span⟩ := valid.split.interval
  have walk : d.sites.map Prod.fst = [[.fn],[.arg]] := by
    rw [ordered t hit,eq]
    rfl
  have seg := (only_two (pre := l.map Prod.fst) (l := d.left.uses.map Prod.fst) (r := d.right.uses.map Prod.fst)
      (post := r'.map Prod.fst) (by simpa [span] using walk.symm)
      (List.length_pos_iff.mp (by simpa using valid.split.nonemptyLeft))
      (List.length_pos_iff.mp (by simpa using valid.split.nonemptyRight)))
  rw [all_]
  have arm (j : Bool) : absoluteUses d j = ((if j then d.right else d.left).uses.map Prod.fst).map (fun q => d.owner ++ .body :: q) := by
    simp [absoluteUses]
  rw [arm]
  cases i <;> simp [seg,own]

/-- A structural subclass of actual contacts for every closed term,
    every placement and every reachable native log. Both the compiler
    branch groups and the source history are conclusions here. Only the
    indicated occurrence of Ω and the producer geometry are hypotheses. -/
theorem at_pair (ct : t.Closed) (pre : Schedule.Steps (RefStep o) len (refInit A t) r)
    (sub : subtermAt t c = some omega) (named : key r p n = some (site c).site.key) (b : Bool) :
    SourceTableSemantics.Justifies (SourceReportSchedules.reader GeneralPortReference.meaning) t r p n b ↔ b = false := by
  have fn := SocketCausality.feasible_of_extract (ProducerBindingTransport.key_iff.mp named).2
  have g1 := DynamicBinderAncestry.inputs fn
  have g2 := DynamicBinderAncestry.inputs g1.1
  obtain ⟨s,ran,window⟩ := source_window sub
  have left : subtermAt t (c++[.fn]) = some dupTerm := LampingProjection.descend sub [.fn]
  have right : subtermAt t (c++[.arg]) = some dupTerm := LampingProjection.descend sub [.arg]
  refine BilateralSiblingBindingSource.at_pair (v := valAt c .arg false) (w := valAt c .arg true) (site c) ct pre named (valAt c .fn) ?_ ?_
    (ps := [c]) (cut := c) ran (ap := ⟨c++[Branch.fn,Branch.body],[]⟩) (ml := appMark c false) (mr := appMark c true) (by simpa [cutResult,site] using window) b
  · intro i
    simpa [site,Inputs.site,valAt,List.append_assoc] using groups_of_doubler ct pre g2.2 left i
  · intro i
    cases i with
    | false => simpa [site,Inputs.site,valAt,List.append_assoc] using groups_of_doubler ct pre g1.2 right false
    | true => simpa [site,Inputs.site,valAt,List.append_assoc] using groups_of_doubler ct pre g1.2 right true

end S8S10.PortOrigin.BilateralSiblingBindingContext


