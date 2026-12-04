import S8S10.FanBindingPrefix
import S8S10.LambdaConfluence

namespace S8S10.PortOrigin.SourceHistoryJoin

open Source (Addr)
open Development (Marked)
open FiniteSourceHistory (run initial reach_of_run lift_reduces run_append)

/-- The extension starts with exactly the submitted source history. Only the
    ordinary term at the endpoint is shared between different extensions. -/
def EndsAt (s : Marked) (xs : List Addr) (w : Term) : Prop :=
  ∃ ys u, run s (xs ++ ys) = some u ∧ u.erase = w

theorem extend_to (path : run s xs = some u) (reduce : u.erase.Reduces w) : EndsAt s xs w := by
  obtain ⟨v,post,erase⟩ := lift_reduces u reduce
  obtain ⟨ys,tail⟩ := post.exists_run
  exact ⟨ys,v,by simp [run_append,path,tail],erase⟩

theorem extend_again (h : EndsAt s xs w) (reduce : w.Reduces v) : EndsAt s xs v := by
  obtain ⟨ys,u,pre,rfl⟩ := h
  obtain ⟨zs,u',both,erase⟩ := extend_to pre reduce
  exact ⟨ys ++ zs,u',by simpa [List.append_assoc] using both,erase⟩

/-- A finite family of legal scripts, including scripts picked by incompatible
    observers, always has extensions to one erased reduct. No NF is needed. -/
theorem finite_join (paths : List (List Addr))
    (legal : ∀ xs ∈ paths, ∃ u, run s xs = some u) :
    ∃ w, s.erase.Reduces w ∧ ∀ xs ∈ paths, EndsAt s xs w := by
  induction paths with
  | nil => exact ⟨_,.refl _,by simp⟩
  | cons xs rest ih =>
    obtain ⟨u,path⟩ := legal xs (by simp)
    obtain ⟨v,toV,all⟩ := ih (fun ys mem => legal ys (List.mem_cons_of_mem _ mem))
    obtain ⟨w,uw,vw⟩ := (reach_of_run path).erase.confluent toV
    refine ⟨w,toV.trans vw,fun ys mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact extend_to path uw
    · exact extend_again (all ys later) vw

theorem ends_at_normal (path : run s xs = some u) (nf : s.erase.NormalFormOf w) : EndsAt s xs w := by
  obtain ⟨v,uv,wv⟩ := (reach_of_run path).erase.confluent nf.1
  cases wv with
  | refl => exact extend_to path uv
  | step edge _ => exact ((Term.normal_iff_no_beta _).mp nf.2 _ edge).elim

/-- One entry refers to a particular contact in its own native history.
    The outcome below is checked against marked source snapshots. -/
structure Contact where
  state : RefState
  positive : Nat
  negative : Nat
  answer : Bool

def Contact.seen (c : Contact) (xs : List Addr) :=
  FanBindingPrefix.observe c.state c.positive c.negative xs = some (some c.answer)

/-- All the independently witnessed contacts in a finite list can still be
    read on histories ending at one ordinary source reduct. Each witness
    keeps its original prefix, even if no single history can expose them all. -/
theorem preserve_contacts (cs : List Contact) (history : Contact → List Addr)
    (seen : ∀ c ∈ cs, c.state.source? = some t ∧ c.seen (history c)) :
    ∃ w, t.Reduces w ∧ ∀ c ∈ cs, ∃ tail u,
      run (initial t) (history c ++ tail) = some u ∧ u.erase = w ∧ c.seen (history c ++ tail) := by
  have legal : ∀ xs ∈ cs.map history, ∃ u, run (initial t) xs = some u := by
    intro xs mem
    obtain ⟨c,member,rfl⟩ := List.mem_map.mp mem
    obtain ⟨src,report⟩ := seen c member
    exact ((FanBindingPrefix.observe_iff src).mp report).1
  obtain ⟨w,beta,common⟩ := finite_join _ legal
  refine ⟨w,by simpa only [FiniteSourceHistory.initial_erase] using beta,fun c mem => ?_⟩
  obtain ⟨tail,u,path,erase⟩ := common _ (List.mem_map.mpr ⟨c,mem,rfl⟩)
  obtain ⟨src,report⟩ := seen c mem
  exact ⟨tail,u,path,erase,FanBindingPrefix.retained src path report⟩

end S8S10.PortOrigin.SourceHistoryJoin
