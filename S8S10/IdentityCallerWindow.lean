import S8S10.InitialBodyReturn

namespace S8S10.PortOrigin.IdentityCallerWindow

open Source (Addr)
open Development (Mark Marked)
open SourceMarkWords (address? code)
open RepeatedLocalHistory (subtree)
open RepeatedSource (markAt)
open FiniteSourceHistory (step run initial)
open BodyReturnDomain (Focus)
open MultiOwnerBodyReturn (ports)

/-- Recognize an identity applied to the decoded caller in function position.
    The copied object must be in the *other* operand of the outer application. -/
def identity? (f : Focus) (s : Marked) : Option (Addr × Mark) := do
  let callee ← address? s (code f.row.caller)
  let object ← address? s (code f.owner)
  let c := callee.dropLast
  guard (c == c.dropLast ++ [.fn] && callee == c ++ [.arg] &&
    (c.dropLast ++ [Branch.arg]).isPrefixOf object && f.row.caller == f.col.caller)
  let .app _ (.lam _ (.var via 0)) (.lam caller _) ← subtree s c | none
  guard (caller == f.row.caller)
  return (c,via)

theorem identified (hit : identity? f s = some (c,m)) :
    ∃ ma lam body, subtree s c = some (.app ma (.lam lam (.var m 0)) (.lam f.row.caller body)) := by
  unfold identity? at hit
  obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨old,atOld,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i app l use caller b
  obtain ⟨_,eq,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have same : caller = f.row.caller := by
    by_cases yes : caller = f.row.caller
    · exact yes
    · simp [yes,guard] at eq
  exact ⟨_,_,_,same ▸ atOld⟩

/-- Every address of the function, including all nested variable and binder
    occurrences, has exactly the transported mark after this actual beta.
    Querying an absent address also returns the correct result. -/
theorem transported_marks (hit : identity? f s = some (c,m)) (fire : step s c = some u) :
    ∀ p, markAt u (c ++ p) = (markAt s (c ++ .arg :: p)).map (Lineage.inserted m) := by
  obtain ⟨app,outer,body,atOld⟩ := identified hit
  have born := RepeatedLocalHistory.subtree_after_step fire
  simp only [RepeatedLocalHistory.contractumAt,atOld] at born
  intro p
  rw [DynamicBinderPorts.under (b := Development.inst (.var m 0) (.lam f.row.caller body)) born,
    DynamicBinderPorts.under atOld (.arg :: p)]
  exact Development.mark_after_inst (.var m 0) (.lam f.row.caller body) [] p m rfl rfl

def request (m : Mark) (r : SourceSocketPins.Request) : SourceSocketPins.Request :=
  ⟨Lineage.inserted m r.caller,⟨r.uses.first.map (Lineage.inserted m),r.uses.second.map (Lineage.inserted m)⟩⟩

def moved (f : Focus) (m : Mark) : Focus := {f with row := request m f.row, col := request m f.col}

structure Ticket where
  focus : Focus
  first : Addr
  second : Addr
  result : Marked

/-- A proof-side decoder for this additional socket case. Both betas are
    checked. The physical pair's choice is never inspected. -/
def two (f : Focus) (s : Marked) : Option Ticket := do
  let (c,m) ← identity? f s
  let u ← step s c
  let z := moved f m
  let (d,v) ← BodyReturnExposure.expose z u
  return ⟨z,c,d,v⟩

theorem certified (hit : two f s = some w) : ∃ m u,
    identity? f s = some (w.first,m) ∧ step s w.first = some u ∧ w.focus = moved f m ∧
    (∀ p, markAt u (w.first ++ p) = (markAt s (w.first ++ .arg :: p)).map (Lineage.inserted m)) ∧
    ∃ win : MultiOwnerBodyReturn.Window w.focus u w.result, win.cut = w.second := by
  obtain ⟨⟨c,m⟩,one,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨u,fire,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d,v⟩,two_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨m,u,one,fire,rfl,transported_marks one fire,BodyReturnExposure.found two_⟩

def ticket (t : Term) (g : Net Tag) (k : ProducerBindingTransport.Key) := do
  let f ← MultiOwnerBodyReturn.fromKey t g k
  two f (initial t)

def decode : VariablePortReference.Decoder := fun t g k => (ticket t g k).map (fun z => ports z.focus)

theorem report (ct : t.Closed) (hit : ticket t g k = some w) :
    LampingCheckpointWires.reports decode t g k [w.first,w.second]
      (VariablePortReference.observe (ports w.focus) w.result) := by
  obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨m,u,_,fire,_,_,win,eq⟩ := certified h
  have ran : run (initial t) [w.first] = some u := by simp [run,fire]
  have fired : step u w.second = some w.result := eq ▸ win.step
  exact (LampingCheckpointWires.reports_iff ct).mpr ⟨_,_,by simp [decode,hit],by simp [run,fire,fired],
    BodyReturnCheckpoint.window_reads ct ran win⟩

end S8S10.PortOrigin.IdentityCallerWindow
