import S8S10.CompleteMeetingKeysCore
import S8S10.ProducerBindingTransportCore

namespace S8S10.PortOrigin.CompleteMeetingKeys

open TotalProducerHistory (Tree)
open CompiledSiteNames (Name)
open SourcePlacementRecovery (placement)

theorem key_iff : key t r p n = some k ↔ vertex t r p .dupPos = some k.1 ∧ vertex t r n .dupNeg = some k.2 := by
  rcases k with ⟨u,v⟩
  cases a : vertex t r p .dupPos <;> cases b : vertex t r n .dupNeg <;> simp [key,a,b]

/-- Evaluate the partial previous naming convention on the complete tree.
    It can still decline to name an administrative leaf. -/
def legacy (A : Placement) (t : Term) (g : Net Tag) : Tree Name → Option SocketCausality.Tree
  | .input name => (CompiledSiteNames.resolve A t name).bind fun (id,tag) => SocketCausality.extract g [] id tag
  | .output a slot p n => return .output a slot (← legacy A t g p) (← legacy A t g n)

theorem legacy_eq {id : Nat} (hit : TotalProducerHistory.extract (CompiledSiteNames.seed A t) g fs id tag = some tree) :
    SocketCausality.extract g fs id tag = legacy A t g tree := by
  induction fs generalizing id tag tree with
  | nil =>
    obtain ⟨name,rfl,_,seed⟩ := TotalProducerHistory.base_input hit
    simp [legacy,CompiledSiteNames.seed_resolves seed]
  | cons f fs ih =>
    by_cases older : id < f.before.nextId
    · obtain ⟨⟨hp,hn⟩,old⟩ := TotalProducerHistory.old_input older hit
      simpa [SocketCausality.extract,older,hp,hn] using ih old
    · obtain ⟨patch,p,n,born,slot,hp,hn,rfl⟩ := TotalProducerHistory.born older hit
      simp only [SocketCausality.extract,if_neg older]
      change (TotalProducerHistory.rhs f.action >>= _) = _
      simp [legacy,born,slot,guard,ih hp,ih hn]

def oldKey (A : Placement) (t : Term) (g : Net Tag) (k : Key) : Option ProducerBindingTransport.Key := do
  return (← legacy A t g k.1, ← legacy A t g k.2)

theorem old_key_eq (hit : key t r p n = some k) :
    ProducerBindingTransport.key r p n = oldKey (placement r) t r.initialNet k := by
  obtain ⟨pos,neg⟩ := key_iff.mp hit
  simp only [ProducerBindingTransport.key,SocketCausality.atNode,oldKey,legacy_eq pos,legacy_eq neg]

end S8S10.PortOrigin.CompleteMeetingKeys
