import S8S10.NativeAnnLastWitness
import S8S10.NativeRequestSourceBinding

namespace S8S10.PortOrigin.NativeAnnLastSource
open NativeAnnLastWitness

def cut : Source.Addr := [.body,.body,.body]
def object : Source.Addr := cut ++ [.arg]
def use (b : Bool) : Source.Addr :=
  cut ++ [.fn,.body] ++ (if b then [.arg,.fn] else [.fn,.arg,.fn])
def copy (b : Bool) : Source.Addr :=
  cut ++ (if b then [.arg,.fn] else [.fn,.arg,.fn])
def request : Lineage.Request := ⟨⟨cut ++ [.fn],[]⟩,⟨use false,use true⟩⟩
def sourceRows := Development.rows source [cut]
def input : Lineage.Input := ⟨source,.port 0 0,s0.net,sourceRows⟩
def report := cutObservation s0.net (.port 0 0) source s4 14 15

/-- The report population is computed from an independent source beta. -/
theorem source_development : source.Reduces (Development.run source [cut]).erase :=
  Development.run_sound source [cut]

theorem retained_requests : Lineage.requestsAt input s4 14 15 = some (request,request) := by
  decide +kernel

/-- All four literal cells, including defined empty cross cells, come from
source lexical binding after the requested development, not from key equality. -/
theorem classical_cells (i j : Bool) :
    cutWitnesses report i j = some (if i == j then
      [(⟨none,copy j ++ [.body]⟩,⟨none,copy i⟩)] else []) := by
  cases i <;> cases j <;> decide +kernel

theorem lexical_diagonal (i : Bool) :
    Source.binderAt (Development.run source [cut]).erase (copy i ++ [.body]) = some (copy i) := by
  cases i <;> decide +kernel

/-- The existing row-based selector uniquely admits ANN for this report. -/
theorem source_selected : Lineage.answer input s4 14 15 = some true := by decide +kernel

theorem source_choice_exclusive :
    Lineage.fits sourceRows request request true = true ∧
    Lineage.fits sourceRows request request false = false := by decide +kernel

/-- This whole finite replay is justified by the existing source-row interface.
It is not a proof of the general CompleteKeyReference report contract. -/
theorem source_replay :
    Lineage.replay input [(5,4),(11,10),(12,8),(13,9),(14,15)] = some ⟨s5⟩ := by rfl

theorem source_justified : Schedule.Steps (Lineage.Justified input) 5 s0 s5 :=
  Lineage.replay_justified source_replay

end S8S10.PortOrigin.NativeAnnLastSource
