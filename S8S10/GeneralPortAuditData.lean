import S8S10.GeneralPortSnapshots
import S8S10.GeneralPortBaseSafety
import S8S10.GateLegacySeparation

namespace S8S10.PortOrigin.GeneralPortAuditData

open GroupedSelfLive (src)
open ProducerBindingTransport (Key)

abbrev Entries := List (Option Key × Bool)

def safe (A : Placement) (es : Entries) := es.all fun e =>
  !e.2 || e.1.any (GeneralPortSnapshots.clear src (compileRoot A src))

def missing (A : Placement) (e : Option Key × Bool) :=
  (e.1.bind (PortHistoryDecoder.decode (compileRoot A src))).isNone

def legacy (g : Net Tag) (k : Key) := GeneralPortBaseSafety.checked src g k || GateLegacySeparation.checked src g k

/-- The first condition requires positive evidence at an actual checkpoint
    for every available generic plan. The second identifies the contacts
    which need the prior reader. The third excludes all contrary partial
    evidence from prior source readers, on every reachable source history. -/
def profile (A : Placement) (es : Entries) :=
  ((es.all (fun e => (e.1.bind (PortHistoryDecoder.decode (compileRoot A src))).all (GeneralPortSnapshots.witness · e.2))) &&
    (es.filter (missing A) == es.take (if A [.arg,.body] then 0 else 3))) &&
    es.all (fun e => !e.2 || e.1.any (legacy (compileRoot A src)))

def check (A : Placement) (es : Entries) := safe A es && profile A es

end S8S10.PortOrigin.GeneralPortAuditData
