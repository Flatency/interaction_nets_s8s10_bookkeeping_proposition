namespace S8S10.PortOrigin.FanContext

/-- A path test assigns a branch stack to each dynamic request name.
    Only the two names of the current cut are inspected or changed. -/
abbrev Context (K : Type u) := K → List Bool

variable {K : Type u} [DecidableEq K]

def push (k : K) (bit : Bool) (s : Context K) : Context K :=
  fun l => if l = k then bit :: s l else s l

end S8S10.PortOrigin.FanContext
