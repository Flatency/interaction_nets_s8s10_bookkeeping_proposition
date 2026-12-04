import S8S10.LocalRequestMachine
import S8S10.Problem

namespace S8S10.PortOrigin.LocalRequestImplementation

open LocalRequestMachine (Record)

/-- Initialize from the source and its native translation, with no residual
    table or history of future beta steps. -/
def input (A : Placement) (t : Term) : Lineage.Input :=
  ⟨t,.port 0 0,compileRoot A t,[]⟩

def implementation : Implementation Record Empty where
  toMachine := LocalRequestMachine.machine
  initial A t := LocalRequestMachine.init (input A t)
  decoration A t _ := LocalRequestMachine.init_decoration (input A t)
  initialWF A t closed := LocalRequestMachine.init_wellFormed (input A t) (compileRoot_wellFormed A t closed)

theorem no_managers : NoExtraManagers implementation := emptyManager_class implementation

theorem prefix_work {g h : Live implementation} (path : Schedule.Trace (LiveFire implementation) cs g h) :
    Cost.work 0 cs = cs.length :=
  no_managers.work_eq_length path

end S8S10.PortOrigin.LocalRequestImplementation
