import S8S10.GateOperandPlacements

namespace S8S10.PortOrigin.GatePlacementCoverage

open ProducerBindingTransport (Key)
open SocketCausality (Tree)
open FrontCopyFanHistory (compareRequests)
open TraceSourceJoin (contacts)
open GroupedResidualCertificate (entry)
open GroupedSelfLive (src)

set_option maxRecDepth 100000
abbrev Core := Bool × Bool × Bool
def core (A : Placement) : Core := (A [.arg,.body],A GateOperandPlacements.argumentBody,A BodyPlacementGap.gate)

def representative (c : Core) : Placement := fun p =>
  (p == [.arg,.body] && c.1) || (p == GateOperandPlacements.argumentBody && c.2.1) ||
    (p == BodyPlacementGap.gate && c.2.2)

def baseCost : Core → Nat
  | (false,false,false) => 58 | (false,false,true) => 40
  | (false,true,false) => 56 | (false,true,true) => 38
  | (true,false,false) => 52 | (true,false,true) => 34
  | (true,true,false) => 31 | (true,true,true) => 24

def fanCount : Core → Nat
  | (false,_,false) => 7 | (false,_,true) => 4
  | (true,false,false) => 6 | (true,true,true) => 2
  | _ => 3

def outer : List Source.Addr := [[],[.fn,.body,.body],[.fn,.body,.body,.fn]]

def cost (A : Placement) : Nat := baseCost (core A) + outer.countP (fun p => !(A p))

def finish (A : Placement) := ReferenceDriver.finish? compareRequests 61 (refInit A src)

def entries (z : RefState) := (contacts [] z.past.reverse).map entry

/-- Shared producer subtrees of the eight native representative runs.
    GatePlacementCoverage.table_is_native independently checks that these
    constructor values are their complete signed tables. They keep the
    64 graph checks from repeatedly reducing the same representative. -/
def table (c : Core) : List (Option Key × Bool) :=
  let t0 : Tree := .input (.lambda [.arg, .body, .fn])
  let t1 : Tree := .input (.application [.arg, .body])
  let t2 : Tree := .input (.lambda [.arg])
  let t3 : Tree := .input (.fork [.fn] [.fn, .body, .body, .arg])
  let t4 : Tree := .output (actionOf .lam .dupNeg false) 3 t2 t3
  let t5 : Tree := .output (actionOf .lapp .dupNeg false) 3 t1 t4
  let t6 : Tree := .output (actionOf .lam .dupNeg false) 2 t0 t5
  let t7 : Tree := .input (.fork [.arg, .body, .fn] [.arg, .body, .fn, .body, .arg])
  let t8 : Tree := .output (actionOf .dupPos .dupNeg false) 3 t6 t7
  let t9 : Tree := .input (.application [.arg, .body, .fn, .body])
  let t10 : Tree := .output (actionOf .lam .dupNeg false) 3 t0 t5
  let t11 : Tree := .output (actionOf .lapp .dupNeg false) 2 t9 t10
  let t12 : Tree := .output (actionOf .dupPos .dupNeg false) 2 t6 t7
  let t13 : Tree := .output (actionOf .lapp .dupNeg false) 3 t9 t10
  let t14 : Tree := .input (.lambda [.arg, .body, .arg, .fn])
  let t15 : Tree := .input (.application [.arg, .body, .arg])
  let t16 : Tree := .output (actionOf .lapp .dupNeg false) 2 t1 t4
  let t17 : Tree := .output (actionOf .lapp .dupNeg false) 3 t15 t16
  let t18 : Tree := .output (actionOf .lam .dupNeg false) 2 t14 t17
  let t19 : Tree := .input (.lambda [.arg, .body, .arg, .fn, .body])
  let t20 : Tree := .output (actionOf .lam .dupNeg false) 3 t14 t17
  let t21 : Tree := .output (actionOf .lam .dupNeg false) 3 t19 t20
  let t22 : Tree := .output (actionOf .lam .dupNeg false) 1 t14 t17
  let t23 : Tree := .output (actionOf .lapp .dupNeg false) 1 t15 t16
  let t24 : Tree := .output (actionOf .dupPos .dupNeg false) 1 t6 t7
  let t25 : Tree := .output (actionOf .lapp .dupNeg false) 3 t23 t24
  let t26 : Tree := .output (actionOf .lam .dupNeg false) 2 t22 t25
  let t27 : Tree := .output (actionOf .lam .dupNeg false) 1 t19 t20
  let t28 : Tree := .output (actionOf .lam .dupNeg false) 3 t22 t25
  let t29 : Tree := .output (actionOf .lam .dupNeg false) 3 t27 t28
  let t30 : Tree := .output (actionOf .lam .dupNeg false) 0 t14 t17
  let t31 : Tree := .output (actionOf .lapp .dupNeg false) 0 t15 t16
  let t32 : Tree := .output (actionOf .dupPos .dupNeg false) 0 t6 t7
  let t33 : Tree := .output (actionOf .lapp .dupNeg false) 3 t31 t32
  let t34 : Tree := .output (actionOf .lam .dupNeg false) 2 t30 t33
  let t35 : Tree := .output (actionOf .lam .dupNeg false) 0 t19 t20
  let t36 : Tree := .output (actionOf .lam .dupNeg false) 3 t30 t33
  let t37 : Tree := .output (actionOf .lam .dupNeg false) 3 t35 t36
  let t38 : Tree := .output (actionOf .lam .dupNeg false) 2 t2 t3
  let t39 : Tree := .output (actionOf .lapp .dupNeg false) 2 t15 t16
  let t40 : Tree := .output (actionOf .lam .dupNeg false) 3 t19 t16
  let t41 : Tree := .output (actionOf .dupPos .app false) 3 t12 t9
  let t42 : Tree := .output (actionOf .dupPos .app false) 2 t12 t9
  let t43 : Tree := .output (actionOf .lapp .dupNeg false) 3 t15 t7
  let t44 : Tree := .output (actionOf .lam .dupNeg false) 2 t14 t43
  let t45 : Tree := .output (actionOf .lam .dupNeg false) 3 t14 t43
  let t46 : Tree := .output (actionOf .lam .dupNeg false) 3 t19 t45
  let t47 : Tree := .output (actionOf .lam .dupNeg false) 1 t14 t43
  let t48 : Tree := .output (actionOf .lapp .dupNeg false) 1 t15 t7
  let t49 : Tree := .output (actionOf .lapp .dupNeg false) 2 t9 t4
  let t50 : Tree := .output (actionOf .lapp .dupNeg false) 3 t48 t49
  let t51 : Tree := .output (actionOf .lam .dupNeg false) 2 t47 t50
  let t52 : Tree := .output (actionOf .lam .dupNeg false) 1 t19 t45
  let t53 : Tree := .output (actionOf .lam .dupNeg false) 3 t47 t50
  let t54 : Tree := .output (actionOf .lam .dupNeg false) 3 t52 t53
  let t55 : Tree := .output (actionOf .lam .dupNeg false) 0 t14 t43
  let t56 : Tree := .output (actionOf .lapp .dupNeg false) 0 t15 t7
  let t57 : Tree := .output (actionOf .lapp .dupNeg false) 3 t9 t4
  let t58 : Tree := .output (actionOf .lapp .dupNeg false) 3 t56 t57
  let t59 : Tree := .output (actionOf .lam .dupNeg false) 2 t55 t58
  let t60 : Tree := .output (actionOf .lam .dupNeg false) 0 t19 t45
  let t61 : Tree := .output (actionOf .lam .dupNeg false) 3 t55 t58
  let t62 : Tree := .output (actionOf .lam .dupNeg false) 3 t60 t61
  let t63 : Tree := .output (actionOf .lapp .dupNeg false) 2 t15 t7
  let t64 : Tree := .output (actionOf .dupPos .dupNeg false) 3 t38 t63
  let t65 : Tree := .output (actionOf .lapp .dupNeg false) 2 t48 t49
  let t66 : Tree := .output (actionOf .dupPos .dupNeg false) 2 t38 t63
  let t67 : Tree := .output (actionOf .lapp .dupNeg false) 2 t56 t57
  let t68 : Tree := .output (actionOf .lam .dupNeg false) 3 t19 t7
  let t69 : Tree := .output (actionOf .dupPos .dupNeg false) 3 t38 t68
  let t70 : Tree := .output (actionOf .lam .dupNeg false) 1 t19 t7
  let t71 : Tree := .output (actionOf .lam .dupNeg false) 3 t70 t49
  let t72 : Tree := .output (actionOf .dupPos .dupNeg false) 2 t38 t68
  let t73 : Tree := .output (actionOf .lam .dupNeg false) 0 t19 t7
  let t74 : Tree := .output (actionOf .lam .dupNeg false) 3 t73 t57
  match c with
  | (false,false,false) => [(some (t6,t7),false), (some (t8,t11),true), (some (t12,t13),true), (some (t18,t21),true), (some (t26,t29),true), (some (t34,t37),true), (some (t38,t39),true)]
  | (false,false,true) => [(some (t6,t7),false), (some (t8,t11),true), (some (t12,t13),true), (some (t38,t40),true)]
  | (false,true,false) => [(some (t6,t7),false), (some (t41,t10),true), (some (t8,t42),true), (some (t18,t21),true), (some (t26,t29),true), (some (t34,t37),true), (some (t38,t39),true)]
  | (false,true,true) => [(some (t6,t7),false), (some (t41,t10),true), (some (t8,t42),true), (some (t38,t40),true)]
  | (true,false,false) => [(some (t44,t46),true), (some (t51,t54),true), (some (t59,t62),true), (some (t38,t63),false), (some (t64,t65),true), (some (t66,t67),true)]
  | (true,false,true) => [(some (t38,t68),false), (some (t69,t71),true), (some (t72,t74),true)]
  | (true,true,false) => [(some (t44,t46),true), (some (t38,t63),false), (some (t66,t4),true)]
  | (true,true,true) => [(some (t38,t68),false), (some (t72,t4),true)]

def nativeTable (c : Core) : List (Option Key × Bool) :=
  ((finish (representative c)).map entries).getD []

set_option maxHeartbeats 0 in
theorem table_properties (c : Core) :
    (table c).length = fanCount c ∧ (table c).countP (fun e => !e.2) = 1 ∧
      (table c).all (fun e => e.1.isSome) = true := by
  rcases c with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> decide +kernel

end S8S10.PortOrigin.GatePlacementCoverage
