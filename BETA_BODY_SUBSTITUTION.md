# 有限 body 读取树上的替换：范围与复跑

`NativeBetaBodySubstitution` 沿旧 `DemandTransparentRead.readAt` 的变量、
lambda、应用和透明跳转规则归纳；`NativeBetaBodySubstitutionWitness`
复用两条既有编译轨迹。它们保持独立模块，默认入口不变。

## 结论及局部条件

`read_substitute` 从旧环境 `locals ++ i :: Γ` 中成功读出的 t，导出实际 β
之后在 `locals ++ Γ` 中读取 `t.substitute (replacement a locals.length)`。
`replacement` 是既有源替换函数的逐层 `liftSubst`；locals=[] 的
`body_instantiate` 直接得到 `t.instantiate a`。输出读取 fuel 为存在量。

前提是良构网、活动 LAM×APP、旧实参的成功读取与 `ReadSafe`、初始局部
环境相对 Γ 的 freshness、旧树上的可执行 `supported`，以及根的局部接线
接口 `RootLink`。检查只使用旧 view、mate、label 和 first-index 查找：
普通层保留当前 mate 与递归入口；选中删除帧的变量使用存活 seam 入口；
lambda 检查新 binder 不在 Γ。重复环境 ID 由 first-index 处理，不要求 Nodup。

`retained_link` 从这些旧条件自动导出递归接线；`body_link` 从旧 APP result
线通过实际 seam 导出移动根的接线。未选中变量降索引，选中变量用真实
binder 线、β seam 与实参弱化。没有目标读回或整个共享不变量作为假设。
条件是充分的，未声称必要或已证明所有编译可达残余自动满足它们。

两个固定全 APP 编译例均沿真实 `(3,2)`、`(5,4)` 执行，实参分别为 y 与
`λq.q y`。每例以一次 `body_instantiate` 得到整棵 body 的结果；`root_read`
只补外层 lambda 和 demand 包裹，不重复手拼应用、fan 或变量树，也不调用
#11 的旧根读回证明。lambda 实参插入 z 下时读作 `λ.(0 2)`。

## 与已有直连 identity 覆盖的关系

`selected_root_rejected` 仅说明本检查器拒绝“选中根本身位于被删 LAM body
口”的直接 identity 入口。**这不是新语义反例，也不是仓库全局覆盖缺口。**
既有 [IdentityBetaContext.splice](S8S10/IdentityBetaContext.lean) 已证明双 seam
接线；[NativeResidualBeta.identity_at](S8S10/NativeResidualBetaIdentity.lean)
和 [root_trace](S8S10/NativeResidualBetaTrace.lean) 已提供对应的读取与源归约
输运；[NativeCheckpointCoverage](S8S10/NativeCheckpointCoverage.lean) 接受
`directIdentity` 分支。后续可将本结构接口与既有分支统一。

本补丁未消除任意编译残余的支撑/freshness 义务，未建立完整共享不变量，
不扩大 `NativeCheckpointCoverage.covered`，不闭合参考义务②。

## Lean 4.24.0 复跑

```sh
python3 scripts/verify.py modules S8S10.NativeBetaBodySubstitution S8S10.NativeBetaBodySubstitutionWitness
python3 scripts/verify.py audit
```

无 Elan 时均加 `--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`。
默认审计保留原 32 项，仅加 `read_substitute` 和 `Witness.root_read` 两项；
白名单复跑可使用 [binder 删除说明](BETA_BINDER_DELETION.md) 中读取当前默认
清单的脚本。目标构建及清单的传递公理审计均不代表全库构建通过。
