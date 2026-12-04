# β 读回的环境改名：范围与复验

`S8S10.NativeBetaEnvironmentRename` 提供成功读回的环境输运；
`S8S10.NativeBetaEnvironmentWitness` 给出两个固定编译回归。
它们保持为独立模块，不加入 `S8S10.lean` 或 `S8S10.Foundation`。

## 通用结论与前提

`LookupMap Γ Δ ρ` 要求每个成功的 first-index 查找满足
`Γ.idxOf? n = some i → Δ.idxOf? n = some (ρ i)`。
`read_rename` 从这个关系及 `readAt g fuel Γ e = some t` 推出
`readAt g fuel Δ e = some (t.rename ρ)`；图、入口和 fuel 不变。
lambda 分支用 `liftRename`，所以局部绑定变量不随自由变量一起移动。
这是单向成功读取结论，不保证失败读取或反向读取等价，也不要求环境 Nodup。

`read_weaken` 在 `∀ n ∈ Γ, n ∉ Ξ` 下把读取弱化到 `Ξ ++ Γ`，
自由索引加 `Ξ.length`。`[1]` 前再加 `[1]` 的反例同时在 lookup 和实际
编译 identity 的 body 读回上验证，排除了无 freshness 的统一偏移。

`transfer_rename` 先使用既有 β 的同环境 `read_transfer`，再改名成功读取。
它保留良构网、活动 LAM/APP、旧网 `ReadSafe` 和第一条物理线的输运前提。
`argument_at_use_weaken` 进一步连接负 fan binder 路径和实际 β 接缝。
这些定理不以目标读回为假设。

## 固定嵌套 β 回归

全 APP 编译 `λy.(λw.w)((λx.λz.(((z x) x) y)) y)`，以及将实参 y
换成 `λq.q y` 的变式。两例均检查相继的真实原生 β `(3,2)`、`(5,4)`。
第一例叶子索引从 `0,1,1,2` 变为 `0,1,1,1`；第二例插入到 z 下的
实参从 `λ.(0 1)` 变为 `λ.(0 2)`。`root_read` 用通用输运引理和实际
局部 view 组合出第二次 β 之后的根读回；它不是全网 halt 定理。

既有外变量 y 在回归中先从小环境 `[y]` 读取，再输运并弱化。
尚未证明任意残余 body 都自动提供这种小环境读取，也没有一般删除中间
binder 的环境定理。任意残余的支撑恢复、完整替换不变量和共享重访仍待证明。
本工作不扩大 `NativeCheckpointCoverage.covered`，不闭合参考义务②。

## 固定工具链复跑

使用 `lean-toolchain` 指定的 Lean 4.24.0：

```sh
python3 scripts/verify.py modules S8S10.NativeBetaEnvironmentRename S8S10.NativeBetaEnvironmentWitness
python3 scripts/verify.py audit
```

无 Elan 时，两条命令均加 `--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`。
默认清单保留原 26 项，仅新增 `read_rename`、`transfer_rename`、`Witness.root_read`
三项。审计范围限于清单声明的传递公理；目标构建与审计均不代表全库通过。
