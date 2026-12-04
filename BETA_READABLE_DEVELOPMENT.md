# 可读残图上的非直连 β 与源项规约

`NativeBetaReadableDevelopment.root_develop` 从良构图上的一次成功旧根读回和实际非直连 LAM × APP，推出拼接后的根读回及源项的 `Schedule.Steps Term.Beta`。展开树的出现次数决定源 β 步数；不是简单地数物理交互。证明从旧读取派生支撑、词法祖先、新鲜性和实参安全性，不要求调用方给出目标读回或支撑证书。

`compiled_frames` 从闭项的编译初态出发，覆盖帧检查通过的任意有限非直连 β-only `RefFire` 轨迹，给出源 β 路径与终态根读回。这里非直连指被收缩的 LAM 的 binder 口未直接连到 body 口。两条固定的真实编译轨迹验证第二个物理 β 分别对应零次、两次源 β；终态读取使用通用定理推出。

直接 identity β 已有独立证明。此模块不处理复制导致的普通读回间断、任意规则混合轨迹或全网停机，不修改 `NativeCheckpointCoverage.covered`。没有把独立有限判据复刻当成原覆盖模块的验证：旧入口的一次适配尝试在其现有依赖 `NestedProjectionMeeting` 的进程退出 137 后未验证，适配不包含在此提交。默认入口不变。

## 验证

用 `lean-toolchain` 中指定的 Lean 4.24.0：

```sh
python3 scripts/verify.py modules S8S10.NativeBetaSupportInference S8S10.NativeBetaScopeHistory S8S10.NativeBetaReadableDevelopment S8S10.NativeBetaMultiplicityWitness
python3 scripts/verify.py audit
```

没有 Elan 时为两条命令添加 `--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`。默认公理审计由 34 项增为 37 项。以上是目标模块与声明清单检查，不是全库构建。
