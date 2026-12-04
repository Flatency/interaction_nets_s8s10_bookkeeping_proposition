# 同键 ANN 的局部通行与普通读回空档

`S8S10.NativeAnnCorridor` 使用原有 `NativeBalancedFanRead.rawRead`：同键负
fan 辅口进入时压入支路，经过主口对后从正 fan 取出同一支路，并恢复原栈。
若出口经一个交叉的内部辅助线再进入另一支路，四次读取跳转后仍恢复原栈。

`S8S10.NativeAnnSplice.direct` 和 `crossed` 用 `ContractWirePath.hasWire_iff`
在任意良构外部网中证明实际 ANN patch 安装了对应的外部线；后一结论连接不同
支路的外端。它们不根据键相等选择 ANN。`installed_move` 将已安装的物理线和
旧出口的下一层读取相连，幸存节点的键一致性是显式前提。`NativeReadCorridorTransfer` 把逐层证书提升到整个读取：缩短路径不增加 fuel，
反向展开至多用 `(bound+1)·fuel`。证书只约束实际读层、后继及可跳过的有界路径，
不包含任何预设的读取结果。`NativeAnnLastTransfer.root_equiv` 在实际末次 ANN 上
制成该证书；对任意键赋值（只要求相遇两端同键）、初始栈和读出项证明双向保留。
`NativeAnnLayerAdapter.fire_root_equiv` 推广到任意实际 ANN：给定接触两端同键及
幸存节点键不变，良构性和物理接线自动导出逐层证书。旧 reader 穿过 0、2 或 4 个
透明 hop；反向展开的 fuel 因子至多 5。
`fire_actual_root_equiv` 从真实交互的 producer 历史推出幸存键不变，不再要求调用方提供它。
对于任意真实规则，`labelKey_survives` 都保持旧幸存节点的键。通用的公共配对同键证明及全轨迹经典投影仍开放。

固定 ANN-last 见证从闭项 `λf.λa.λb.(λx. f (x a) (x b)) (λz.z)` 编译，
经过真实的 β、λ 复制、β、β、ANN。复制后到 ANN 前，三张图在任意 fuel 下的
普通根读回均失败；同一执行中的带键 reader 读出六个精确检查点，末态为
`λf.λa.λb.f a b`。该固定例用显式的单键注解，不能据此认定公共产生键
翻译或公共配对报告已经通过认证。

执行定义原样移到 `FanContextCore`、`NativeKeyedReadCore`，既有观察名称和
原入口仍保留。分层让新增证明不依赖上游 adequacy 和重型历史证书；旧 adequacy
链的完整重构验证与新增模块的检查是两件事。

## 验证

使用仓库指定的 Lean 4.24.0：

```sh
python3 scripts/verify.py modules S8S10.NativeAnnLastKeyed S8S10.NativeAnnLastTransfer S8S10.NativeAnnLayerAdapter
python3 scripts/verify.py audit
```

无 Elan 时加 `--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`。
默认审计检查本文件及实际产生键补充的核心入口。目标模块通过不代表全库通过，原 `covered` 和全称义务均未修改。
