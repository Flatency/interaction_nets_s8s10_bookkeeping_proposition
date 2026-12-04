# 固定 ANN-last 的实际保留键

本补充承接 `ANN_READ_CORRIDOR.md` 的固定例。`NativeAnnLastRetained`
调用原名 `NativeRetainedFanNames.labelKey`，从当前状态的实际 producer
历史解码每个被访问节点的 key，不再为 reader 配置显式 `Unit` 单键。

`keys` 对复制后、左 β 后、右 β 后三张图分别证明：正 fan 14 与负 fan 15
都得到 `some (.input (.site [.body,.body,.body,.fn] (.fork [])))`。
这是源项中 x binder 的编译 fork；不是以两端相等为假设，也不是两端均为
`none` 的空洞相等。这个结论不负责选择 ANN。

`initial_read` 和 `checkpoints` 以内核归约检查实际带键根读取（fuel 40）：

| 状态 | 源项中最外层 `λf a b` 之下的结果 |
| --- | --- |
| 初态 | `(λx. f (x a) (x b)) (λz.z)` |
| 第一 β 后 | `f ((λz.z) a) ((λz.z) b)` |
| λ 复制后 | `f ((λz.z) a) ((λz.z) b)` |
| 左 β 后 | `f a ((λz.z) b)` |
| 右 β 后 | `f a b` |
| ANN 后 | `f a b` |

`source_reduces` 直接组合原有三条源 β 证明，独立于 reader 得到各值的源规约；
`checkpoint_conversion` 得到相应 β 商中的相等。实际五条 `RefFire` 链以及
三个中间图对任意 fuel 的普通读回失败，仍由 `NativeAnnLastWitness` 提供。

`NativeAnnLastSource` 另检查第一次源 β 的 development：两条对角格各有具体
变量—binder 词法见证，交叉格为明确的空表。既有 `Lineage.answer` 唯一返回
ANN，完整五步可由 `Lineage.replay` 重放，并导出 `Lineage.Justified` 步链。
这是既有 source-row 接口的结果，尚未导出 `CompletePortLamping.sourceReports`
或 `CompleteKeyReference` 的一般公共报告契约。

## 依赖分层与边界

三个小 core 原样承载原来的定义，旧文件导入 core，原命名空间与声明名保留：

- `CompleteMeetingKeysCore`：`Key`、`vertex`、`key`。
- `LampingReadbackKeyCore`：`nativeFan`、`ForkKey`、`fork`。
- `NativeRetainedFanNamesCore`：`record`、`key`、`labelKey`。

这让实际 retained-key 目标构建只需 53 个任务；没有另造一份同名近似模型。
原 `CompleteMeetingKeys`、`LampingReadbackConstruction`、`NativeRetainedFanNames`
的重型证明入口在本次工作中未完成重建。抽取块已逐字核对，但这不代替这些旧入口
的构建检查；尤其本补充不新增 `ScopedReferenceReading.reading.denotes` 定理。

本结果仅覆盖这一闭源项、all-APP 编译及指定 ANN-last 调度。未证明任意可允许
有限前缀、其他调度、一般 COMM、任意实际 ANN 的全根双向保持或全称义务②。
旧 `covered` 条件、总入口与 workflows 均未改动。

## 复验

```sh
python3 scripts/verify.py modules S8S10.NativeAnnLastRetained S8S10.NativeAnnLastSource
python3 scripts/verify.py audit
```

使用固定 Lean 4.24.0；无 Elan 时添加
`--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`。
默认清单从 44 项增至 58 项，新增 14 条均受 `sorryAx` 拒绝检查。
此次目标模块与默认审计通过，公理不超出 `propext`、`Classical.choice`、`Quot.sound`。
这不是全库构建通过的声明。

`ann_root_equiv` 将实际恢复出的相同非空 key 接到一般整根传递定理，
而不是只比较定长 fuel 下的预期输出。
