# 编译初态的根索引观察基例

`NativeOrdinaryAGInitial` 基于 #16 的端点接口，适用于任意闭项 t 和任意
`Placement A`（各应用位置任意选择 APP/LAPP）。它只新增可调用适配，未重证编译器。

- `matching` 直接复用 `AG.encode_closed_matches`，处理 initLabels 的擦除等式，
  得到端点接口所用**实际 AG 初图**的 matching，不替换该图。
- `read_shape_iff` 从实际 `DemandTransparentRead.ReadsRoot (compileRoot A t) v`
  得到每个语法地址 p、索引形状 s 的精确等价：AG 初图在 p 有 `Shape s`，当且仅当
  `encode v` 在 p 的子项具有该 `syntaxShape`。变量的 de Bruijn 下标保留。
- `of_read` 为任意成功的初态原生根读取给出同一 AG 初图的空 schema 轨迹及
  `NativeOrdinaryAGEndpoint.Observations`，可直接接入 #16 的端点定理。
- `compiled` 复用 `compile_at_bound`，在 `fuelBound (compileRoot A t) + 1` 处给出
  原生实际读取 t、AG 零步轨迹和根逐地址观察。调用方不提供读取/观察证书。

原库已有 `compile_at_bound/compile_iff` 和 `AG.encode_closed_matches`；本模块
通过实际 `shape_iff` 组合它们，不做项枚举，也不复制这些接口或证明。

## 这个基例没有提供什么

根读取值相等不是完整路径耦合。这里的 `Shape` 在每个语法地址断言某个实际 AG
`RootAccess` 及其索引观察；原生侧则是完整根读取的输出。没有给出原生每条物理路径
到 AG access 的映射，也未指定该映射如何作用于中间游标、控制上下文或 fan 分支栈。
AG 既有初图 matching 的结构性质只属于 AG 一侧，不能自动成为跨实现耦合。

因此，本片只初始化根逐地址观察条件。未来 κ 若要求四口/辅助口入口与出口的对应、
跨控制路径的接续、栈/上下文保持、共享与产生键一致，以及获准重写后的保持性，仍须
分别定义并证明。本片不构造这些数据，不证明任意 native→AG 轨迹模拟，不跨越普通
读取不可读区间，也不闭合参考义务②。

## 复验

```sh
python3 scripts/verify.py modules S8S10.NativeOrdinaryAGInitial
python3 scripts/verify.py audit
```

使用仓库固定 Lean 4.24.0；无 Elan 时加
`--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`。
默认库入口未改。编译基例加入后默认清单为 37 项；下面的保持性适配另加入四项。
指定模块通过不代表兼容旧重入口或全库构建通过。

## 同一 AG 图上的控制轨迹保持性

`NativeOrdinaryAGStutter.observed_iff` 将现有 demand skeleton 定理用于任意有限
`shapePreserving` 轨迹：成功的原生普通根读回前后相同，其逐地址观察留在同一张
实际 AG 图上，不走额外 AG 步。该原生条件由实际 `RefFire` 帧上的组合子标签判定。
`nfrc_observed_iff` 给出真实 NFRC⁺×NFRC⁻ 消去这个单步实例，并单独核对实际规则的
空节点、一根接线的 RHS，而不是另造控制语义。

`compiled_trace` 把保持性接到任意闭项和任意 APP/LAPP 标记的编译起点。从
任意符合该标签条件的有限原生轨迹直接得到终点读数、AG 零步轨迹和全部有效地址
的 AG 观察。它不以终点读回为前提。其范围不包含改变语法骨架的 β 或一般复制，
也没有建立普通根不可读时的部分地址、物理游标或分支栈对应。

```sh
python3 scripts/verify.py modules S8S10.NativeOrdinaryAGStutter
python3 scripts/verify.py audit
```
