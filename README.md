# S8S10 交互网 Bookkeeping 的 Lean 规格

> **由人工智能生成，有待人工审阅。**
>
> AI-generated, pending human review.

本项目用 Lean 形式化一个关于 S8S10 交互网的研究问题。对于支持无类型 λ 演算、保留原生 `LAM` 和 `DUP` 的网，是否存在局部 bookkeeping 方案，使任意原生活动对调度下的停机结果都符合源项语义，并达到给定的交互开销界？

## 公共规格

- **配对。** 从词法绑定和有限复制历史解释 `DUP+ × DUP−` 相遇的四个辅助口，给出 ANN 或 COMM 所需的语义证据。
- **调度与读回。** 对每种 `APP/LAPP` 标注，任意获准调度若全网停机，根观察须读出源项的 β 正规形。终图可保留 fan 的产生信息。对全 `LAPP` 加根 `NFRC−` 的保守翻译，有源正规形时还要求全网可停机。
- **成本。** 参考网免费取得配对答案，每次结构交互照常计数，包含垃圾中的交互。局部方案允许在线上增设管理节点。新增节点和管理交互均计入参数化成本界。

## 当前证明状态

Lean 已表述 `HasBookkeeping` 和 `MeetsSpec`，并验证了参考契约的等价条件及若干类轨迹的语义对应。选定参考语义尚有四项全称证明要完成。任意可达 fan 相遇的四口报告须完整且一致。普通可读终图须与源项 β 可转换。其余终图须能完成正确的作用域读回。保守翻译的停机可达性须沿任意闭源项的逆标准 β 步传递。局部方案的存在性及其成本界是这个规格提出的研究命题。

[四项证明义务](S8S10/NativeReferenceCoverage.lean) · [停机与换序定理](S8S10/NativeCheckpointCoverage.lean)

### 新增全称闭合、混合标注反例与标注三分法

- **全 `LAPP` 无条件 `O1–O4` 与物理机闭合（正规化与发散闭项）：** [AllLAPPGrandSlam.lean](S8S10/AllLAPPGrandSlam.lean) 对**全体闭 UTLC 项**（含正规化项与发散项）在保守 `allLAPP` 标注下无条件证明了 `FrontCopyFanHistory.compareRequests` 的全局汇合（`O1`）、无条件展开封闭性与完备性（`O4`）、最左最外 β 步守恒（`betaCount fs = loSteps`）与停机等价于正规化（`Halts ↔ ∃ v, t.NormalFormOf v`）、全部四种终态观察器（`bareReferenceObservation`、`fanObservation`、`FrontCopyRefinement.observation`、`reading.observe retained`）的 `O2 + O3` 闭合，以及物理机 `FrontCopyMachine.implementation` 的零管理开销全调度正确性。
- **混合标注上标量 `withScopes` 的 `T5` 反驳与按扇键 `maskRead` 修复：** [MixedPlacementMaskRead.lean](S8S10/MixedPlacementMaskRead.lean) 构造了闭强正规反例 `T5 := λa. λb. λc. c ((λf. f (f b)) (λy. b (λz. (a (z z)) y)))`，其在全 `APP` 标注下经 24 步无 fan 配对轨迹停机，对任意报告关系 `D` 均满足 `Halt D (fun _ => true) T5 fsT5 zT5`，但 `∀ v, ¬ reading.denotes (retained zT5) v`，从而反驳了任意 `D` 下的通用 `Contract D (reading.observe retained)` 与 `O3` 条款；同时以 `T3` 与 `T5` 严格分离了四层读回谱系（`ReadsRoot < stackRead < withScopes < maskRead`），并证明按 `(λ, key)` 掩码的 `maskRead` 在 `T5` 上正确读回正规形，以及 `allTrue` 盆地对全部 26 条原生规则的无条件封闭性。
- **`allAPP` / `allLAPP` / `mixedArgGate` 标注三分法：** [PlacementTrichotomy.lean](S8S10/PlacementTrichotomy.lean) 证明了任意标注上的全局 `O1` 汇合、仿射闭项上的全标注一致、在 `D^n I` 上 `allAPP`（线性 `4n + 2` 步）相对 `allLAPP`（指数 `12·2^n - 6n - 10` 步）的指数级共享加速、全 `APP` 违反展开封闭性（`allAPP_not_expansionClosed`），以及参数族 `K (D^n I) Ω` 上的三向三分法（`allAPP` 发散、`allLAPP` 指数停机、`mixedArgGate` 线性停机）。

## 阅读入口

- [BK 公共规格与量词](BK公共规格.md)
- [与 Lamping 规则、路径和读回的对应](Lamping与BK规格.md)
- [Lean 研究命题 `HasBookkeeping`](S8S10/ClassicalReferenceSpecification.lean)
- [候选机器的语义和成本条件 `MeetsSpec`](S8S10/Problem.lean)

## 候选机的前缀成本证书

[PrefixCostCertificate.lean](S8S10/PrefixCostCertificate.lean) 为已有的
`CostBound` 提供一个充分条件。给每个可达物理图指定一个仅用于证明的非负势能。
初始预算支付初始管理节点和初始势能；每次物理交互支付一步及其新建的全部
管理节点，只有提交原生交互的步骤才获得固定额度。逐步验证这一不等式即可：

- 对每个有限前缀（包括发散输入的前缀）按已提交的原生步数计费；结合候选机的 `Refinement`，该步数等于实际投影到参考网的结构步数；
- 排除从可达状态起无限运行却再无原生提交的纯管理循环；
- 结合候选机的 `Refinement` 推出原有的停机 `CostBound`，并在初始预算线性时推出 `LinearAmortized`。

证书不是候选算法，不证明参考机正确，不计标签位数或规则内部算术成本。
只检查本模块及依赖可运行：

```sh
lake build +S8S10.PrefixCostCertificate
```

## 构建

用 Elan 管理 Lean 工具链。在克隆后的仓库根目录运行以下命令。

```sh
lake build
```

工具链固定为 Lean 4.24.0。Lake 按清单获取固定提交的 Flatency 形式化库。[工具链](lean-toolchain) · [依赖清单](lake-manifest.json) · [上游 Lamping 形式化](https://github.com/Flatency/lamping-formalization/tree/935e193d1eda846c580f21f1b288277bb18d9d61)

本次发布供公开查阅，开源许可待定。
