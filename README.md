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

## 阅读入口

- [BK 公共规格与量词](BK公共规格.md)
- [与 Lamping 规则、路径和读回的对应](Lamping与BK规格.md)
- [Lean 研究命题 `HasBookkeeping`](S8S10/ClassicalReferenceSpecification.lean)
- [候选机器的语义和成本条件 `MeetsSpec`](S8S10/Problem.lean)
- [真实 λ 复制的局部读取边界](LAM_COPY_LOCAL.md)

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
