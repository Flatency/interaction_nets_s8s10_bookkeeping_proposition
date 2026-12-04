# Lamping 如何用于 S8S10 的 BK 规格

> **由人工智能生成，有待人工审阅。**

## 从经典共享图转到 S8S10

《The Optimal Implementation of Functional Programming Languages》对 fan 配对、绑定和读回有各自的定理。它们的图域是从书中 λ 编码可达的共享图。把这些定理用于 S8S10，可以分别验证以下三个对应。书中页码按正文印刷页计。

| 对应 | 直接使用的经典结果 | 原生转换已经证明到哪里 |
| --- | --- | --- |
| fan 相遇 | 定理 6.6.4（p.220）考察两主口之间那条边的祖先路径。推论 6.6.5 给出同源性的必要条件。Flatency 的调度器从两端的索引算出规则及方向。 | 对两侧已经对应的 COMM、λ 复制和普通 APP 复制，实际重写产生的四个子节点可按父节点和输出支路逐对识别。沿有限轨迹也能继续追踪。由其中一个经典 fan 的主口可沿透明线找到对端，再应用经典四口路径定理。要覆盖每一个可达原生相遇，仍须建立两侧运行的对应，并把经典通行路径与源出现的绑定相连。[子节点与物理接线](S8S10/NativeFanResidualMatch.lean) · [沿有限历史识别](S8S10/NativeFanResidualMatchHistory.lean) · [主口间的路线](S8S10/NativeFanResidualMatchContact.lean) |
| 终图到源绑定 | 定义 3.5.13、定理 3.5.15（pp.68、70）用根访问和变量绑定把图与 β 可达源项关联。Flatency 实现了这套匹配关系和读回机。 | 在原生线上按真实产生键经过正负 fan 的一次成功读取，现在能直接构造 Flatency 机器的执行。沿匹配的、可嵌套的 fan 路径，执行恢复整个 AG 上下文，变量仍能取得其词法下标。在能重建源 β 轨迹的那部分调度，两条任意顺序的停机读数已证相等。其余停机上，带键读取若成功，只余正规性与源 β 转换，若失败仍需证明某次完整作用域读取成功。[带键路径与词法绑定](S8S10/NativeBalancedFanRead.lean) · [原线上执行](S8S10/NativeBalancedFanReadProjection.lean) · [终图对应](S8S10/NativeReferenceCoverage.lean) |
| 保守编译到全网停机 | 定理 5.3.27、5.6.3（pp.127、147）给出源标准化和有正规形时的 needed 终止。Flatency 的证明产出到达根正规形的经典图轨迹。书中 §3.3（p.49）的垃圾节点没有操作效果。 | 首次物理 β 在任意源位置作捕获避免替换。已有共享时，绑定口直接连到主体的后继 β 可逐次重放。断开垃圾中的任何交互都完整保留带键根分量。保守停机见证现在只需到达全网只剩擦除红式、或整网无 fan 的状态。后者允许 β 继续发生，每条极大后缀都在当前节点数的六倍以内。一般非仿射共享项的源逆标准步如何恢复这样的前缀仍待证。[共享 β 的重放](S8S10/NativeResidualBetaIdentity.lean) · [带键根分量](S8S10/NativeResidualBetaGarbage.lean) · [保守停机与逆标准步](S8S10/NativeFanFreeCleanup.lean) |

在 LAPP 的返回口进行复制时，经典 APP 的同一逻辑端口是辅助口。这里直接沿实际接线比较访问。复制前先写 fan 分支再进入函数或参数，复制后先进入对应的 LAPP 副本，再经子口的 fan 写入同一分支。对任意初始上下文，这两条访问有相同的源方向、边界端口和末端上下文，当且仅当该子口继承请求的层号。LAM 复制则把同一分支的体和绑定口接到同一个物理 λ。[冻结应用和 λ 复制的路径证明](S8S10/NativeSharingAccess.lean)

在经典规则和原生规则确实对应的地方，还可直接搬用路径定理。对 COMM、普通 APP 复制、LAM 复制，在原生输出片段任选一条合法路径，其输入片段上都有一条祖先路径，连接相同的两个物理边界口并保留两端上下文。证明先由端口双射把物理路径还原为经典路径，调用 Flatency 的 `fanAction_local_ancestor`，再沿真实接线转回。[任意原生局部路径的祖先](S8S10/NativeClassicalPaths.lean)

“每个原生 fan 恰好对应一个经典 fan”会给规格增加条件。对于编译初图，`one_site_iff` 证明，一个原生分叉的所有跨组使用对都落到同一经典 fan 地址，当且仅当两组使用完整落在同一个源应用的函数侧和参数侧，允许两侧交换。公共规格可以逐对记录经典路径，再按四个实际端口汇总。只要能解释全部绑定，无须额外证明节点一一对应。[单一经典地址的精确条件](S8S10/NativeFanOriginAddress.lean)

`compare_meeting` 把这一点用于有限历史。给定一次真实原生相遇和一段同源的经典规约，它从原生两端各自的产生树找出初始共享位置，再列出经典轨迹中两端分别来自这两组位置的实际相遇。名单中的每一项都有具体的产生步骤、两个动态副本的来历和可核验的四口路径。只按初始位置筛选时，名单可以为空，也可能包含同一对来源在不同时间发生的交互。要据此给当前原生相遇选 ANN 或 COMM，尚须证明哪一段经典访问保留了这四个原生端口的绑定。[有限轨迹的相遇筛选](S8S10/NativeFanDynamicEncounters.lean)

对两类闭根红式，当前相遇也已完成对应。设 `b` 至少两次使用 `x`。在全 LAPP 翻译的 `(λx.b) (λz.z)` 上，同一请求产生的绑定口和体口只支持对角线，第四步执行 ANN。若操作数为 `λy.c` 且 `c` 至少两次使用 `y`，内外两组使用的四种组合都有实际的经典绑定路径，第四步执行 COMM。两条定理使用同一份从原生历史和端口取得四格的读法，可以取任意后备 oracle。两个函数体都无须正规化。[四口结果与两条实际规约](S8S10/NativeFanCrossing.lean)

首个物理 β 可以发生在外层 λ 之下。对于未被消去的变量和绑定者，证明沿实际负 fan 树恢复 de Bruijn 索引。若被代入的实参本身是变量，还能从源地址的词法环境中取出外层 λ，证明替换后的每个幸存使用读到该 λ。任意开放复合实参的整项读取，以及把这种对应沿后续 β 反复使用，仍是保守标准化的原生部分。[保留和拼接的绑定路径](S8S10/NativeFirstBetaProgress.lean) · [由源地址找回外层绑定](S8S10/NativeStandardSemanticCorrespondence.lean)

这些对应可以按规则证明。给出编译初图之间的关系，每个原生步都能在同一条经典前缀后接零或多个图步，再证明只要经典图还能从根看到 β 红式，原生网就仍有活动对。`terminal_of_projection` 据此从任意原生停机推出同源经典图已根正规。随后只需在这两张图之间传递地址观察。[有限前缀投影](S8S10/LampingReferenceFactor.lean) · [由原生停机获得经典端点](S8S10/ClassicalReferenceSpecification.lean)

Gonthier–Abadi–Lévy 在 §5.2–5.4 也明确从 λ 项初图得到的有效图出发，给出上下文语义及读回正确性。Lambdascope 2004 的 §§3–5 可供对照具体索引和解共享规则，§6 将正确性证明留待别处。Δ-Nets 把剩余共享转换成可读回的形状。处理完整 λ 演算的 ΔK 网时，论文第 4 节给出了含规范化操作的全局偏序。S8S10 允许任意原生活动对先行，因此保守完备性须按上表的原生停机条件转接。[GAL 原文](https://pauillac.inria.fr/~levy/pubs/92popl.pdf#page=11) · [Lambdascope 原文](https://webdoc.sub.gwdg.de/ebook/serien/ah/AIB/2004-03.pdf#page=95) · [Δ-Nets 第 4 节](https://arxiv.org/html/2505.20314v1#S4)

## 早期端口解释和读回器的适用范围

固定 `EagerCopyPortConstruction.ports` 的确认报告，并把终态观察取为“存在燃料使 `retainedRead` 成功”。这两个选择具体化了公共规格里的三个条件。两个闭项就能分别否定全部三条。[三条条件与公共规格的等价式](S8S10/RetainedReferenceContract.lean) · [三条否定定理](S8S10/ReferenceVerdicts.lean)

- **相遇覆盖**。令 `I = λz.z`。全 LAPP 的 `(λx.(x x) x) I` 经过需求旋转、β 和一次 λ 复制后，复制产生的两个 fan 相遇。对任意源历史，现有端口解释在四个辅助口上都返回缺失。按三个源使用位置的分组追踪绑定，两个对角格分别有一条和两条绑定，两个交叉格为空，该处应当 ANN。采用这个扩展后，该项全部八种标注下的每条极大调度都在十二步以内停机并读到 `I`。[可达相遇](S8S10/ReferenceCoverageVerdict.lean) · [分组证据和任意调度](S8S10/ReferenceGroupedCopyRepair.lean)
- **保守停机**。同一项的第一步标准 β 得到 `(I I) I`。这个归约项对任意端口读法都能全网停机，Flatency 的 needed 求值也给原项算出 `I`。若原项有一条获准的全网停机轨迹，已有的换序定理会为三步前缀上等待的相遇给出报告，与四口缺失矛盾。因此任意调度都无法让该参考编译全网停机。[保守停机与单步逆 β 的反例](S8S10/ReferenceFrozenVerdict.lean)
- **终态读回**。在外层 `λh` 下令 `F = λz.h (λw.w z)`。全 APP 的 `λh.(λx.x x) F` 经过 14 次普通交互后全网停止。源正规形里有两层动态的 `λw`，两层在图上共用一个 λ 节点。当前转译把 λ 的层级置零，Flatency 读到变量时保留下标 0 和 2 两个候选，报告 `ambiguousBinder`。确定性排除了任何燃料取得成功的可能。在导致歧义的 λ 上，允许上游机器比较已有的全部 fan 层，重读同一张图就能选中源绑定的内层 `w`，读出完整正规形。这项修正已经对该编译的每条极大调度核实。[实际停机轨迹、失败游标与绑定地址](S8S10/ReferenceReadbackVerdict.lean) · [同图重读](S8S10/ReferenceBinderScope.lean)

## 直接由 Flatency 构造的实例与传递定理

在发散项 Ω 上，S8S10 的第七步前缀暴露第一个 fan/fan 相遇。从这个原生状态出发，可以有限枚举源 β 历史和 AG 的实际物理步。深度分别取 1 和 2，搜索取得根部 β 和一次 fan 对 λ 的作用。Ω 收缩前后的裸项相同。带标记的投影进一步核实，这个 AG 红式对应本次源展开的根地址。对每一对辅助口以及任意变量和 λ 地址，Lean 证明了物理路径成立当且仅当这两个地址就是该格的源出现。四格都有绑定，因而原生相遇允许 COMM，AG 也具有相应的改写。搜索的输入只有原生相遇与预算。[物理端口与源出现](S8S10/LampingPortConstruction.lean)

原型读回器 `retainedRead` 从保留产生历史的图商出发，给根连通分量编号，按实际接线和 fan 的产生槽构造 `AG.Readback.ExecutableNet`，然后调用上游执行器。一个成功的地址查询带有上游真实游标，每一段都对应转译分量中的线。对任意闭项、标注、原生 oracle 和有限前缀，尚存的每个 fan 都能由其产生树取出键。这个结论保证 fan 键的来源。在 λ 处正确恢复变量绑定，还须核对译图的上下文访问路径。[转译与游标](S8S10/LampingReadbackConstruction.lean) · [可达 fan 的键与残余请求](S8S10/LampingReadbackLevels.lean) · [绑定路径的转换条件](S8S10/ClassicalReadbackTransport.lean)

全 APP 的 `C₂ C₂` 在已有的 25 步轨迹后全网停机，恰好留下一个 DUP+ 和两个 DUP−。原语法读回器在该终图上对所有项都失败。保留复制信息后，上游执行器直接读出 C₄，并给出源正规形的逐地址证书。同一读回器还区分了两张擦色后逐口同构、词法绑定不同的终图，在 36 步的 `C₂ C₃` 例上读出 C₉。[C₂ C₂ 的终图与读回](S8S10/LampingReadbackChurchFour.lean) · [擦色碰撞与 C₂ C₃](S8S10/LampingReadbackConstruction.lean)

取 `D = λx.x x` 及 `t = (λv.λg.g v v) D`。普通 APP 的复制输出由本次交互的槽位、被复制的源应用和变量使用位置定位。把这条端口解释与既有的 LAPP 解释合用，四个应用位置的 16 种标注都能从源绑定确认示范轨迹上的 COMM、ANN、ANN。每种标注的任意获准极大调度都到达同一保留图，Flatency 从该图读得 `λg.g D D`。一般地，若闭源项强正规且某标注存在由这些源报告认可的全网停机，则有限源搜索配合确定的原生调度一定能找到停机见证。源搜索在此作为证明工具，物理 BK 的开销仍按公共规格计算。[端口及全调度的实例](S8S10/EagerCopyPortConstruction.lean) · [源报告搜索的可靠性与完备范围](S8S10/LampingReferenceSearch.lean)

对全 LAPP 加根 NFRC−，`context_halt` 把整段已证计算搬进任意有限层的恒等调用或闭弃参上下文，允许内部经过 fan/fan，并给出新增原生步数。被丢弃的闭参数可以是 Ω。对上面的 `t`，三个相遇的十二格标记可以与独立的既有词法报告逐格校准。在外包 n 层恒等调用的这个源报告族中，可停机当且仅当每份报告可用的源 β 深度至少为 n + 1。另一个闭项在旧 `SourceBindingAgreement.Read` 下有一次根 β 能到源正规形，但源项编译不能得到该读法认可的停机。所以上游标准化的应用还需当前 S8S10 端口解释支持一般的逆 β 步。[上下文传递、报告深度及旧读法的反例](S8S10/LampingStandardConstruction.lean)

## 怎样固定公共标尺

先固定原生端口解释 `D` 和终图可见的信息 `expose`。一个具体的参考视图是保留剩余单元的产生交互和输出槽，再对节点改名、边表顺序取商。可以选择只显示其中一部分。已证，在这个视图上存在单值根语义并满足公共参考契约，当且仅当以下四条同时成立。[可见终图的契约](S8S10/LampingPublicCriterion.lean)

- 每个可达 fan 相遇都有一份能区分接线的源绑定表。该处其他能区分接线的历史对交叉格是否有绑定给出相同判断。
- 对任意 APP/LAPP 标注，每次全网停机都对应一个有 Lamping 正规读回的闭源项。
- 任意两个这样的停机点，只要可见终图相同，上游正规读回就相同。这里也比较来自不同源项的运行。因而可在可达终图上陈述唯一语义，候选实现仍须提供自己的物理读回。
- 若源项按 `nextBeta` 走到 `u`，而 `u` 的全 LAPP 加根 NFRC− 编译能停机，则原项的保守编译也能停机。上游标准化和库中对源正规项的停机证明由此给出保守翻译的完备性。

`LampingRemainingGoals.reference_iff` 把参考机剩下的证明集中在一处。先固定源报告 `D`、终图可见信息和按地址读终图的解码器。一个精确重放这些报告的参考 oracle 存在且正确，当且仅当三项都成立。第一，在获准轨迹的每个相遇处，至少有一份报告能确定接线，其他能确定接线的报告也都同意。第二，每次全网停机都能通过正规读回核验。第三，尚未覆盖的输入满足上述一步逆闭包。`candidate_iff` 把这三项接回原有 BK 主规格，保留同一个物理实现、结构解释、物理读回和费用界 `F`。两条等价定理都从源报告出发，无须预先指定当前相遇的配对答案。[参考机与候选实现的等价定理](S8S10/LampingRemainingGoals.lean)

### 上游定理怎样接到原生规则

Flatency 的 `initial_reachable_normal_form` 适用于闭源项的任意可达全图正规终点，由这张图直接推出源 β 正规形。公共读回还接受根已读出 β 正规形、图中尚有控制交互的端点。`certificate_iff` 证明，给定任意一个这样的端点，解码器在其全部有效地址上答对，恰好等价于持有该次停机的公共读回证书。`reference_decoder_iff` 进一步消去预先给定的解码器。每个实际停机须有端点，可见信息相同的两个停机在各自端点的共同地址上须给出相同构造子和变量下标。这是单值语义的存在判据。`I I` 的例子给出一次 β 和三次控制改写后的全图正规终点；交错复制两例则在任意可达的根正规端点上，把同一叶分别读作 `#1` 与 `#0`。[上游终点定理](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/ReachableNormalForms.lean#L24) · [端点与证书](S8S10/LampingNormalEndpoint.lean) · [参考机等价式](S8S10/LampingCommCriterion.lean) · [实际全图停机](S8S10/LampingNormalEndpointExamples.lean) · [交错绑定](S8S10/InterleavedLampingPaths.lean)

Asperti 与 Guerrini 的 *The Optimal Implementation of Functional Programming Languages* 定理 6.6.4 在经典共享图里给出 fan 湮灭的初始边祖先判据。这里可直接调用 Flatency 的两个单步祖先定理。给定一个原生相遇及其对应的 Lamping fan 通道，满足端口条件时可在同一图轨迹上做一次实际改写，并把改写后两端都在局部片段外的带标路径拉回。两端原生口共同接受的词法环只要穿过非对角分支，就足以排除 ANN；一份能确定接线的报告由此给出 COMM。`graph_coverage` 证明，若能为每个原生相遇找到这样的通道，全体相遇即满足参考机的覆盖要求。一般的原生端口对应仍须证明。[端口判据与祖先](S8S10/LampingFanAncestorChoice.lean) · [上游湮灭祖先](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/CancellationAncestor.lean#L35) · [上游交换祖先](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/ActionAncestor.lean#L39)

保守翻译可按 Flatency 求值器实际选中的 needed 轮次作证。`outside_expansion` 用已停机的后继和读回证书推出这次调用所需的源正规化前提，再用原生交互实现每轮计算并清理到全网停机。具体地，`(λv.λg.g v v) (λx.x x)` 越出了原来已覆盖的语法片段。上游一轮便读到正规形。原生先做需求旋转和 β，再走 23 步，其中三次 fan 相遇依次由有限源报告推出 COMM、ANN、ANN。把这种对应推广到剩余的闭项，仍是 S8S10 的义务。[保守编译的逐轮对应与实例](S8S10/LampingNeededExpansion.lean) · [上游求值器](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/NeededGraphExecution.lean#L130)

Flatency 的 `lift_history` 能把有限源 β 历史提升到带标记的项。`PermEq.labelled_unique` 保证从同一标记起点出发，两段置换等价的源展开得到相同的带标记终点。[上游历史提升](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lambda/LabelHistories.lean#L115) · [上游置换定理](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lambda/LabelPermutation.lean#L38)

就 S8S10 的一次实际 COMM 而言，新生第 `i` 行与第 `j` 列之间的线继承父端口 `(i,j)` 的绑定表，两端给出相同的有序列表。沿有限的 COMM 产生树归纳，可以把中间保存的端口读数逐层搬运到后来的源截点。两边允许在不同的时刻读各自的父口。若最后一段源展开按上游的 `PermEq` 换序，四格中每格的未读、空、有绑定这三种状态以及最终选择都保持。`meeting` 从任意可达相遇取得四棵历史，允许叶子暂时没有来源证据。一般的覆盖性仍须为这些叶子和截点选择提供证明。[原生接线](S8S10/CommPortBindings.lean) · [四格换序与任意可达相遇](S8S10/CommPortHistories.lean)

`Ω = (λx.x x) (λx.x x)` 说明了为什么要保存 fan 出生时的端口来源。每一代的 COMM 产生两行两列。新生行把父端口在出生时的变量和绑定者一起沿残余搬到本次源 β，列按原生输出槽取回同一格的两端。父相遇必须在自己的截点确有四条词法绑定。用全 LAPP 加根 NFRC− 编译 Ω 后，这个条件对任意代都唯一定位作证的源 β。每代的交叉相遇只准 COMM，两个对应操作数各自只准 ANN，独立的两步可互换。Lean 证明了整个带帧轨迹关系相同，并覆盖每条极大调度的发散。这里的端口规则可用于任意闭项。若正端来自 COMM 的列、负端同时来自 COMM 的行，当前递归先追负端的行。两种来源都不满足时，使用事先选定的端口解释 `P`。给定可计算的 `P` 和一条有限源脚本，可以枚举这条脚本允许的全部报告。[端口来源递归](S8S10/CommRowSourceHistory.lean) · [有限脚本的检查](S8S10/CommHistorySearch.lean) · [Ω 的全部代和调度](S8S10/OmegaCommHistories.lean)

对任意闭项和有限份源脚本，从已经走到的任意 Lamping 图出发，可以找到一张共同后继图和一条投影。源脚本的截点在投影里按残余置换分解。这条投影能复核每次继承所依赖的祖先 COMM 四条绑定以及最后的有序四口表，后续图规约沿同一条投影继续。若一个变量的全部残余都被擦除，可以回到初图的绑定环，沿有限复制历史认出它原来的 λ。上游的有限轨迹定理和绑定环在这里也适用于发散输入。[同一投影上的逐代核验](S8S10/CommHistoryLamping.lean) · [上游有限轨迹投影](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/LabelledTraceProjection.lean)

共同投影本身不能保证原生配对。闭项 `(λu.λh.h u u) (λx.(λv.v v) ((λc.λw.c) x))` 在指定的混合标注下走六步后，同一对原生 fan 的四格见证数可为 `[1,0,0,1]`。再做两步源 β 得 `[1,1,1,1]`。两份历史报告能在同一张图的同一条投影上同时复核，且原生相遇尚未执行。这给“任取一份能给出决定的报告”提供了反例。已有的正绑定确认条件要求当前表包含该处其他报告的所有正绑定，于是在此处只准 COMM。在 Ω 上加这个条件也保留全部代的决定。[六步反例与确认条件](S8S10/CommHistoryCompatibility.lean) · [两份报告的共同投影](S8S10/LampingCommCriterion.lean)

沿这次 COMM 产生的两个正 fan 继续追踪，有一条 31 步原生前缀同时暴露两个子相遇。每处的对角两格各有一条绑定。若交叉格也有绑定，两个 λ 都须是同一变量的词法祖先，复制历史须能按前缀比较。但两个端口分别要求同一源分叉的互斥使用，故在任意合法源历史中都没有这样的绑定，两处各自只准 ANN。对这个混合标注，采用该确认条件的每条极大调度都恰在 37 次原生交互后全网停机，裸根读回和保留产生历史的观察都读出 `λh.h I I`，其中 `I = λx.x`。[两个子相遇及全部调度的读回](S8S10/CommHistoryMixedChildren.lean)

这项确认用于数学参考。反驳一个 ANN，只需给出一份有交叉绑定的有限报告。若打算用完整遍历源 β 树来确认交叉格始终为空，Lean 已证这种有限证书能证明的恰是强正规源项上已确认的 ANN。Ω 的操作数则用产生历史归纳排除交叉绑定。一般 UTLC 上的覆盖和逐端口对应仍须证明。[有限检查的精确适用范围](S8S10/CommHistoryCompatibility.lean)

终图侧也能直接用上游正规读回作证。固定保留的图信息后，存在一个只接收该图和地址的统一解码器，当且仅当每次获准的全网停机都有源正规形，且同一份可见信息只能对应同一个正规形。对擦色后逐端口同构的两张反例终图，按编译分叉来源进行地址查询，已分别从保留图读出有争议变量的下标 1 和 0。一般全 LAPP 完备性还需要 S8S10 原生展开步。现已对允许绑定变量有任意次使用的一类项，以及外包任意层闭弃参的情形，直接给出原生停机证明。[地址解码的充要条件和反例](S8S10/RetainedAddressCriterion.lean) · [已覆盖的保守编译片段](S8S10/FrozenExpansionTransfer.lean)

在闭仿射项上，给定任意 APP/LAPP 标注，若一条原生前缀已经从根读出正规项 `v`，则每个 oracle 的每条极大调度都在同一步数停机并读出 `v`，步数至多是编译节点数的六倍。对一次根代入即得正规形的全 LAPP 仿射项，代入本身就提供所需的根见证。保守停机还覆盖有实际 λ 复制的一族 `λy.(λv.λg.g v … v)(λz.y)` 及任意层闭弃参包装。两次以上使用时，该族已严格超出此前的带类型片段。[仿射终图的地址证书](S8S10/RetainedRootTransport.lean) · [实际复制和全网停机](S8S10/FrozenBetaSimulation.lean)

对任意闭头红式 `(λx.b)(λy.v)`，只要 `x` 在 `b` 中至少出现两次，就能在全 LAPP 编译的需求旋转、β 交互之后接通实参 λ 与绑定树 DUP− 的主口，实际执行第三步复制。该前缀适用于发散输入。若取 `D = λx.x x`，在 `(λv.λg.g v v) D` 上，已有的词法读者为一次 COMM 和两次 ANN 提供源证据，25 步后全网停机并读出 `λg.g D D`。另一个实参 `λf.λx.f x x` 也说明停机与读回需要分别验证。全选 ANN 的一条轨迹在 34 步后清空活动对，裸读回器返回 `none`，含一次 COMM 的 36 步轨迹则读出源正规形。更强的观察器须按自己的终图可见信息证明读回。[原生头复制、正例和读回检查](S8S10/FrozenBetaSimulation.lean)

对使用上述确认条件的参考解释，`LampingCommCriterion.reference_iff` 给出了三个剩余命题。每个可达原生相遇都要有与 Lamping 图核验相容的选择，任意标注的每个获准终图都要按地址证明源正规形，全 LAPP 编译还要在已覆盖片段之外对源标准 β 步逆向保持停机。`candidate_iff` 把它们接回同一台候选机器的局部交互、调度精化和参数化开销。源报告的检查次数不充当物理 BK 的成本。[参考机和候选机器的等价命题](S8S10/LampingCommCriterion.lean)

具体使用 Flatency 的 fan 规则时，可以在某个原生相遇给出一对实际的上游 fan。一张完整的源报告要逐格对应穿过这对 fan 的路径，外围上下文要能显出每种可走的组合。对于该处其余报告，只须把各自确实观测到的交叉绑定送到同一对 fan 上的一条合法路径，部分可读的报告也算在内。这样 Lean 就从上游的索引 fan 规则表取出规则及朝向，并证明它恰是当前参考语义允许的选择。这给任意 S8S10 相遇提供了一条证明覆盖的充分条件。前述公共规格也允许用别的方法证明覆盖。[由实际 fan 路径取得接线的定理](S8S10/LampingCommCriterion.lean)

S8S10 特有的需求节点需要单独解读。对任意可达前缀，在接下来只传播需求且保持语法形状的步骤中，两个语法端口之间穿过需求节点的路径可以向前和向后追踪。对其他任意交互，已有一条有限路径只要避开交互的两个节点，也会保留。在全 LAPP 的 `λx.x x` 中，根需求穿过 λ 和分叉后产生的新 DUP−，两臂仍经各自的 NFRC+ 去到同一应用的函数口和实参口。于是两处 `x` 各自绑定到哪个 λ，可以继续交给上游的词法绑定回路核验。[需求传播的来源及路径定理](S8S10/DemandProducerPortBindings.lean)

### 原生端口如何指向源绑定

为固定 `D`，需要给每个辅助口指定它承载的动态源出现。初态从编译出的绑定者及左右使用组取来源。对一次已发生的交互，未受影响的端口沿原线保留来源，新生 fan 则按此次原生规则的输入和输出槽追踪源残余。这给出了按原生规则分别陈述的证明义务，包括冻结、需求传播、复制与擦除。当前相遇的 ANN/COMM 由这样得到的四口表推出。

现在可以逐条检验这个对应。给每个有产生历史的节点指定性质 `I`。Lean 已证，任意有限前缀上的节点满足 `I`，当且仅当编译器的输入节点满足 `I`，且每个可达交互都能从两个父节点的 `I` 推出实际输出槽上的 `I`。幸存节点沿用原产生历史。可以对所有原生步证明一次，再用于任何源报告策略。把 `I` 取为各辅助口的可读性以及对真实绑定线的成员判断，就能接到公共验收等价定理。它还允许给 λ 等中间节点携带更强的归纳假设。作为一个已证实例，任意可达 fan 的产生历史追到输入分叉时，各支中的变量都绑定到那个分叉所属的源 λ。两次调用可能都追到这个 λ，区分动态副本还要用沿途的复制信息。[原生步骤归纳与验收](S8S10/NativePortInduction.lean)

对任意闭项和任意 APP/LAPP 标注，初始 DUP− 的物理端口 1、2 分别接到哪个子树，直接由编译器接线定理给出。在初始源截点，端口接受变量 `v` 到候选 λ `a` 的绑定线，当且仅当 `v` 属于对应子树的使用组，且 `a` 就是分叉所属的 λ。这也覆盖多次使用所形成的内层分叉。把词法绑定换成匹配的 Lamping 图上的绑定回路，判据仍逐条成立。[初始端口及其绑定回路](S8S10/CompilerForkPortBindings.lean) · [Flatency 的变量绑定定理](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/MatchingVariableAccess.lean#L62)

对一次实际的 LAM × DUP−，若两个输入的产生历史已分别解释出 λ 对象和复制请求，原生补丁的槽 2、3 分别产生绑定端的 DUP+ 和体端的 DUP−，两者依同一分支顺序继承由两次 `request.through` 给出的源标记列表。这一步容许任意大小的使用组。在 λ 对象和两支使用各有一个标记时，还有更细的结果。把请求使用标记插入 λ 的复制历史，就能在任意合法有限源截点检查该辅助口。对两个分别由此产生的 fan，一对动态标记属于四格表的哪一格，由绑定端选中的 λ、体端涵盖的变量和二者间的实际 Lamping 绑定回路共同决定。[分组传递、逐口判据与四格组合](S8S10/LambdaCopyPortBindings.lean)

生成两支源标记和在某个截点认出这两支是两件事。已有的二元读法要求复制历史中的使用位置各自来自一个绑定变量恰有两处使用的源 λ。例如，`λx.(x x) x` 中的 `x` 有三处使用，使用树里的一个内层分叉仍可左右各负责一处。Lean 已证，只要此次请求的源绑定变量的使用数异于 2，这种二元读法在所有截点都返回 `none`。一般规格要保留这种未读状态，并继续用分组来源来建立可达相遇的覆盖性。[二元读法的适用范围](S8S10/LambdaCopyPortBindings.lean) · [既有的分组端口语义](S8S10/GroupedLambdaSockets.lean)

对于在同一源截点取表的两种解释，只要各辅助口的可观测性相同，并且对每条实际变量到 λ 的绑定线给出相同的成员判断，四格内的有序绑定列表就逐项相同。只须在第一种解释可达的相遇上核对。由此已证同一个候选、物理读回器和成本界在两种图读法下验收等价。即使普通源截点落在一轮族收缩的中间，两份表在后续 Lamping 图上的历史核验也等价。[逐口比较与验收等价定理](S8S10/LampingPublicCriterion.lean) · [两行在不同源截点出现的图语义](S8S10/HistoricalPortReports.lean)

若要比较的是某个旧变量和某个旧 λ，所选的源地址可以在后续规约中消失。给定同一闭项的有限多条源 β 历史，从任意已到达的 Lamping 图都能继续到一张共同的图。此后每段图规约都有带标记的投影，其中能分别找回各条源历史。用上游历史置换的前缀消去律，沿两种等价分解追踪变量端和 λ 端会给出相同的残余关系。旧线失去全部残余后，在进一步投影中也找不到它。[共同延伸、换序与擦除](S8S10/CofinalPortResiduals.lean)

这个区分影响四口读法。后续图还有变量副本时，可以沿实际回路查它所绑定的 λ。变量已经擦除时，旧查询仍可由初始编码的一条绑定回路和该变量经过的复制历史重建。因而两行来源在不同时间出现也可核对。证明者可以保留这些历史；候选 BK 要承担哪些存储与交互，仍按原生机器的成本规格计算。[四口历史读回](S8S10/HistoricalPortReports.lean) · [分组来源与候选契约等价式](S8S10/FinitePortCompletion.lean)

## 哪些观察可以跨图前缀复用

设证明者已经任选一条实际 Lamping 图前缀，又从同一闭源项独立走了几条有限 β 历史。每条历史都可以贡献一个稳定地址。具体地说，读 λ 可以进入其主体，穿过应用前须沿函数脊读到变量。因此，一个实参里仍有红式时，函数脊或兄弟分支上的地址仍可能稳定。投影给出当前图的源历史，源合流把有限组观察放到共同后继，复制族重放再从给定图延长到匹配该后继的某个进一步规约。所有已取得的观察在该图同时成立，以后即使发生图 β 也保留。这里允许普通 β 先只收缩一份副本，图 β 可以一起收缩整族。证明只需共同后继。[上游带标记投影](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/LabelledTraceProjection.lean#L63) · [相对重放](S8S10/LampingRelativePortReplay.lean) · [稳定观察对应](S8S10/CofinalTerminalObservations.lean)

这也给出四口表中一部分绑定的跨调度核对方法。选定任意多个报告，各自给出原生端口、源历史截点、带标记的变量和候选 λ。在变量地址已稳定的条件下，可以从任意 Lamping 图前缀继续到同一张图。某格是否含指定标记对，恰由该格的两个端口是否都允许这对地址，以及该图是否有从变量回到候选 λ 的词法回路决定。任意后续图上都可重做这个核对。对于稍后会被 β 消掉的变量，应使用其原截点的绑定和残余关系。[有限组端口查询](S8S10/StablePortBindingRows.lean) · [截点后的残余绑定](S8S10/JoinedPortWindows.lean)

交错复制两例展示了稳定条件的作用。在两个源残余都仍有 β 红式时，同一叶上的实际图回路已分别通向外侧的 λa 和内侧的 λb。其中列例在该前缀上还不能把这条叶读作稳定观察；改查右支的另一处叶，就能提前排除错误索引。两例的带 BK 终图读回与逐地址图检查一致，覆盖这两个输入在选定标注和机器上的全部极大调度。[中间图及终态的绑定](S8S10/InterleavedStableTerminal.lean)

## 哪个绑定可以直接采用上游的答案

给定源变量地址 `v` 与候选 λ 的地址 `a`，Flatency 的图访问已能回答两者是否绑定。在本库的[地址搬运定理](S8S10/AddressWireTransport.lean)中，同一回答沿任意合法源 β 后缀继续成立。由 S8S10 解释的是四个原生辅助口各自容许查询哪些地址对。[CompletePortLamping.report_cell](S8S10/CompletePortLamping.lean)把两项接起来。给定两个具体动态出现，某一格含有这条线，当且仅当行、列都容许这对出现且词法绑定指向该 λ。可以代入任意候选 λ，包括同一源 λ 在另一次调用中的副本。

例如在重复调用例的一张可达 Lamping 图上，四个指定的变量各有词法绑定回路。可执行检查读到每条回路都长 4，经过 fan 的次数为 0；穿过相接的两个物理 fan 至少要经过 fan 两次。若要求每条这样的绑定回路都穿过与原生相遇对应的物理 fan 对，这张图就不能用作见证。保留源地址和复制历史仍能区分不同调用。这个检查只涉及指定轨迹的终点。[回路计数与通道下界](S8S10/LampingBindingExperiment.lean) · [两次调用的图绑定定理](S8S10/CompleteRepeatedCalls.lean)

[两个实例](S8S10/CompletePortLampingExamples.lean)使用同一个四口观察。在重复调用例中，从各自独立的 S8S10 前缀取两个端口，变量和 λ 属于同一动态调用时，只占对角两格，得到 ANN。把两个不同调用的端口拿来交叉查询，四格都是已读出的空表，观察拒绝给出接线。在开放错绑例第一次相遇时，每一格各有一条绑定见证，得到 COMM；其所属 λ 的具体动态标记也能逐格核对。

## 可以直接用哪个图结果验收

[CompleteKeyLampingStandard.contract_iff](S8S10/CompleteKeyLampingStandard.lean) 给出适用于完整相遇名称的等价规格。第一项是每个可达相遇都能从源报告得到确定选择。第二项将任意标注下的实际原生全网停机点与 Flatency 的 [normalizeNeededGraph_spec](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/NeededGraphExecution.lean#L154) 联系起来。停机必须推出源项有 NF，实际图求值器返回的项必须正好等于原生观察到的项的编码。[halt_binders](S8S10/CompleteKeyLampingStandard.lean) 还将每个变量的绑定地址对应到这同一张图的路径，猜错一个 λ 也会被排除。第三项只涉及全 LAPP。如果 `t.nextBeta = some u` 且 `u` 的保守翻译可以全网停机，则 `t` 的保守翻译也要能全网停机。已有源标准化和正规项停机定理由这个单步义务推出所需完备性。

这三项是验收一份源报告和一个读回器的条件。定理没有把图求值器用到的 needed 调度加给 S8S10，也没有替原生相遇生成正确端口表。已知的跨轨迹端口对应和仍缺的原生事实分列如下。

能把观察器接入等价规格，并不保证这个观察器通过验收。特别是，原有的 `LineageRootObservation` 对多次使用的绑定者有[无 fan/fan 的停机反例](S8S10/CompleteObservationLimits.lean)。公共规格保留观察器参数。[带来源的所有调度](S8S10/CofinalLampingStandard.lean)可共用一次已验证的终态根观察，对不停止的输入，则沿逐段延长的参考轨迹核对源报告。

在[重复调用例](S8S10/CompleteRepeatedCalls.lean)的指定标注上，一个真实的 Lamping 图 β 后继同时容纳两个动态调用。分别从两条原生调度取变量端和 λ 端，图路径能到达该绑定者，当且仅当调用和分支都相同。因此两个同源调用分别应选 ANN。在[开放复制错绑例](S8S10/CompleteOpenBindings.lean)的指定相遇，任何暴露两行的合法源展开都有四种组合。它应选 COMM。进一步对该闭项的所有 APP/LAPP 标注，已证明任意极大调度在 21 到 40 步内全网停机，并保留内层变量对内层 λ 的绑定。上游 needed 终图对该变量给出完全相同的绑定地址。

## 怎样直接用 Lamping 的 fan 规则

如果能在同一源项编码的一条有限 Lamping 轨迹上找到对应的两个 fan，可以直接引用上游的规则正确性定理。先把原生四格中的绑定对应到穿过该 fan 对的带上下文路径，各格可用不同的外侧路径，并验证外部上下文覆盖可走的端口组合。Lean 随后从一条实际穿越提取两次主口转向，调用上游定理取得具体规则及物理朝向。其他能区分接线的源历史，只需对一个交叉格的占用与这张图一致，就能沿用同一规则。为某个原生相遇找到这种对应是一条充分的证明途径。直接用图上的变量到 λ 的访问关系，也能核对重复调用和开放错绑两例。[从穿越取得规则与跨历史定理](S8S10/LampingReportAgreement.lean) · [Flatency 原定理](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/ComputedControlSchemaTable.lean#L39) · [实际图绑定检查](S8S10/ProducerPortLampingExamples.lean)

[LampingFanDispatch.at_site](S8S10/LampingFanDispatch.lean) 调用了上游的 [computeControlPairSchema](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/ComputedControlSchemaTable.lean#L16)。两个层号都从同一张实际 Lamping 图上的 fan 标签读取。相等时规则表给出 `fanCancel`，不等时给出 `fanAction .fan`，并记录哪一端是较低层。忘掉左右朝向后，规则结果分别对应原生 ANN 和 COMM。S8S10 的端口表从源绑定独立求值，定理证明两种求值在以下条件下给出同一决定。

1. 四个端口组合都已查明，每一格是否有源绑定，恰好对应一条通过选定 fan 对及其外侧路径的合法带上下文路径。
2. 孤立 fan 对所允许的每一种端口组合，都至少有一组能在这些外侧路径上实现的边界上下文。否则外部图可以遮住本来能通过的路径，用“没看见”排除一种接线就没有依据。

这些条件可以对具体实例检验。[LampingPortLevels](S8S10/LampingPortLevels.lean) 在开放错绑例的指定查询上读到层号 `(0,1)`，在重复调用例的两个指定查询上均读到 `(1,1)`。层号解释这个局部决定，不能单凭层号识别动态调用；两个调用的绑定者仍须按源出现和复制历史区分。一般情形还需把原生端口送到相应的实际图路径，并说明外侧能看见哪些绑定。公共规格允许其他能保留相同绑定的参考证明。

## 如何用上游定理确立规范

两套语义都用来规范同一台 S8S10 参考机时，[可达端口对应定理](S8S10/ReachablePortAgreement.lean)给出更换读法的条件。只须在一侧可达的活跃相遇上证明两者允许的接线相同，就可复用已建立的参考机与后续候选机验收证明。不要求两个形式化库用一样的标签、路径结构或物理编号。下文说明其中一侧如何直接使用 Flatency 的定理。

[ReportLampingStandard.reference](S8S10/ReportLampingStandard.lean) 把参考机的验收条件直接接到了 Flatency。给定一个独立于候选 BK 的源报告关系 `D`，先在每个可达的原生 fan 相遇证明有可确认的报告。这个量词包括不能到达正规形的前缀。[确认报告的一致性](S8S10/PositiveReportSupport.lean)和[可达选择的完备化](S8S10/ReportReferenceCriteria.lean)由此给出参考策略。策略在参考机中回答配对免费，每次原生结构交互照常计数。

`Reports` 是 Lean 接口，单凭类型不能阻止人把一个答案常量写进定义。选作规范的具体 `D` 还必须独立说明每一格来自哪个实际端口、源出现及复制历史；本文的实例另证了这些来源。以下是闭 UTLC 项上把这个策略与上游实际图联系起来的一条充分证明路线。公共规格也接受其他正确性证明。

| 目标 | 直接使用的上游结果 | 还需对 S8S10 证明的事实 |
| --- | --- | --- |
| 任意标注、任意有限前缀 | [initial_labelled_trace_projection](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/LabelledTraceProjection.lean#L63) 把从编码出发的有限实际图轨迹投影到源规约，并给出终点的匹配 | 给出初态对应及逐步对应。每个原生步可对应零个或多个图步，须能接在同一前缀已经选定的图见证后。可见 β 红式须使原生网有步可走，原生停机时须能回答实际图的根路径查询 |
| 一次有限源展开中的四个辅助口 | [finiteGivenFamilyReplay](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/FiniteGivenFamilyReplay.lean#L12) 能为完整的有限族展开构造可达图 | 两个产出端口各自代表哪些源出现，要从原生接线和复制历史证明。普通 β 前缀可能停在族展开中间，这时可以输运已有绑定，没有理由断言该前缀本身就有逐步相同的 Lamping 轨迹 |
| 全 LAPP 加根 NFRC− 的完备性 | [normalizeNeededGraph_spec](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/NeededGraphExecution.lean#L154) 在源项有 NF 时提供有限求值轨迹 | 只需在保守翻译上把通往该终点的图步重放到原生网，并证明到达该图后总有一种完成全网清理的走法。严格下降的自然数秩是 [LampingReferenceFactor](S8S10/LampingReferenceFactor.lean) 所采用的充分条件 |

[PortHistoryLamping.of_actual](S8S10/PortHistoryLamping.lean)给出第一行中已完成的一段对应。给定实际图的一条有限前缀，得到该轨迹的 `LabelledGraphProjection`。沿它给出的源地址序列规约，得到一个共同检查点。其后即使又发生一段不含 β 的图交互，仍可从同一检查点输运绑定，在与该源前缀相容的任意有限端口历史上得到同一张表。[extend](S8S10/PortHistoryLamping.lean)还说明，只要原生单步模拟成立，后续的原生前缀就可以沿已经选定的**图**轨迹继续构造这样的检查点。单步模拟本身仍须针对 S8S10 证明。

置换等价的源展开可以留下不同的复制记录。[History.carried_permuted](S8S10/PortHistoryPermutation.lean)用 Flatency 的带标签残余定理识别存活的变量及其绑定者。[GeneralPortReference.reference 与 implementation](S8S10/GeneralPortReference.lean)则说明，在这些读法中把源词法查询换成上游图的绑定查询，参考规范和候选实现的验收条件都不变。

满足上述充分条件后，有两条不同的调度结论。任何标注的原生网一旦停机，根部的答案是源 β 正规形。若某标注已有一条全网停机轨迹，[schedules](S8S10/ReportLampingStandard.lean) 给出该标注的每一条极大参考调度都停机，原生交互数相同。对保守翻译，源项有 NF 足以得到所需的第一条停机轨迹。上游使用 needed 求值，只用于取得这条见证，不向后端指定调度顺序。

终态可以留下 DUP+ 和 BK 信息。[observer_iff](S8S10/ReportLampingStandard.lean) 给出换用其他单值观察器的充要条件。只需在可达的原生全网停机点上，它能读出已验证观察器的答案。这里不要求物理机执行 η 展开，也没有规定把终图擦色后必须能读回。物理机的局部规则、可达规约的精化和参数化开销界单独见 [MeetsSpec](S8S10/Problem.lean)。这些结论没有给出一个新的 BK 实现，也不设 Lévy 最优性前提。

### 一条实际图轨迹能支持哪些源端口观察

[FamilyPortReports.exact](S8S10/FamilyPortReports.lean)同时使用上游结果的两个方向。图到源的方向从 [ReachableJointRepresentation](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/ReachableJointRepresentation.lean) 取得实际 β 事件的族性质。图事件可以没有对应的源收缩。[of_point](S8S10/LampingObservableBlocks.lean) 删除这些空轮次并保留其他每轮的原始 β 地址。源到图的方向使用 [computedGivenFamilyStage](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/ComputedGivenFamilyStage.lean) 暴露真正的图 β 位置。一个完整族可以按不同顺序收缩。[point_blocks](S8S10/LampingExactFamilyReplay.lean) 证明可以在已经暴露的同一图位置选用源见证给出的顺序，保留先前已提交的投影。于是，[按指定轮次切开这条图轨迹](S8S10/FamilyWindowCuts.lean)，即可在原先的每个观察点找回同一组变量和绑定者。

这个充要条件精确描述递归端口读法中的来源报告。若关心的是 ANN/COMM，[FamilyPortReference.agreement](S8S10/FamilyPortReference.lean) 还允许两份具体标记不同的报告见证同一决定。无须为上游算法重新证明标准化，也无须让 S8S10 调度器模拟上游 needed 求值。全库使用的上游版本仍为 `935e193d1eda846c580f21f1b288277bb18d9d61`，其 `README` 明确说明形式陈述尚未经人工核对。

### 怎样保留一条已经选定的图轨迹

源端可能先保存一个端口，后来又从另一种 β 顺序取得一份端口见证。前者已在哪张图上读出，不能事后改选。[相对重放](S8S10/LampingRelativePortReplay.lean) 用上游的 `LabelledGraphProjection` 取得当前图的流向、层级平衡和匹配，再从该图暴露后续所需的完整族。[JoinedPortWindows](S8S10/JoinedPortWindows.lean) 证明，在已经选定的实际轨迹后追加图步，就能容纳另一段合法有限源展开。源展开可能需要继续收缩。两路到达的上游带标签 λ 项相同。若新加入的源历史里一根变量线在会合点还有副本，那里的 Lamping 路径会读到它唯一的绑定者。此前的图观察不会随这条线的擦除而改写。

[一个精确步数的检验](S8S10/JoinedPartialFamilyExample.lean)覆盖了 `(λx.x x)(I I)` 的每张已投影一次根 β 的图。之后确实只需一次图 β 就能在同一条轨迹末尾读出 ANN。这一事件在源项中同时代表两次收缩。原生交互数、Lamping 图 β 数、普通源 β 数在此分别计量。

### 同一原生端口形状能需要不同的接线

在 `(λu.λz.z u u) (λx.(λv.v v) ((λc.λw.c) x))` 上，λ 的绑定端和 LAPP 的实参端各自携带一个复制请求。[原生接线](S8S10/GateOperandFront.lean)决定这两个请求的来源和左右次序。对指定混合标注，先展开内层 β，再展开根 β，一次快照里四个实参变量都存在。第 `(i,j)` 个变量带有先外后内的复制历史，绑定者都是第 `i` 个 λ 的动态副本，故四格非空，得到 COMM。[common_graph](S8S10/OperandAccess.lean) 在同一个实际 Lamping 图上证明四次词法访问都成功，而且每个变量的绑定者地址唯一。换到全 LAPP 编译的最后一个相遇，同样的两种端口记录了同一个外层分叉的不同使用。一个变量的两个祖先不可能各自只携带该分叉的两个不同使用，[复制历史与作用域的兼容性](S8S10/OperandForkSeparation.lean)随即排除了非对角绑定，原有 ANN 得以保留。

若 COMM 的一个新生 fan 接着遇到原先被复制 λ 的 body 端，旧表限定了一列；body 端还必须属于同一次 λ 复制的另一输出。两者约束同一对变量和绑定者的祖先。[GateChildOrigin](S8S10/GateChildOrigin.lean) 证明该例每条合法源历史都不容许非对角绑定，并给出一次同时出现两条对角绑定的快照，故子相遇取 ANN。[GateChildAccess](S8S10/GateChildAccess.lean) 把这两个检查点的报告逐格对应到图侧。对其中一个标注，[原生轨迹的反向检验](S8S10/GateOperandSchedules.lean)也迫使这三个生产者分别选择 COMM、ANN 和 ANN。它独立检查终态观察，没有把应选的动作当作端口来源前提。

[合并后的参考关系](S8S10/GateReference.lean)保留原有全 LAPP、全 APP 和混合标注的结果。对于这里所考察的 16 种标注中的 8 种，三次相遇都由源证据覆盖，任意极大调度在 31 至 34 次原生交互后读出 `λz.z I I`，其中 `I = λx.x`。此处的次数是这一族输入的精确参考成本，不是 BK 实现的开销界。下文关于较早报告关系的反例仍然适用于各自指名的关系。


这两个标注还可以[在同一个实际图中逐格比较](S8S10/SameOperandShape.lean)。混合标注的四格数目依次为 `1,1,1,1`；全 LAPP 的上述相遇为 `2,0,0,2`。两边涉及完全相同的四个变量和两个绑定者，变的是实参端按内层使用还是外层使用来分组。在另 8 种标注上，[GateFamilyGap.gap](S8S10/GateFamilyGap.lean) 给出可达前缀，直到已被复制的 gate 端遇上 COMM 新生端口；此处当前报告族没有答案。于是这份报告族尚不能充当全局参考机，这个结论不排除其他来源定义。

## 已有定理怎样进入公共规格

对一个闭项和给定的 APP/LAPP 标注，先固定候选机器之外的端口来源关系和根观察。Lean 的 [`raw_reference_iff`](S8S10/NativeHaltCriterion.lean) 给出一个直接可验的判据。任一合法前缀暴露的 fan 相遇有来源证据。从共同前缀分出的执行对同一产生历史的决定可以调和。只要一条获准的执行到达**没有活跃主口对**的网，观察就要给出此项的 β 正规形。反向的存在性只对全 LAPP 加根 NFRC− 要求。若来源关系本身已保证选择一致，`consistent_reference_iff` 省去单独的调和证明。给定一条全网停机轨迹，`all_schedules` 已推出所有极大调度步数相同，且允许利用残留 BK 的根观察在每条调度末端都只表示这一个正规形。这里数的是参考网交互。物理机器另外计入初始 BK 节点、管理交互和分配的开销。

Flatency 的 [`LabelledGraphEvent`](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/LabelledGraphEvents.lean) 对索引图中每个辅助交互给出空的源 β 历史，并保留整个带标签的 λ 项。在本库的 [`stable_after_prefix`](S8S10/LampingAdministrativeBindings.lean) 中，任意有限 Lamping 图前缀先确定一份带复制历史的源快照。从该图继续走多少次 fan 消去、fan 交换或括号交互，只要未跨过 β，每个变量地址可达的绑定 λ 都不变。[四口推论](S8S10/LampingAdministrativePorts.lean)允许两次读取分别走不同的 Lamping 辅助步，再用同一份源快照解释全部四格，连来源的顺序和重复数也保留。这里的量词由 Lamping 图出发。给定一个 S8S10 的活跃端口怎样找到相应的访问路径，仍需 S8S10 的接线证明。无需使两类机器逐步同步，也无需给 S8S10 物理节点配置 Lamping 的索引。

**还需 S8S10 给出的证据。** 对一处原生 fan 相遇，先按产生它的交互和输出口识别两端，再说明四个辅助口分别允许哪些带分支历史的源访问，及两种候选接线会怎样改变这些访问。该对应须涵盖冻结、需求传播、擦除与独立交互换序。终态根能借助残留信息表示同一正规形，单凭这个等式有时无法区分两种接线。公共规格固定根观察，微观判断还保留端口来源。数学证明可查询整个源历史，查询所需信息能否由相邻节点维护，以及为此消耗多少次交互，是候选机器的独立义务。

### 以同一处相遇对齐原生端口、源变量与 Lamping 访问

取闭项 `(λu.λz.z u u) (λx.(λv.v v) ((λc.λw.c) x))`。全 LAPP 加根 NFRC− 时，第 39 步同时有两处相遇。旧观察要求从同一个正端 λ 的主体内唯一定位两列。此处一列在另一个 λ 副本内，旧读法因而连对角格也读不到。[逐格观察](S8S10/SparseGroupedSource.lean)先从端口的产生历史提取每个臂的复制记录，独立定位正、负端允许的 λ，再问负端主体中的变量是否实际绑定于正端。未暴露的端口保持未知。

这里需要两种证据。两步源 β 在同一快照显出两处相遇的所有端口，每处各有两条对角绑定。把这两步作为完整族重放，可从该项的初始编码抵达[实际的 Lamping 图](S8S10/SparseGroupedReplay.lean)，在这**同一张图**上看到这些绑定回路。排除交叉绑定则要对所有合法源前缀成立。[复制历史的必要条件](S8S10/SparseForkSeparation.lean)说明，若两个端口的记录对同一源 λ 各指定一个使用位置，一条真实绑定要求这两个位置相同。这里两个非对角组合都不满足它。条件本身不假设源项有正规形。另一混合标注上的首个相遇确实有四条绑定同时出现，同一判断得到 COMM。

[`ann_certified`](S8S10/SparseBindingEvidence.lean) 要求选用 ANN 的对角表在一条真实源历史中完整出现，且任何源历史上都没有相反的正面证据，包括只暴露部分端口的历史。它没有把四条不同历史上的正格拼成一张表。对于这些观察，沿源 β 传递初始 Lamping 绑定与直接读词法绑定[给出逐脚本、逐格、逐条相等的报告](S8S10/SparseAccessSpecification.lean)，共用同一个根观察、候选实现和成本界。

[全 LAPP 的调度证书](S8S10/SparseReferenceSchedules.lean)现在覆盖该项所有极大调度。都在 61 次原生交互后读出 `λz.z I I`。在先前五个接点的决定得到保留时，[独立的终态检查](S8S10/FrozenSevenContacts.lean)也能排除另外三种选择。只改一处为 COMM 有一条 67 步停机轨迹，两处都改则有一条 73 步停机轨迹，三种终图的保留信息读回都失败。这些步数没有计作物理 BK 的开销。对于同一闭项的另 16 种标注，当前关系仍缺少 LAPP 实参端与 λ 绑定端相遇的解释。这违反混合标注的**前缀覆盖性**，与全 LAPP 的完备性是两项不同的义务。

## 规范从 Lamping 借用什么

规范需要说明一条端口线代表哪个变量、这个变量绑定到哪一个动态 λ，以及全网停机时根表示哪个 β 正规形。可以直接借用 Lamping 对绑定和正规形的解释。需要为 S8S10 建立的是**原生端口到这种解释的对应**。同一个 λ 项分别编译成两种图，并不会自动给出两图内部端口的对应。

[研究命题的 Lean 陈述](S8S10/ResidualCutStandard.lean)先问参考语义本身能否成立。每个可达相遇要有源证据，选出的接线要一致。任意标注的全网停机要推出源项有正规形且根观察给出它。反方向只要求全 LAPP 加根 NFRC− 对有正规形的闭项能停机。`reference_iff` 把这三点与一个精确重现参考轨迹的 oracle 的存在性联系起来。对给定机器验证结构精化和成本界是 `implementation_iff` 的额外要求。两个等价式均未假设已有一台局部 BK 机器。

公共规格保留 `exact_reference_iff` 对任意来源关系的量化。几种具体读法已经被逐一检验。`BinderReturnReference.reports` [漏掉 Ω 的一次相遇](S8S10/ReturnCoverageAudit.lean)，`CopiedReturnReference.reports` 漏掉一个有正规形的闭项。`ResidualCutReference.reports` 补上该例后，既有[其他缺失接点](S8S10/MandatoryCopyGap.lean)，也确实会在同一活跃接点允许矛盾的选择。以下的对应定理与这几种具体读法的成败可以分开使用。

| 要核对的对象 | 可复用的定理 | S8S10 侧的条件 |
| --- | --- | --- |
| 一段有限历史内的源绑定 | Flatency 的[有限图轨迹投影](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/LabelledTraceProjection.lean)和本库的 [`accessBinds_iff`](S8S10/LampingProjection.lean) 把 Lamping 图上的访问路径与源变量的词法 binder 对应起来 | 由产生交互和输出口定位 S8S10 的四条辅助线，证明它们指向相应的动态出现。若从初始 Lamping 图出发，[绑定输运](S8S10/LampingCheckpointWires.lean)允许任意合法的有限源 β 后缀。两个后端不必逐步同步。 |
| 全网停机后的根 | 上游 [`normalizeNeededGraph_spec`](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/NeededGraphExecution.lean) 和本库的 [`graph_result_iff`](S8S10/NeededResultSpec.lean) 给闭项确定唯一的比较结果 | 任何 APP/LAPP 标注下，只要原生网全网停机，根观察就须给出这个结果。源项有正规形是停机健全性的结论。仅对全 LAPP 加根 NFRC− 的完备性，才从源正规形存在出发要求原生停机。 |

本库固定了上游提交。上游[自己说明](https://github.com/Flatency/lamping-formalization/tree/935e193d1eda846c580f21f1b288277bb18d9d61)其数学陈述尚待人工核对。有限图轨迹的正向投影不要求源项有正规形；反向的族重放另有族历史完整等前提，产生的目标图也是存在量。规范没有据此假定任意给定的 S8S10 前缀都对应一条逐步相同的 Lamping 轨迹。

[返回口的图对应](S8S10/ReturnWireProjection.lean)给出可直接使用投影定理的一个量词次序。先任取从闭项初始图出发的一条有限 Lamping 轨迹，它确定一个合法源前缀及快照。再任取这个前缀的合法源后缀和成功的 S8S10 返回口报告。对四格中的每个候选变量 `x` 与动态 λ `b`，报告中存在 `(x,b)` 当且仅当 `x` 在相应两臂上且图中绑定沿后缀传递到 `b`。整张图只投影一次，所有口和所有后缀共用这个起点。直接采用初始 Lamping 图来读时，`graph_iff` 更给出逐脚本、逐张有序表的双向等价。

### 有限前缀能证实一个绑定，空格需要额外理由

取 `(λu.λz.z u u) (λx.(λv.v v) ((λc.λw.c) x))`。标为 APP 的是实参内的两个应用 `(λv.v v) …` 与 `(λc.λw.c) x`，其余应用标为 LAPP。六次普通原生交互后，两个 fan 的主口已相接，之前不涉及任何配对选择。对这同一处相遇，四步源历史只打开对角的两份 `(λc.λw.c) x`，将各自的 `x` 接到内层 λ 的主体。沿同一历史继续打开另两份，就能给出两项非对角绑定。[逐格计数、源绑定与 Lamping 图查询](S8S10/GroupedSelfLive.lean)都在 Lean 中核过。较短历史的某一格为空，无法推出这个接点应永久禁止那种接线。[ANN 导致的 35 步停机](S8S10/GroupedSelfConsequences.lean)对保留复制请求信息的读回器没有结果，Flatency 的图正规化结果是 `λz.z I I`。[两者的正式比较](S8S10/ConfirmedMeetingChecks.lean)

一种可检验的修订要求每张用于决定接线的表在一条合法历史上整体出现，并且该键任何一份源报告显出的非空格都包含在它的非空格中。量化包括尚未选出 ANN/COMM 的报告。它不把不同历史中的来源拼成一张从未出现的表。[一致性定理](S8S10/PositiveReportSupport.lean)对任意报告关系成立。这里的一致性只保证已准许的接线不冲突。如果有非对角的见证，却没有一张覆盖四格的实际表，修订可能没有答案。`coverage_at` 与 `loses_coverage_iff` 列出精确条件。该关系是数学上的备选规格，全称检查尚无可执行性或局部成本保证。

[与 Flatency 的直接对应](S8S10/ConfirmedLampingSpec.lean)先对固定闭项、接点、脚本及有序四口表证明 `raw_rows`，将四种图查询替换为已有定理给出的源解释。复制事件及其有限历史保持原定义。再用 `rows` 把等价提升到上述带全称条件的读法。`requirements_iff` 表明两种表述对参考语义提出相同要求，整个命题中没有物理机器。`implementation_iff` 另说明若以后给出机器，原来的调度、观察、成本要求均可原样使用。

首次 COMM 之后再做 24 次普通交互，原生网恰剩两对活跃 fan。每一对都有一个由先前 COMM 产生的端点。两处都不属于这版窗口解码器的定义域，因而即使任取源历史也不会产生报告。[31 步轨迹与覆盖性反例](S8S10/ConfirmedCoverageGap.lean)同时适用于经图查询和源查询表述的这个具体参考解释。另有一条原生重放在 COMM 后做两次 ANN，第 37 步读出正确正规形。当时的读法对重放后两处没有许可，从一个成功读回不能推出局部只许 ANN。[重放的逐接点检查](S8S10/GroupedSelfBlocked.lean)

规格本身给出了一条更普遍的[必要条件](S8S10/GroupedReferenceObligation.lean)。固定保留请求信息的根观察，对于任何具有覆盖性和终态健全性的端口解释，第一个接点只许 COMM，之后的两个接点各须有可用证据。前半句由 ANN 的可观察错误推出，后半句由同一条合法前缀和全域覆盖推出，两者均未把相遇类别写进假设。

### COMM 两个输出接点上的四口来源

在第 31 步的两个接点中，正 fan 来自第一次 COMM 的不同输出槽。按原生规则反查正 fan 主口和两个辅助口，可从前一次交互的另一侧定位内层复制的分支 `b`，并按原次序找到外层请求的两个辅助口。负端仍携带同一外层请求，所复制的 λ 体已由分支 `b` 限定。[端口与初始源分叉](S8S10/GroupedResidualPins.lean)给出的条件不读取当前相遇的答案。

记外层 λ 的两份动态副本为 `X₀, X₁`，由第 `j` 份外层复制、内层分支 `b` 得到的 gate λ 为 `Wⱼᵦ`。矩阵的第 `i` 行查询绑定者 `Xᵢ`，第 `j` 列查询 `Wⱼᵦ` 主体内的变量。非对角格要求一个变量同时落在两条不可比较的祖先路径下，因而在任意有限源脚本中都不可能。两条对角绑定则在一条实际源脚本上同时出现。[通用判据](S8S10/SeparatedResidualSpec.lean)刻画了这类分支可区分的端口，并从几何和词法绑定推出结果，不假设源项有 NF。[图端对应](S8S10/GroupedResidualLamping.lean)直接复用有限 Lamping 图轨迹的投影，对同一个检查点后的任意合法源后缀保持逐格的有序表。

在这个例子里，变量的原始地址、动态 `Xⱼ` 和动态 `Wⱼᵦ` 不随合法调度改变。变量自身的完整复制记录依赖打开 gate 的时机，[已见长度 3、4、5](S8S10/GroupedResidualOrigins.lean)。[跨前缀定理](S8S10/GroupedResidualAgreement.lean)逐格比较原始变量地址与这两个动态 λ 的标记，对该格相同的三元组去重。若保留原始变量的完整复制串，则已有两份都获确认、但逐项不同的报告。这一区别只涉及跨脚本比较；对同一脚本，图端和源端读法的完整有序表仍相等。

这个比较还有一个[不依赖具体输入的版本](S8S10/ResidualSingleUseAgreement.lean)。若不同分支的两条祖先路径不可比较，且每个正端 λ 在初始源项中只有一个变量使用位置，只需两份有限历史各自为每个正端找到一个有绑定的列。是哪一列可以由各自的历史独立给出。由这两个条件可证两张表在四格上给出相同的来源三元组，没有假设相同的源 β 顺序、相同的四口表或已有的配对答案。

[调度证书](S8S10/GroupedResidualReports.lean)覆盖此标注的全部极大规约，37 次原生交互后读出源正规形。若只考虑根观察，同一个右侧残余也可由另一条策略选 COMM，43 步后仍读出正确的根。[两种策略的调度定理](S8S10/GroupedResidualRootPolicies.lean)。新解码器在闭项上与旧报告的定义域[互不相交](S8S10/GroupedResidualSeparation.lean)，先前已有来源证据的键保留其全部有序表。随后保留了这一读法的覆盖性反例。[改用全 APP 后](S8S10/GroupedEagerResidualGap.lean)，第一次相遇的 COMM 仍有完整源表支持，下一处的负端直接来自原实参 λ 的主体，这里的两种早期读法均未覆盖。补入[原实参主体的分支来源](S8S10/EagerBodyReports.lean)后，全 APP 的任意极大调度在 24 步读出同一结果。换为全 LAPP，读法在两个同时活跃的接点缺乏证据。[保守翻译反例](S8S10/BodyReferenceLimits.lean)排除了该读法的全部全网停机调度，包括使用其他根观察的情形。

### 一个要在源 β 后才能定位的共同切口

令 `I = λx.x`、`D = λx.x x`、`F = λx.λy.y x`。源规约为 `(I D) F → D F → F F → λy.y F`。在原始项中，`D` 还没有接到 `F`。全 APP 原生网可以先做七次交互，暴露一处来自 LAM 绑定辅助口和 APP 实参辅助口的相遇。此前没有提交任何一次 fan/fan 接线，任何 oracle 都能走这条前缀。前一版全部读法在此处对任意脚本均无报告。[反例和源正规形证明](S8S10/HiddenCutGap.lean)

新的[端口定位判据](S8S10/ResidualCutDomain.lean)允许先做有限的仿射 β 前缀。活着的每个源出现最多有一个残余。为四个辅助口的每个使用和关注位置找到相应的残余后，检查所有使用都绑定到同一个当前 β 的 λ、所有关注位置都在该 β 的参数内。接线选择发生在这些检查之后。为识别直接的一次复制关系，可以在此时的源项上重新标记，再把查到的变量和 binder 地址放回继承了全部复制历史的实际后继。[图轨迹投影](S8S10/ResidualCutReports.lean)证明，任取一个实际 Lamping 检查点，沿普通源 β 后缀传递它的绑定，与此处的四口地址表逐格相符。

对上述相遇，先规约 `I D`，再在 `D F` 的根做 β。左行变量属于左份 `F` 的外层 λ，右行变量属于右份 `F` 的外层 λ，两个交叉格都为空。[精确读表定理](S8S10/HiddenCutRepair.lean)量化所有合法源脚本，保留两次绑定的源地址与完整复制记录。原生参考网的[全 APP 调度](S8S10/HiddenCutSchedules.lean)均在 16 步停机，[全 LAPP 调度](S8S10/HiddenCutFrozen.lean)均在 21 步停机，都读出源正规形。

[任意标注定理](S8S10/HiddenCutMixed.lean)也涵盖全部混合标注。该项只有四个应用位置。在外层应用、`I D`、`D` 的体、`F` 的体这四处，若某处标成 APP，就分别从 21 步扣去 1、1、1、2 步。对固定标注，这个数是每条极大调度到全网停机的原生交互总数。证明以四个应用位置穷尽标注，在每个位置组合上核对一条完整轨迹的所有 fan 接线，再用已有的调度定理量化任意调度。没有对量化的调度设搜索深度或公平性前提。这些数使用配对免费、结构交互计费的参考基线。

[旧读法的冲突分解](S8S10/OldReaderConflicts.lean)和[残余切口与旧读法的相容性](S8S10/ResidualCutReference.lean)适用于任意闭输入。若同一处相遇既允许 ANN 又允许 COMM，两份矛盾证据必已同时存在于普通绑定口读取器内部，或同时存在于分组 λ 读取器内部。反向也成立。覆盖仍单列，尤其要包括补上旧缺口后才到达的站点。

### APP 返回口的一个完整对应条件

考虑一处正端沿 APP 返回线，负端沿 λ 体线，且从这两条原生线能解出同一动态调用者的相遇。令 `Rᵢ` 和 `Cⱼ` 分别是第 `i`、`j` 个辅助口携带的源使用地址集合。对成功的返回口报告，格子 `(i,j)` 中有变量与 binder 的绑定见证，当且仅当 `Rᵢ ∩ Cⱼ` 非空。[逐格定理 `support`](S8S10/ReturnPortAgreement.lean) 同时适用于直接观察、先经过恒等调用、先经过仿射 β 前缀再观察三种读法。地址比较在解码出共同调用者之后才有效，不能把全网所有来自同一源地址的动态副本合并。四格是否有线确定了接线选择，列表中的动态标记仍可因历史而异。

对于这类解码成功的返回口，原有 Lamping 共同红式读法一旦成功，它找到的源 β 本身就能构成返回口读法的复制见证。[两种观察的逐格等价](S8S10/ReturnCutCompatibility.lean)消除了这里原先留下的交叉相容性假设，包括格子形状不支持任何接线的情形。对两端来自同一调用者的编译分叉，再看它们在源变量使用序列中切出哪两段。两个分叉不能在四格都相交；两个对角格都有交点，足以识别出同一棵绑定树里的同一个分叉和相同的分支顺序。[分叉判据](S8S10/ReturnForkIdentity.lean)由编译接线推得，不需要比较运行时 fan 编号。

因此，在既有读法合并成的 `BinderReturnReference.reports` 中，此类端口只有在有限源历史确实暴露一次相应复制，且行与列在两个对应辅助口上的源使用地址列表分别相等时，才允许 ANN。[Lean 充要条件](S8S10/ReturnCoverageSpec.lean)也包括没有任何许可的情形。解码器先核对动态调用者，这个结论不能移用为全网只按原语法位置认 fan 的规则。

复制后读法只可能给出 ANN。一次源 β 后，变量同时落在第 `i` 行和第 `j` 列的两棵复制子树下，两口就来自函数体里的同一处变量使用。由[单格来源](S8S10/CopiedPinSeparation.lean)和[正侧的两处使用不同](S8S10/CopiedPinOrigins.lean)可排除四格全满。

[跨读法定理](S8S10/CopiedReaderAgreement.lean)进一步量化了任意闭输入、能读出该输入的初始网和任意产生历史键。在同一个键上，只要复制后读法有完整报告，原有读法就无法给出 COMM。对原始共同 β，两条正臂各是不同的单元素使用组，负臂无法同时与它们相交。对普通绑定口，两侧读法都能解码时，[正侧两行各有一个不同的 binder，负侧每列只有一个变量](S8S10/CopiedNativeBinding.lean)。该变量在一个快照里只能有一个 binder。其余情形由[端口接线](S8S10/CopiedNativeGeometry.lean)和返回口定理排除。两份报告不必使用相同脚本。原来已经有答案的键保留原来的选择集合，原来没有答案的键可以取得有证据的 ANN。覆盖检查仍须包括新增交互以后才到达的相遇。

[复制后端口的图读回](S8S10/CopiedWireProjection.lean)先固定一条实际的有限 Lamping 图轨迹。上游投影给出一个共同的源快照和该图上的变量绑定。沿此后的普通源 β 步传递这些绑定，在原生端口确定的子树内按源出现顺序枚举，得到的四格列表与直接词法读回完全相等。这个等式无需整个后缀按完整族规约，也无需源项有正规形。代回现行公共规格时，保留原报告对可用脚本的完整族见证要求，只替换绑定的求法。因此保持的是同一台机器、同一 oracle、根观察和费用界的验收结果。

### Ω 在第十一步暴露的缺口

令 `D = λx.x x`，取全 APP 编译的 `Ω = D D`。一段 11 步的原生前缀中有四次 fan 相遇，按顺序各有源证据支持 COMM、ANN、ANN、COMM。在末态，一处等待对的正端来自 COMM 的输出槽 3，负端来自复制 APP 的输出槽 2。之前四类解码器都无法同时定位它的端口。对任何有限源脚本都没有报告，给机器换调度或给查找增加燃料都不能使旧参考关系覆盖这条合法前缀。[原生产生口和无报告证明](S8S10/ReturnCoverageAudit.lean)

库里[复制后端口的读法](S8S10/DynamicCopySockets.lean)能够认出该相遇。它沿两个产生口追踪使用位置，在第二次根 β 后定位复制出来的 APP，再核对哪些变量访问了哪个 λ。[`native_reports`](S8S10/CopiedReturnReference.lean) 将这一读法按脚本与整份四口表并入参考关系，定义适用于任何闭输入，两种读法有重叠时不设优先级。这里使用的图重放要求有限族历史满足已有的完整性条件，无需整个源项有正规形。[修补后的同一条前缀](S8S10/CopiedReturnOmega.lean)上，两处等待相遇都只允许 ANN。按任一顺序继续交互都有 13 步合法轨迹，所得图相同。此例没有推出新关系对所有可达前缀的覆盖。

对能在原始源项定位到共同 β 的相遇，可直接从输入语法计算四格中哪些格有绑定。[两种端口角色的等价定理](S8S10/InitialCutDecision.lean)覆盖原读法的整个共同红式分支。子树与子树相遇要有共同使用位置，且两边焦点之下存在同一个实际源节点。binder 与子树相遇也要有共同使用位置，且子树中确有变量绑定到所选 λ。这些条件可由图上的绑定观察验证。只检查地址具有某个前缀还不够，例如闭项 `I I` 的一个地址越过变量叶子，仍能通过前缀检查，却没有任何绑定线。[Lean 反例](S8S10/ReturnCutWires.lean)

对于开放错绑例的首次相遇和重复调用例的两处指定相遇，也已[逐脚本核对并入前后的四口表](S8S10/CopiedReturnCalls.lean)。前者只允许 COMM，后两处各自只允许 ANN，证明量化所有达到相遇的相应前缀，没有要求两种机器按同一顺序规约。`C2 C3` 则有多种读法能够同时定位的端口。对原先只允许 ANN 的相遇，新增读法不能贡献 COMM。对原先只允许 COMM 的相遇，检查实际产生口即可排除新增读法，证明无须枚举这个 Church 项的源规约历史。[扩展后的调度定理](S8S10/CopiedReturnChurch.lean)仍给出全 APP 的 36 次结构交互和全 LAPP 的 89 次结构交互，根结果均为 `C9`。

## 不同的读法怎样共同规定一次相遇

[合并后的参考关系](S8S10/BinderReturnReference.lean)按产生交互和输出口识别同一处相遇。它接受几种可以独立核对的证据：一个源快照中的变量与 λ，一次 β 前后的复制对应，Lamping 子树上的访问路径，分组 λ 辅助口的逐行读回，以及沿恒等调用或一段仿射 β 规约传递的 APP 返回线。任一种成功读法都可以贡献绑定。若两个合法报告给出相反接线，规格的 `Reference.sites` 就不成立。多种读法都失败，也不能默认为 COMM。实例的期望答案、物理编号和源项是否有正规形都没有用来选择读法。

一次 β 的使用点位于函数一侧，实参中的旧变量位于另一侧，它们的标记路径已经分开。新 λ 的路径延伸自使用点，不能是这个旧变量的祖先；在任意另一条源历史上也一样。[跨历史的排除定理](S8S10/BinderSocketSeparation.lean)因此对所有符合该接线形状的相遇成立。与源 β 前后读法同时比较时，同快照读法如果有报告，四格都空。上次留下的混合一致性义务由此消去，两种读法的合并一致性等价于同快照读法自身的一致性。

[端口对应](S8S10/BinderPortExposure.lean)进一步区分两个条件。在同记录 binder 确实可用等可检查的情形下，原始语法和端口记录可以算出唯一的候选四口表。还须有合法源脚本真的暴露那批 λ 和变量，候选表才可用于参考网。条件不足时，[参考关系](S8S10/BinderSubtreeReference.lean)仍允许用完整源历史和图上的绑定核验配对。规范中使用的全局查询不赋予候选 BK 在一次局部交互中遍历整张图的权限。

| 同一参考关系的检验 | Lean 已核对的结论 |
| --- | --- |
| 开放错绑例与重复调用例 | 在指定相遇处，对每条源脚本、每份四口表，新旧读法等价。前者第一次相遇只允许 COMM，后者两个调用各自的指定相遇只允许 ANN。[源报告与原生前缀](S8S10/BinderReferenceCalls.lean) |
| `C2 C3` | 全 APP 的六处和全 LAPP 的十八处用同一参考关系、同一根观察验收。两种标注下的所有极大调度分别在 36 和 89 次结构交互后读出 `C9`。[调度定理](S8S10/BinderAndSubtreeExamples.lean) |
| 含 Ω 的闭输入 | 仅凭两种 binder 读法，有一处真实相遇在任何源脚本上都没有答案。加入图上的子树读法后，这处相遇只允许 ANN。整个源项没有 β 正规形。[反例与补足](S8S10/BinderAndSubtreeExamples.lean) |
| 恒等调用后显露的两条返回线 | 17 次没有 fan/fan 相遇的结构交互后，两处相遇同时活跃。原先的 binder、子树和分组 λ 读法都没有报告。已有的返回口与恒等调用定理为两处分别给出 ANN。[两个返回口](S8S10/BinderReferenceCalls.lean) |
| 仿射规约后显露的两条返回线 | 另一个闭输入中，16 次结构交互后有两个活跃相遇。沿先前的仿射 β 传递绑定，在同一参考关系中为两处排除了 COMM。[仿射返回口](S8S10/BinderReferenceCalls.lean) |

[`BinderReturnReference.specification_iff`](S8S10/BinderReturnReference.lean) 把这份源参考关系代入公共命题。参考侧要对所有可达相遇证明覆盖与一致，要对每个实际停机的闭输入证明读回与 Lamping 的 needed 求值结果相同，还要为每个有 β 正规形的全 LAPP 输入给出一条全网停机轨迹。物理步骤的对应和参数化成本界单独保留。这是验收条件的等价式。上表没有证明其全称前提，也没有给出一个实现。

## 在同一次 β 复制里，何时只能选 COMM

设实参里有一个 λ，记为 `b`。正 fan 的两臂各给出函数体里的一组使用点，负 fan 的两臂各给出实参里的一组变量。先按原生端口的限制筛变量。在第 `i` 行、第 `j` 列，每个使用点 `m` 与每个原先绑定到 `b` 的变量 `x` 产生一条线。线的两端分别是这次代入产生的 `x` 的副本和 `b` 的副本，都带上 `m` 的记录。原来绑定到实参外某个 λ 的变量仍绑定到那个 λ，不能填入这一格。[逐格定理 `factor`](S8S10/BinderBirthRectangle.lean) 保留每条线的顺序和重数。

于是一个格子有线，恰好要求该行有使用点、该列有合格变量。若两个对角格都有线，两个交叉格也一定有线，在公共规格的辅助口接线下就排除了 ANN。两行、两列都有见证时恰好得到 COMM，缺一行或一列就得不到答案。这一结论量化所有成功定位到这种源 β 的相遇及其有限源历史，允许源项没有正规形。[混合读法的一致性等价式](S8S10/BinderBirthRectangle.lean)给出的交叉冲突条件，现已由[跨历史的排除定理](S8S10/BinderSocketSeparation.lean)消去。

这里可以直接用 Lamping 的图解释定义规范中的线。[图读法](S8S10/BinderBirthLamping.lean) 的 `Geometry` 只定位旧 λ、使用位置和变量，不查询变量绑定到谁。对闭源项，在初始 Lamping 图上查访问路径，再沿任意合法的有限源前缀传递这些绑定，即得到和源 β 后词法查询完全相同的四张列表。若已有一条实际 Lamping 图轨迹，`projected` 经由 [Flatency 的有限轨迹投影](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/LabelledTraceProjection.lean#L63) 取得一个共同的源快照。此后在任意有限源后缀上，所有符合条件的端口都可用同一张图的绑定核验，无须把该后缀同步成 Lamping 图规约。

`BinderBirthLamping.specification_iff` 固定候选机器、参考 oracle、终态观察和成本界，也允许其他相遇保留任意既定读法。对这类端口换用图定义，接受的方案不变。该定理没有构造局部 BK，也没有给原生机器免费提供图查询。对 [全 LAPP 的 `C2 C3`](S8S10/FrozenSocketBirthSchedules.lean)，第 2、3、9、10 处可以进一步用 [`SameCopyBinding.owner`](S8S10/SameCopyBinding.lean) 获得完整表。判据要求原词法 binder 的同记录副本确实出现在当时的快照里；单有相同的原语法地址不足以认定绑定。

## 同一处相遇的两端分属一次源 β 前后

全 LAPP 的 `C2 C3` 有四处相遇，正侧端口给出一次复制后产生的 λ，负侧 splitter 仍以代入前的变量命名。拿这两批标记直接比对，每处都会得到四个空格。沿源 β 把旧变量送到新位置，再读它实际绑定的 λ，可以恢复原先独立核实的四份表。以下按见证轨迹从 1 开始编号。其他调度用产生交互和输出口认出同一处相遇。

| 相遇 | 所核对的源 β | 四格中的绑定数，按行排列 |
| --- | --- | --- |
| 2 | 根部 | 1、2、1、2 |
| 3 | 根部 | 1、1、1、1 |
| 9 | 根 β 后进入 λ 体 | 1、2、2、4 |
| 10 | 同上 | 1、1、2、2 |

[单步定理](S8S10/BinderSocketBirth.lean)先从原生接线恢复两个正辅助口上的使用点和两个负辅助口上的旧变量。在提出的源 β 前检查，使用点属于被收缩的函数体、负侧变量位于实参、要复制的 λ 也在实参内。对每对使用点 `m` 和变量 `x`，均得到实际后继出现 `inserted m x`。其 binder 由代入前的词法 binder 算出。实参内部的 binder 随复制移动，捕获自外围的 binder 仍在外部。最后才把该 binder 与正辅助口的 λ 核对，保留匹配的线。全库规格中这一读法的 [Lamping 输入图版本与源版本等价](S8S10/BinderSocketBirthReplay.lean)。

第 14、15 处说明为什么需要验证源 β。那里也有相似的 splitter，但负侧变量的复制记录已经包含正侧的某个使用点。在同一个红式里，使用点在函数体中，被代入的变量在实参中；两者的源路径须满足应用两侧的位置关系。这两处违反该条件，故所有合法源前缀都排除了此读法。它们由同快照读法核对。[反例及调度定理](S8S10/FrozenSocketBirthSchedules.lean)用这两种报告覆盖 18 处，并证明所有成功报告的有序四格相同，所有极大调度仍在 89 次结构交互后从根读出 `C9`。

[相邻 Lamping 图定理](S8S10/BinderSocketBirthReplay.lean)用 Flatency 的族重放，在完整的既往族历史及当前单成员族条件下，得到同一条 Lamping 轨迹中一次物理 β 前后的两张图。对每个候选 binder，后图的变量绑定回路存在，当且仅当前图有一个会被这次源复制送到该 binder 的绑定。这两个额外条件限于相邻图见证。源单步对应及后续任意有限规约的祖先查询均不要求族完整或源项有正规形。实例中第 2、3 处可共用一对图，第 9、10 处可共用另一对图。第 2 处选定的一条线随后又被复制三次，三个不同 λ 地址均追溯到同一正辅助口上的 binder。

## 哪些判断可以直接交给 Lamping

[终态验收的等价定理](S8S10/NeededResultSpec.lean)适用于任意源报告关系、参考观察器、局部机器和成本函数。对一个闭项 `t`，两种写法接受完全相同的方案。

* 对任意 APP/LAPP 标注，一份有效的全网停机证书必须读出某个 `v`。这时须能推出 `encode t` 有 β 正规形，并且 Flatency 的 `normalizeNeededGraph` 恰好返回 `encode v`。若把“有正规形”写成这条健全性的前提，发散源项错误停机就不会被检出。
* 对全 LAPP 加根 NFRC−，若 `encode t` 有 β 正规形，则须有一份原生停机证书。Lamping 的 needed 顺序只用于确定比较值。S8S10 的证书和候选机器仍使用各自的交互规则。[任意物理停机轨迹](S8S10/NeededResultSpec.lean)也有同一结果，包括所有变量的 de Bruijn 索引。
* 对任意有限前缀，相遇的覆盖和跨调度相容仍各有一个义务。局部精化及对新增 BK 节点、交互的收费保留原定义。上游求值器的运行步数不进入成本式。

对一次中间相遇，根结果相同不足以说明四个辅助口保持了绑定。[有限轨迹对应](S8S10/BinderSocketExclusion.lean)直接用已封装的 Flatency 有限轨迹投影，把闭输入的任意一段 Lamping 图轨迹投到一个源快照。该图所有由根访问的变量、binder 查询都在这同一个快照上核对。每条成功绑定的动态 binder 都属于从变量复制历史计算出的有限候选集。这个结论没有源正规形前提，也没有把任意一段 S8S10 轨迹认作一段 Lamping 轨迹。

[源出现的后缀性质](S8S10/SourceSuffixWords.lean)给出一项可复用的排除判据。把一个出现的复制记录依次写下，末尾加上原语法地址。如果两个词中一个是另一个的真后缀，对应出现就不能同处于一次源快照。一次 β 产生的新词，由函数体里的使用点词接上实参中的原词组成；实参原词随这次代入从原位置移除。结合候选 binder 后，如果负侧变量的每个可能 binder 都与正侧必需的 λ 冲突，单快照读法在任何有限源脚本上都不可能成功。全 LAPP 的 `C2 C3` 中第 2、3、9、10 处相遇正是如此；[实例证明](S8S10/FrozenBinderWitness.lean)现在只检查有限端口名及其候选 binder，即可排除这四处单快照读取。其他读法仍可为它们出具报告。

这划出了规范还要说明的地方。上游定理的输入是 Lamping 图或 λ 项。要让它解释任一可达 S8S10 相遇，还须把两个产生交互及其四个输出来源对应到源绑定或 Lamping 路径，并证明这些见证跨原生调度相容。这个对应可以使用不收费的数学见证。某个局部机器能否只凭相遇两端算出合法答案，以及计算要花多少步，属于后续实现定理。

## 用有限停机轨迹验收参考读回

对一个闭输入和一组 APP/LAPP 标注，取一条原生停机轨迹。每次 fan 相遇都按两个产生交互及其输出口命名。若能为每处找到一个独立源报告，且所有能在该处选出接线的报告都选出同一位，便可由[调度定理](S8S10/TerminalReportTables.lean)推出所有极大调度都停机，结构步数相同，终图逐端口同构。见证轨迹可以由任意策略找出。每个选择都要再用源报告验证。全体报告的四格列表相同是一个更强的可选结论。

[公共规格的充要条件](S8S10/CertifiedBookkeepingSpec.lean)保留可达配对的覆盖和调度相容，因而可以准确实现参考 oracle。终态正确性要求每份证书的终图都能读出一个 Lamping 认可的结果。由于源正规形唯一且观察器是单值的，这一条已推出终态观察对调度稳定。保守翻译完备性要求每个有源正规形的闭项在全 LAPP 下有一份证书。这两条分别量化所有已有证书和至少一份证书。两条都不允许把源正规形存在作为有限前缀绑定正确性的前提。[驱动器和证书的对应](S8S10/TerminalReportDriver.lean)还允许用同一终止条件触发物理成本验收。候选的局部结构精化和原参数化成本界保持原样。

全冻结的 `C2 C3` 在第八次相遇之前，早先的请求者和后来的两个 λ 副本没有共同的源快照。子分叉在这两个端口上分别缩小了一个使用点区间。恢复缩小之前的对象，再按实际源 β 的代入把使用点送到两个副本，[残余定理](S8S10/IntervalSocketResiduals.lean)得到两条对角绑定。四格分别有 1、0、0、1 条线。在[同一次 Lamping 图 β 前后](S8S10/FrozenEighthResiduals.lean)，前图确定请求者，后图逐口排除两条交叉绑定。

[全冻结例的调度结论](S8S10/FrozenBinderSchedules.lean)使用原生 binder 辅助口、复制窗口和 COMM 后继分叉的读法。对于该标注的每条可达调度前缀，每个活跃 fan 对都对应见证轨迹中 18 处之一。成功报告逐格相等，每处至少有一份报告。每条极大调度都在 89 次结构交互后从根读出 `C9`。较早的[单快照覆盖反例](S8S10/FrozenInputWindowFrontier.lean)继续适用于其中指定的旧读回器。

## 同一个输入图读回器在两种标注下能走到哪里

从有限源 β 脚本中的任意变量地址出发，先取得该出现的标记，在初始 Lamping 图中查原 binder，沿复制记录得到动态 binder 标记，再回到当前快照找到它的地址。[地址对应](S8S10/InputGraphSocketBindings.lean)证明该查询与快照的词法绑定完全相等，也包括地址没有 binder 的情况。这个定理只要求闭输入和一段合法有限源展开。

[合并后的报告关系](S8S10/InputGraphCopyWindows.lean)保留各读法给出的所有表。它包括分组 λ 端口、COMM 后继分叉、源实参的编译分叉、由四口共同定位的单次 β，以及由动态 binder 和使用点定位的复制窗口。实参分叉的源 β 由语法、初图接线和产生口推出，并为整个已识别的后继链提供父列绑定见证。[分叉覆盖](S8S10/InputGraphSpineBindings.lean)。各读法可以同时出具证据；在实参分叉和先前的后继分叉读法重叠处，所有合格脚本给出的四个有序列表完全相同。[重叠对应](S8S10/SharedInputGraphSpec.lean)。把这些读法与对其他相遇的固定解释一起换成输入图查询，不改变对局部机器、根观察或成本函数的验收。

**全 APP 的 `C2 C3`。** 在见证轨迹上有两次 COMM 和四次 ANN。六处的源见证都可用同一次根 β。对任意已到达的前缀和任一等待相遇，[调度定理](S8S10/WindowedChurchSchedules.lean)从其产生口恢复对应位置，证明所有准许的源报告逐格相等，而且确有一份这样的报告。这里没有备用 oracle，规则也没有读取样例序号。36 次结构交互及根观察读到 `C9` 沿用已经验证的调度和读回证明。这是一个输入、一种标注上的完整覆盖。

**全 LAPP 的同一项。** [有限前缀证明](S8S10/FrozenInputWindowFrontier.lean)从保守翻译出发，前 34 次原生交互都满足先前三类报告的准入条件。下一处的正 λ binder 端与负 LAPP 实参端都来自动态拷贝。动态窗口读到 ANN，合法源见证先收缩根，再收缩 λ 体中的红式。任意支持这处相遇的脚本都至少要两步，因为所需函数 binder 的复制历史非空，在源初态中没有这个标记。

跨过这次 ANN 后，第 35 步后的下一个活跃对仍未覆盖。此处对所有源脚本都没有当前读法的报告，故仅增加搜索深度无法修复。该结论只排除了这套端口读法的全域覆盖；`C2 C3` 本身有正规形，既有另一种准入关系也已有全冻结、89 步读到 `C9` 的[存在性证明](S8S10/FrozenChurchBindingRuns.lean)。

第 35 步后的缺口还给出一个关于源窗口的反例。直接从该活跃对的产生历史读出正侧 λ 端和负侧 LAPP 实参端，两边的移动请求指向同一个动态 caller，但两个对象历史各含两个副本。根 β 后可以找到 caller，λ 体内的下一次 β 后可以找到两个 λ 和相应的变量，此时 caller 已不存在。对这一个输入穷尽合法的源 β 展开，证明没有任何快照能同时容纳这个 caller 和这两个 λ 中的任何一个。因此，即使把两个 λ 拆成两份独立的单快照见证，仍然不够。[快照不相容](S8S10/FrozenDisjointCheckpoints.lean)。

这两份后来的绑定可以独立核实。两个变量都是同一源 `var 0` 的副本，两个 binder 也有相同的源 λ 地址。只要变量标记仍存在，它在这两个 λ 中所绑定的那个恰与它有相同的复制记录。证明对所有可达的带标记源快照成立，并给出二者实际同时可见的快照。这里尚未把这两条绑定连回早先请求的左右辅助口，故没有据它们判定第八次相遇应当 ANN 还是 COMM。完整端口语义需要能表达这种跨快照对应，或者证明另一种路径解释覆盖了它。

两个时刻可以放在同一条真正的 Lamping 轨迹上。[相邻 Lamping 图的对应](S8S10/FrozenCheckpointGraphs.lean)复用既有的完整族重放，保留其中一次物理 β 的前后两张图。在前图，正负移动请求的左右使用点分别读出相同的两条臂，每个使用点都通过根访问的绑定回路核实其 caller。在后图，两个变量分别通过绑定回路认出相应的 λ 副本并排除另一个。这给出了时间顺序明确的两个图见证；把两次读取组合成 S8S10 的四口接线判据仍待证明。

## 以 Lamping 为参照的验收条件

给定闭 λ 项，参考端判断根部结果时可以直接使用 `LampingResult t v`。它说从该项的 Lamping 初图出发，存在有限轨迹到达一张图，根部读出 `v`，且 `v` 通过 β 正规形检查。[两者的充要关系](S8S10/LampingNormalResult.lean) 已经证明。正向直接调用 Flatency 的[有限轨迹投影](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/LabelledTraceProjection.lean#L63)，反向使用其 [needed 求值器](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/NeededGraphExecution.lean#L154)。needed 调度仅用于取得一个 Lamping 结果见证。S8S10 的物理调度仍可任选活跃对。

[验收等价定理](S8S10/LampingInputReportSpec.lean) 固定源报告、两个观察器、局部机器、图解释和成本函数。它把「存在一个准确实现报告的参考 oracle，且候选满足公共规格」归结为以下三组义务。

1. [参考网](S8S10/ReportReferenceCriteria.lean)。可达的活跃 fan 对要有答案，且同一处被消费的正主口在不同调度上不能提交相反答案。终图读回对调度稳定。任意 APP/LAPP 标注下，参考驱动器若全网停机，必须实际读出 Lamping 认可的结果。对全 LAPP 加根 NFRC−，若源有正规形，还必须证明驱动器可停机。这里能用一个驱动器验收所有终止调度，靠的是前述有限调度定理。只检查一个驱动器的测试输出不够。
2. [物理对应](S8S10/PhysicalAddressReadback.lean)。候选的局部规则须实现参考结构步，管理步、活跃对和实际接线要满足原规格的精化条件。终图可保留共享和 BK 信息；根观察须给出正确绑定。规范没有规定运行时做 η 规范化。
3. [读回与计费](S8S10/ReportBookkeepingProblem.lean)。有了上述对应，每个参考机可停机的输入和标注，只需给一条实际停机执行，其物理根观察与 `LampingResult` 等价，且总开销落在指定的 `F(n,u)` 内。这里 `n` 是编译后节点数，`u` 是实际提交的 S8S10 结构交互数。原有调度定理把这一条执行的保证传给其余调度。初始插入和以后创建的管理节点、每一次物理交互都要计费，参考端免费取得配对不减免结构步。

参考报告只需在由这些报告许可的前缀所能到达的活跃相遇上覆盖、相容。先从同一个前缀分出两条有限轨迹，即使允许随后自由追加原生交互，[具名提交定理](S8S10/NamedFanAgreement.lean) 也表明，能够使两侧「哪个正主口提交了哪个位」的集合相同，当且仅当每一处可达相遇至多允许一个位。主口沿产生它的交互和输出口命名。在含 Ω 的[闭项检验](S8S10/ReachableReportExamples.lean)中，故意在不可达位置加入冲突报告不妨碍这一性质，把同样的冲突放到真正的相遇上则立刻破坏它。删掉所有报告仍满足「至多一个」却会卡死，所以覆盖须单列。这是准确实现一个确定参考 oracle 的要求；单独的根观察等价可能区分不了两种接线。

[输入图和有限历史的替换](S8S10/InputGraphMeetingSpec.lean) 已经涵盖两类物理端口。对其中沿 COMM 正输出到达负分叉子节点的一类，[覆盖定理](S8S10/CopiedFanCoverage.lean) 给出更具体的充要条件。只有 COMM 可能得到报告，得到它当且仅当某个有限合法源展开能核实父列里的动态绑定。物理端口来源保证四格都有候选；[分叉非空性](S8S10/FrozenRequestInhabited.lean) 从编译分叉的真实使用点推出此性质，允许负 fan 自身已被复制。候选出现还需通过源绑定检验。同一个窗口可沿任意有限条已识别的后继分叉复用，源项可以发散。

其余类别的报告在定理中作为参数原样保留。要取得一台对所有闭项都有意义的具体参考机，还须固定这些端口的解释并证明可达处有足够见证，证明通常带共享的 S8S10 终图能读回源结果，以及全 LAPP 翻译的停机方向。这些是参照系自身的可信性义务。给出满足参照系的高效局部实现可以另做。

## 用输入图替换已识别端口的读法

S8S10 的端口先由原生接线和产生它的交互定位。取得变量的原始地址 `v` 以后，词法 binder 一定是 `v` 的前缀。[图查询](S8S10/InputGraphBindingLookup.lean) 对这些前缀调用现有的 Lamping 绑定回路查询，返回有合法回路的 binder 地址。对任何匹配的可执行图，它的结果与 `binderAt` 相等，包括没有 binder 的情形。初始图取 Flatency 的闭项编码。沿合法的有限源历史，使用已证的复制记录传递这个 binder，能得到当前变量的动态 binder。这里没有给查询提供预期的配对位。

两种产生口可以共用这个查询。[λ 复制的分组端口](S8S10/GroupedInputGraphRead.lean) 允许一臂代表多个源使用。每行的两列取自同一个源前缀，两行可以取自同一合法脚本的不同前缀。[COMM 后的子 fan](S8S10/InputGraphMeetingSpec.lean) 先检查父列，再沿实际产生口读取子表。负端在前者是 λ 的体端口，在后者是词法分叉的剩余节点。Lean 证明两种识别在闭项的编译网上不重叠。图读法与原来的两类源报告逐表等价，连空格、顺序和重数也保留。公共规格中的 `other`、参考 oracle、物理实现、根观察和成本界均不变。

全 APP 的 `C2 C3` 可以检验覆盖范围。[逐处审计](S8S10/InputGraphMeetingExamples.lean) 的那条原生轨迹有六次 fan 相遇，依次是两次 COMM、四次 ANN。上述两类端口只识别第二次。这一处在源根 β 之后得到四口见证，下一次源 β 又使父列失去见证。把读表限定在所给源脚本的最后状态，会漏掉这次有效的 COMM。其余五处在这两类读法中不会因为延长源脚本而产生答案；已有的 [Lamping 相遇证明](S8S10/LampingChurchBindings.lean) 覆盖它们。

[替换定理](S8S10/InputGraphReferenceSubstitution.lean) 只要求在原参考关系可达、且端口类别被识别的活跃相遇上证明新旧允许的选择相同。被识别的位置必须有新读法的证据，缺失时不能回退到旧读法。定理不要求全局唯一选择或源正规形。[在全 APP 的 `C2 C3` 上应用该定理](S8S10/InputGraphChurchSchedules.lean)，得到逐帧相同的有限规约，以及所有极大调度的相同结论。36 步和读出 `C9` 均直接由已有相遇分类、调度与读回定理推出。全库的正确性规格仍保留对一般输入的端口覆盖、终态读回和全 LAPP 完备性的义务。这里的图查找与源历史搜索都是规范取证；实现的管理步仍单独计费。

## 规格借用 Lamping 的哪一层

候选 BK 的验收要回答两个可以分开验证的问题。第一，S8S10 一次实际相遇的每个辅助口代表哪些动态变量和候选 binder。第二，给出这些候选后，哪些变量确实由对应的 λ 绑定。第一问依赖 S8S10 的编译和原生接线；第二问可以直接交给已有的共享图读回定理。

给定源状态及其匹配图，[绑定对应](S8S10/LampingProjection.lean)把源词法查询等同于图上的变量访问路径。对指定的初始 β，[本库的适配](S8S10/LampingSourceRealization.lean) 调用 Flatency 的有限暴露及族重放定理，取得一张实际可达、与 β 后态匹配的图。在本节的父子分叉类上，一次暴露就够所有行、列和候选 binder 使用，也可以分别使用不同的合法图见证。这里关心的是报告相同，两台机器的节点编号、调度、物理步数都不必对应。

[公共命题的等价式](S8S10/CommForkSpecification.lean) 把源报告换成路径报告，保留同一个候选实现、参考读回和成本函数。它对尚未覆盖的报告关系 `other` 原样参数化。完整规范仍需要给任意可达相遇一个独立于候选 BK 的解释，明确终态共享的观察以及全冻结翻译的终止义务。提出这几条义务和证明某个局部算法同时满足它们，是两个不同的里程碑。

### 初始图能核验哪些动态绑定

给定闭项、任意一段合法的有限源 β 历史和一个变量标记，可以把图访问限制在初始 Lamping 图上。[历史查询](S8S10/VariableHistorySearch.lean) 从实际收缩的红式取得 binder 的使用点和实参中的变量。它为保留下来的标记传递旧记录，为新标记补上产生它的那次复制。每个仍存在的变量都有记录。在固定脚本里，同一标记的嵌套复制记录唯一；这用到了每步以前的标记字不能互为真前缀。[记录唯一性](S8S10/VariableHistoryUnique.lean)

沿记录回到原变量后，只需在初始图上查它和原 λ 的一条绑定路径。随后的每次插入，使用已有的 `copiedOwner` 定理更新动态 binder；若 binder 在复制区域之外，仍指向原来的动态 λ。[路径与绑定的充要条件](S8S10/VariableHistorySeed.lean) 复用 Flatency 初始编码的匹配定理和绑定回路对应。不同动态变量可以共用一个原变量的图查询。在重复调用例中，真实记录和一种错误的分组能产生相同的扁平变量标记，查询会拒绝错误分组。两种调用顺序只需同一条初始绑定路径，就能恢复两个不同的动态 binder。

有限端口查询分开给出准许观察的候选行和输出的四格。只对这些候选变量的原始地址准备路径表。[有限历史上的读表](S8S10/FiniteBindingQuery.lean) 对每个合法前缀与直接查询源绑定逐项相等，也保留缺失、空格、顺序和重数。若整条给定脚本含非法后缀，则将其拒绝。[有界搜索](S8S10/FiniteBindingSearch.lean) 可以从当前项的红式中自行选步，并返回能独立重放的源脚本。预算是源 β 步数，用尽时只排除预算以内的见证。

对下面这类 COMM 后的相遇，[公共规格等价定理](S8S10/CopiedFanInputRead.lean) 无条件允许在闭输入上把源报告换成初始图路径加有限复制记录的报告。这里仍需 S8S10 给出端口候选及窗口。若另行要求在**中间图本身**找到所有结果绑定，则仍适用后文的可达图覆盖条件。两种图见证的要求不同。[实际调度上的有界查找](S8S10/CopiedFanSourceSearch.lean) 对任意参考 oracle 的可达前缀成立。返回一个位，当且仅当预算内存在这样的源报告；没有要求某个候选 BK 运行这个搜索，也没有把它的代价混入 S8S10 的参考成本。

[已检验的实例](S8S10/InputLoopSearchExamples.lean) 中，`C2 C3` 的六个动态绑定只查两个原变量，两个原变量都由实参最外层的 λ 绑定。就这一处相遇，搜索得到 COMM 的最小源预算是 2。另一个闭项含有不会消失的 Ω，没有 β 正规形；源展开可以先在 Ω 中走任意有限步，两种实际物理顺序下仍读到同一张表。

### 负分叉也被 COMM 复制以后

取编译树上的一条父子边。如果正 fan 在父分叉处做了 COMM，新生的正 fan 沿所选辅助口继续到子分叉，前后两次 COMM 各自产生的负副本可以依照原生输出口配成两对。这样的复制还可以重复。[识别器](S8S10/CopiedFanEdge.lean) 分别从两个负 fan 的产生记录回溯，检查复制臂、移动方向和基底上的实际接线。它只查看以前已发生的 COMM。Lean 从这些条件推出同一个动态 binder 和精确的父子使用区间。保留原始 λ 地址或词法分组都会丢失复制臂的信息。

在下一次相遇，从其正主口的产生交互恢复上一处父相遇，再用当前负主口识别那一对子分叉。[两端口独立计算](S8S10/CopiedFanReports.lean) 表明，子格恰好是父列中变量来源属于所选子臂的条目，保留顺序和重数。这个恒等式也适用于全空的观察。要拿它给出 BK 答案，还需要一个合适的源窗口。[窗口判据](S8S10/CopiedFanWindow.lean) 在合法有限源历史的某个快照逐项查父列的候选变量和动态 binder，要求每项的实际绑定都能查到。它不查子表或本次配对位。窗口一旦成立，同一相遇在所有合格窗口上有同样的四格。这份见证还可以沿后续任意有限段已识别的分叉继续使用。对一个源项有正规形不作要求。

[图报告定理](S8S10/CopiedFanGraphWindow.lean) 给出这类源报告可换成 Lamping 路径报告的充要条件：每个实际能给出源报告的产生键，至少有一个合格窗口带有匹配的可达 Lamping 图。同一张图能核验其余窗口以及上述后续分叉。对于 Flatency 的完整有限族历史，[重放定理](S8S10/CopiedFanSpecification.lean) 直接取得图见证，任意两份合法重放可分别用于父表和子表。没有断言每个任意的有限 β 前缀都满足上游的族历史条件，也没有断言每个可达 fan 相遇都有这样的窗口。

[全 LAPP 的 `C2 C3`](S8S10/CopiedFanChurch.lean) 在 37 次原生交互后，暴露一个负端已经被复制的相遇。只交换过去 COMM 产生的两个负副本，它们仍有相同的词法分叉和使用组，但同源 λ 的动态调用不同，识别器拒绝错臂。第一次源 β 后四格都有定义且全空，该历史还没有合格窗口；再在 λ 体内做一次 β 后，四格的见证数是 `1,1,2,2`。根据父列中真正存活的变量推出 COMM。已有的两步源展开对应的可达 Lamping 图，足以核验该处所有合格窗口的每个变量和 binder。

### COMM 后沿实参的编译分叉继续走

设初始红式为 `(λx.B) A`，`A` 中有 `λy.P`。复制这个 λ 时，从 binder 口产生的正 fan 可以遇到 `y` 的原始分叉。一次 COMM 后，沿该分叉某个辅助口产生的新正 fan 又可能遇到子分叉。[识别程序](S8S10/CommForkRecognition.lean) 从待交互的两个主口恢复这条有限路径，每一段都核对产生交互、输出口和编译输入中的边。它允许任意有限深度，不读当前相遇的配对位；负主口在这条路径上来自原始编译分叉。

固定一处相遇。设左臂 `i` 代表 `x` 的一组使用位置，右臂 `j` 代表 `y` 的一组使用位置。该格的列表先按左臂中的使用位置区分实参副本，再按右臂中的出现列出变量及其动态 binder。两个分组各臂都非空，源替换确实产生了每个组合，所以选出 COMM。检查其四条原生新线时，从两个端点独立读出的列表逐项相同。[源绑定和四格顺序](S8S10/CommResidualBinding.lean) · [原生接线和端口读数](S8S10/CommResidualPorts.lean)。

子分叉占据父臂的哪一段，可以直接由两个负 fan 的标签和连接它们的那一根线推出。[编译边定理](S8S10/CompilerForkWire.lean) 证明两者有同一个源 binder，且所选父臂整棵子树就是子分叉。对有限长分叉链，逐边检查标签、接线就等价于原先还要核对词法区间的检查。这个编译器结论也适用于开放项。对上述 COMM，依照子臂的使用位置过滤父格，恰好得到子格，包括原来的顺序和重数。[两份报告的继承定理](S8S10/CommForkSubdivision.lean) 允许父、子使用独立的源窗口；在闭输入上，公共图报告也可各自选取自己的 Lamping 图见证。

[有限历史上的对应](S8S10/CommForkHistories.lean) 允许源 β 发生在合法前缀之后，只须该处带来源标记的红式仍与输入一致。任意多次位于不相交子项中的规约满足这一条件。报告取在该次 β 的后态，之后的合法源后缀不影响已经记录的表。闭输入只需一次 Lamping 有限暴露，即可用同一张可达图逐个排除错误 binder。把这类相遇同原有两个 λ 产生口的读法合并，两者的定义域不重叠。在公共规格中用图路径表替换源绑定表，[等价定理](S8S10/CommForkSpecification.lean) 保留了既有的调度、读回和成本义务，不要求实现维护 Lamping 图，也不推出所有可达相遇均有表。

[实际规约例](S8S10/CommForkRun.lean) 是 `λk. k ((λx.(x x) x) (λy.(y y) (y y))) Ω`。根部的 NFRC 可以先走或后走，左右子相遇用到的正 fan 编号分别为 `30/31` 或 `33/34`。两种顺序上的五次交互都由参考关系接受，包括父、子两次各自有源依据的 COMM。对每个子相遇，四格见证数按行是 `1,1` 和 `2,2`。任意有限次 Ω 规约可以先于所选源 β，整个项没有正规形。


### 第一次源 β 可以直接借用哪张 Lamping 图

取源项任何位置的一次初始 β `(λx.B) A`，编译器给 `x` 的一个分叉，以及 `A` 内选定的 `λy.P`。两组端口取自复制这个 λ 的同一次原生交互的两个输出。对分叉任一臂中的每个 `x` 使用位置，替换都在该位置产生一份可唯一定位的 `λy.P`。这允许两臂各含多个使用点，也允许 `A` 引用外层变量。逐口定位本身无需闭性。对整个输入闭合的情形，检查其四口绑定也无需正规形。[编译器分叉与动态位置](S8S10/FirstForkSockets.lean)

[图见证定理 `witnessed`](S8S10/FirstForkCertificate.lean) 复用 [Flatency 暴露指定初始红式的定理](https://github.com/Flatency/lamping-formalization/tree/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping)，经由既有适配 [`realize_first`](S8S10/LampingSourceRealization.lean) 取得一条实际的有限图轨迹。终点图的变量到 λ 的访问路径同时见证两臂的全部读数，保留列表顺序与重数。S8S10 这边提供的是从原生输出口到这批动态出现的对应。证明没有把一次 S8S10 的 LAM 复制算作一次 Lamping 的 β，两种机器的物理步数也没有参与这个对应。

[四格占用的充要条件](S8S10/FirstForkUnused.lean) 是 `i = j` 且 `P` 中有至少一个由这个 `λy` 绑定的变量出现。存在这样的出现时，从两处已解析的输入节点即可[推出 ANN](S8S10/FirstForkNative.lean)。若没有，四格都成功读到空列表，当前按支撑精确匹配的选择函数返回 `none`。这只刻画观察能区分的内容。上述定理没有声称这两个输出必会相遇，也没有为无绑定见证的实际相遇指定硬件规则。

[非正规化实例](S8S10/FirstForkOpenBody.lean) 取 `λk. k ((λx.x x) (λy.λz.y k)) Ω`。在左边的 β 处分叉，`y` 的使用隔着 `λz`，`k` 继续由外层的 λ 绑定。这个闭项没有 β 正规形。该处的源报告仍存在，所有这次展开的图报告都选 ANN。


判断源语言里一条线绑定到哪个 λ，可以直接调用现有定理。判断 S8S10 的某个辅助口承载哪些这样的线、某个局部实现能否保持这些绑定，还需要用到 S8S10 自己的接线规则。

## 给定有限历史时，怎样判定绑定

取一个闭项和一段满足 Flatency `CompleteDerivation` 的有限源历史。这里的“完整”针对历史中指定的族规约，末项仍可以有 β 红式。上游 [`finiteGivenFamilyReplay`](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/FiniteGivenFamilyReplay.lean#L12) 给出实际共享图的重放，允许源历史在置换意义下等价。本库的 [`complete_history`](S8S10/LampingMarkedPortSpec.lean) 将它用于动态变量和候选 binder 的标记。把两者在快照中定位后查词法绑定，等价于在重放这段历史的任一 Lamping 图上查绑定。这个结论无需源项存在正规形。

对于正端辅助口 `i` 和负端辅助口 `j`，第 `(i,j)` 格收集两口都容许的变量与 binder 对，并要求它们确有源绑定。因此使用这项定理还需要给出每口容许哪些线，以及这个解释如何从实际产生交互及输出口得到。端口可能代表一组使用位置。已经定位的空格与根本未能定位的端口应当分开。只有经过双向核验的格，才可以用其空缺排除某种接线。[分组端口与图上绑定的双向对应](S8S10/GroupedIncidenceReport.lean)

### 端口究竟承载哪些源出现

一个活跃相遇的四个辅助口先各自规定一组动态源出现，出现由源地址和复制历史标记。正端的两组指明在哪些使用处复制了 binder。负端的两组指明每处使用携带哪些变量。这里把它们写成集合的成员关系 `Domain.row` 和 `Domain.col`。有限报告列出这些成员时，[端口精确性 `Exact`](S8S10/PortDomainAdequacy.lean) 要求逐口双向成立。同一组成员可以换序列举。对任一合法源窗口，`entry_iff` 保证报告含有某条动态变量到 binder 的线，当且仅当四口来源和词法绑定允许这条线。此时 `some []` 才能排除那个格子上的全部绑定。未能解释端口仍会导致没有报告。

反例用三次调用的第一处 COMM。完整表的非对角格里，有一条来自最外层 `f` 的使用、落在 `D` 体内第二个 `x` 上的绑定。把负口列表中不在同侧正口的候选删掉，保留下来的每条线仍可在同一次源 β 和同一张 Lamping 图上核验。删短的表支持 ANN，被漏掉的交叉线却仍存在于图中。因此仅给每一条保留的线取得见证，不能证明端口表忠实。[同图中的遗漏绑定](S8S10/PortDomainOmission.lean)

[按端口来源表述的公共判据](S8S10/PortDomainReference.lean) 接受一个预先指定的来源解释。输入是源项、初始接线以及相遇前两个主口的产生交互和输出口。它允许某些位置没有解释。若一个具体读法与该解释的定义域相同，且逐口满足 `Exact`，`fires_eq` 证明二者允许完全相同的原生单步。`meets_iff` 保留了可达相遇覆盖、参考终态正确、全 LAPP 完备、物理精化及计费的原有义务。来源解释本身仍得根据 S8S10 的实际接线来建立。

### 族重放何时可以从参考规格中省去

对闭输入和已从 S8S10 端口解出的四口来源 `p`，[证书等价定理](S8S10/FamilyWitnessErasure.lean) 给出了只涉及源 λ 项的条件。一份源历史 `ys` 的四口报告可以取得图见证，当且仅当 `ys` 暴露了这四口，且存在某段按整族展开的源历史 `xs` 也暴露这四口。两段历史可以不同。反向直接使用 Flatency 的有限族重放，并在重放图上核对变量与 binder。这里不要求输入有正规形，也不要求每个 S8S10 前缀都有步数相同的 Lamping 前缀。

进一步，给定输入、标注和端口读法，若已经有一条带图见证的原生全网停机轨迹，则在这个输入和标注上，去掉各次相遇的图见证要求，仍得到相同的有限轨迹和极大调度。这里去掉的只有图证书，源窗口仍须核对动态绑定。对于没有停机见证的输入，前一个逐报告等价定理仍适用。由原生线得到的端口来源是否齐全，不能由这两个定理推出。

对任意闭输入，[`traces_iff` 的充要条件](S8S10/FamilyWitnessErasure.lean) 也可以在没有停机见证时使用。只看词法读法自身允许的有限原生前缀。每当一个活跃 fan 对已经能凭词法窗口选出接线，就须为同一组端口找到一段完整族源历史作为代表。这个条件等价于加上图证书前后，所有有限调度的交互记录和终点均相同。若两种读法在某个活跃对上都取不到端口，两者仍可能等价。因此每个活跃对均有来源依据仍是一项独立的覆盖要求。

## 怎样检验调度无关

一个参考读表关系可以允许多份源历史。同一物理相遇的识别依据可以用产生交互及其输出口，毋须假设四口绑定相同。对本文使用的读表关系，已经从这一识别推出了报告相等。`represents_iff_chain_for` 还允许更换读表关系。对固定的参考答复函数 `compareRequests`，若读表关系能识别报告的产生交互，且报告在相应可达相遇间不变，就可以通过一条逐段增长的调度检查它。定理量化该调度的**每个有限深度**。精确重放须验证允许的接线集合恰好包含所记录的决定，选取合法决定只须证明记录的决定属于集合。公共规格允许采用其他参考函数。后端无需遵循这条检验调度。[调度等价判据](S8S10/MarkedScheduleCoverage.lean)

对一类读表关系，可以直接省去与指定 fan 比较算法逐点比对的证明。表以源项、初始接线和相遇前两个主口的产生历史为索引。允许多个有限源展开提供证据，也允许查不到表。只要对同一索引有结论的表不选出相反接线，就能证明两条已获证据的有限调度可补到相同的带历史图（忽略节点重编号）。补上的交互构成对侧前缀的子序列，保留每次相遇的报告关系和实际动作。这不要求终止。产生历史树只用于证明，没有计作可免费使用的硬件存储。[有限调度与源报告](S8S10/SourceReportSchedules.lean)

`covered_reference_iff` 给出这类读表关系如何构成一份正确的参考规格。需要逐一证明四件事。

1. 每个已接受前缀上，每个等待中的 fan 相遇都有能选出接线的源表，包括垃圾里的相遇。
2. 对所有已停机输入，相同的终态可见信息不能要求不同的源正规形。
3. 任一标注在指定参考调度下全网停机时，源项确有 Lamping 正规结果。
4. 源项有 Lamping 正规结果时，全 LAPP 加根 NFRC− 的翻译在该调度下全网停机。

四项合起来等价于该读法的参考机能精确重放源表允许的轨迹，且有满足正规形要求的终态观察。读法是否忠实表达四个端口的源绑定，仍须独立论证。按产生历史取表和决定一致是这条复用定理的前提。公共规格也允许其他读法。

例项 `(λf.f (f (f I))) (λx.x x)` 的第二处相遇采用四个非空格。换序后，按两个主口的产生历史认出的相遇实际提交 COMM。中间调用和最内层调用各自复制出不同的 λ，每个调用的两个变量均绑定到自己的 λ。一次来自源项的 Lamping 图重放就能供两个标注以及相遇处起始的任意获证有限原生调度共用。即使随后 Lamping 图的规约擦除了某条线，也可以用有限延续中的带标记观察核对它先前的绑定。这个具体读表器单独用于第一次相遇时没有报告，Lean 因而也证明了它不能单独作为所有闭项的精确参考机。[实际端口、对方绑定者与未覆盖相遇](S8S10/LampingReportResidual.lean)

### 同一源 β 的多段历史与多层复制

三次调用的前两处 COMM 现在可以共用一种读法。第一次从源 λ 的绑定口走到编译时插入的分叉，得到的两组调用各有一处和两处使用。沿已发生的 COMM 的输出和 LAM 复制的输出回到这个分叉，再沿初始接线进入子分叉，就得到第二次的两组，各有一处使用。识别可以沿有限条这样的边递归。五次调用的全 APP、全 LAPP 翻译都已实际暴露一个深度为二的相遇。[按实际接线递归找端口](S8S10/RecursiveCopyScope.lean) · [已获源证据的实际前缀](S8S10/CopyScopeHistoryExamples.lean)

每个正辅助口给出候选绑定者来自哪些调用，每个负辅助口给出变量来自哪次调用及哪个变量出现。源历史只须在收缩前定位这些标记、词法出现和红式。收缩后再查变量的实际绑定者。单步代入定理保证，变量属于候选绑定者，当且仅当两者的使用标记相同。标记包含已有复制历史。于是任何仍暴露上述端口的合法源展开，即便 β 的地址或周围项改变，也得到同一张四口表。这条结论不要求源项有正规形。[源展开与四口表](S8S10/CopyScopeHistory.lean)

设 `T = (λf.f (f (f I))) (λx.x x)`，令 `W = (λz.T) I`。在 `W` 上可以先在外层 λ 内收缩 `T` 的根 β，也可以先去掉不使用 `z` 的外层 β，再在根部收缩同一个红式。两条源历史分别产生自己的 Lamping 图。Lean 直接复用了 Flatency 的完整族重放，并在实际图上核对了每个列出的变量与每个候选绑定者。对全 APP 或全 LAPP，从编译开始的任意**获源证据支持**的有限原生前缀，都有一次共同延伸，其中可按产生历史找到两处相遇。每一处都接受上述两份源证据，实际都提交 COMM。这里的存在性只保证这些相遇能够被暴露，不保证任意不带证据的无限调度会执行它们。[原生调度和两个源脚本](S8S10/CopyScopeHistoryExamples.lean) · [两个脚本的 Lamping 图](S8S10/CopyScopeFamilyReplay.lean)

只识别上述两种分叉的读法有一个可复现的缺口。`T` 的全 APP 翻译沿一条获证前缀执行 12 步后，三处活跃的 fan 相遇都无法用它取表。更换源展开也不能补出端口。这个残网仍有原生交互可走。

[三处相遇的端口证明](S8S10/ThreeCallsPortWitness.lean) 区分了其中的两类情况。两处相遇可以回到外层 β，一处指向实参 λ 的整个函数体 `x x`，一处只指向其中用作实参的 `x`。按正端分行、负端分列，得到的绑定条数分别为 `[[2,0],[0,4]]` 和 `[[1,0],[0,2]]`。[子树读法](S8S10/SourceSocketPins.lean) 会先检查所指子树中每一处源变量确由该实参 λ 绑定。第三处是最内层那份 `D` 复制 `I`，其中 `D = λx.x x`、`I = λv.v`。先展开外层 β，再展开最内层的 `D I`，用带复制历史的使用位置区分两份 `λv`，得到 `[[1,0],[0,1]]`。三张表都只允许 ANN。任给这个输入上一条获源证据的有限前缀，可以在同一段延续后，从合并轨迹中认出这三个相遇并取回完整的表。例中的见证轨迹走到第 15 步时还有两处活跃相遇。

这里能直接节省一项证明。对一组已经从原生接线解释出来的端口，只要一段完整族历史确实暴露了它们，就可用 Flatency 给这组端口提供图见证。在同一组端口上，其他通过源绑定检查的历史即使没有逐一构造成族重放，其四格绑定关系也与见证图相同。这一推论用到了源窗口对所有候选绑定者的双向定理。它没有把每条原生调度映射成 Lamping 调度，也没有断言任意相遇都有这样的窗口。[一段族历史见证多份源报告](S8S10/RepresentativePortReplay.lean)

还有一个只适用于已取得全网终态的简化。对由产生历史和输出口索引、决定一致的报告，固定一个输入和标注后，如有一条每步均获证的原生终止轨迹，就存在一个按产生历史取值的参考策略，其所有有限前缀恰好是源报告允许的前缀。它也覆盖独立换序提前执行的垃圾交互。这里的终止指没有任何原生活跃对，见证搜索停住不算。定理不提供终态读回或全 LAPP 完备性。[终止见证与有限前缀](S8S10/SourceReportSchedules.lean)

## 怎样检验最终结果

[`lampingResult_iff`](S8S10/LampingNormalResult.lean) 证明，对闭项，Flatency 正规化所得结果与源 β 正规形等价。S8S10 仍有两个不同的量词。任意 APP/LAPP 标注下，任何全网终态都必须能读出源正规形。对全 LAPP 加根 NFRC− 的翻译，每个确有源正规形的闭项都必须有一条全网停机轨迹得到它。第一条也排除无正规形项的虚假停机。终态观察允许利用保留的 BK 信息，规格没有要求物理终图消去所有 DUP+。

## 终态必须保留哪些信息

还可以先规定终态对外可见的值 `view r`，暂不指定具体读回程序。对固定的参考答复函数，存在只看这个值的数学读回关系，当且仅当每个可达终态的源项都有 Lamping 正规结果，而且可见值相同的两次停机不能有不同的正规结果。第二条也比较不同的闭项和标注。满足这两条时，把可见值与实际产生它的全部停机输入的正规结果配对，就得到一个读回关系。它在从未出现的值上没有读数。这一构造不保证可计算，也不要求执行 η 规范化。[终态可见信息的充要条件](S8S10/VisibleTerminalReference.lean)

如果配对和读回都还没有选定，可以先分别声明配对函数能看哪个键、读回器能看哪个终态值。两者同时存在，有一个不涉及具体实现的充要条件。先给每个源项选一个保守翻译停机见证的步数上界。随后，任取有限组要求，都要有一张按键索引的布尔表同时通过。这些要求检验已选前缀上的源配对证据、虚假停机、同一可见值上的结果冲突，以及有正规形的闭项在界内的全 LAPP 停机。前缀只对接受了沿途决定的表施加约束。允许任选合法接线和要求精确重放有各自的版本。上界先于有限组选择，不要求可计算，也与候选 BK 的开销界无关。“有限”指每组只约束有限多个配对键，验证其中的源命题仍可能需要证明。[有限组与统一参考机](S8S10/FiniteVisibleReference.lean)

把配对键取为两端的产生历史树时，这个判据同时给出调度结论。在任一标注上只要一条调度全网停机，该标注的每条极大调度都在相同的结构步数停机并读出相同的源正规形。全 LAPP 翻译还要求每个有源正规形的闭项取得这样的停机见证。若一对闭项的正规形不同，但擦色终图逐端口同构，有限组中只需放入这一条结果冲突要求，就能排除擦色终图作为通用读回依据。保留 BK 信息允许区分两个终图，一位记录在这个反例上已经够用。[擦色冲突与虚假停机的两种检验](S8S10/VisibleReferenceExamples.lean)

### 原生复制经过多个辅助口时

对上述三次调用的全 APP 例，第 15 步剩下的两个相遇需要沿被复制对象的辅助口再向前走一步。在原生 RHS 上，从副本辅助口找到接在它上面的新 fan，由这个 fan 的主口找到原对象的辅助口。同时核对这份副本取的是哪条分支，以及当前的源使用位置是否确实属于该支。两处相遇分别读到 `[[1,0],[0,1]]` 和 `[[2,0],[0,2]]`。后面两次复制恒等函数，则沿产生交互把同一次代换对变量和 λ 的标记一起保留下来。[辅助口接线与源使用范围](S8S10/CopiedSocketSources.lean)

从 `T` 出发，可按外层代换、最内层 `D`、中间的 `D`、最外层的 `D` 顺序展开。后两步不必先算完参数中的 `I I`，仍可在参数内找到原生复制所指的那一份 `I`。取这段历史的四个非空前缀，逐步验证当时收缩的红式确实各自构成完整的单成员族，就足以为全 APP 轨迹上的九处相遇取得 Lamping 见证。任何获证有限前缀末端的任何等待相遇，都有由源绑定选出的接线。所有极大调度恰好经过 25 次原生交互，读出 `I`，其中两次 COMM、七次 ANN 的产生交互也能逐个对应。同一个读法用于全 LAPP 时，一条获证的 25 步前缀后还有三处 fan 相遇。三处在取得端口来源时就失败，因此任何源脚本都无法补救。后者只排除这个读法。[从一条停机见证推出全调度覆盖](S8S10/FamilyWitnessReference.lean) · [两种标注的验证](S8S10/ThreeCallsFamilyReference.lean)

### 包含发散输入的覆盖判据

对同一产生历史只能得到一种决定的读法，可以不依赖任何已知停机轨迹。先用数学上的全函数补齐暂时缺失的选择，再从这一原生语义中挑出一列逐段延伸的前缀。第 `h` 段包含任意至多 `h` 步调度已经做过的每种交互，按产生历史和原生动作辨认。其构造只用有限前缀枚举和原生交互的换序定理，不需要预先证明补上的选择有源证据。每一段都能用源证据逐步通过，当且仅当原读法在全部可达等待相遇上都有决定。没有证据的交互即使采用了默认答案，也通不过检验。无需假设源正规形，也无需后端实际沿这列前缀调度。这个判据量化无界的深度，一般不能靠跑到某个固定步数验证。

指定终态观察后，任意标注下全网停机的读数须是源项的 Lamping 正规结果。还要证明，对全 LAPP 翻译，一步最左最外源 β 的后项能停机时，前项也能停机。接上候选局部实现时，精化与参数化工作量条件保持原样。[覆盖、参考正确性与完整命题的三个等价定理](S8S10/SourceReportHorizons.lean)

## 怎样检验候选实现

[`MeetsSpec`](S8S10/Problem.lean) 把局部实现与给定参考机对照。实现的每步要么只更新管理状态，要么提交一个对应的参考交互。任意指定的参考次序都应当能够重放。终态观察和调度条件与实现选用的标记表示分开。成本以配对答案免费的 S8S10 参考机为基线，参考机每次结构交互仍计一步。候选实现的工作量等于初始管理节点数、物理交互次数和交互中新生的管理节点数之和，界由参数 `F(n,u)` 给出。

因此，一份可用于比较 BK 方案的完整规范，需要确立所采用的参考读表关系在承诺的输入域上有足够证据，并与 S8S10 终态及全 LAPP 完备性相容。给某个候选实现构造局部状态、证明它满足这份规范并算出其成本，是后续研究。这里没有将 Lamping 的层号、控制节点或求值顺序列为候选实现义务。

[`VisibleObserverRefinement.meets_iff`](S8S10/VisibleObserverRefinement.lean) 把上述可见信息判据接回完整的公共命题。原有参考读回关系在不可达状态上的行为可以不同。把模拟关系限制到可达参考前缀后，可用上述数学读回关系替换它，同时保持候选实现、物理读回器、提交的交互位置和参数化成本界不变。

### 逐地址核对绑定

给定一个实际读回器，可以用一张从源项出发、经有限规约可达的 Lamping 图为一次物理停机作证。在这张图上，任一根访问若读到 APP，它的函数位置都不能读到 LAM。这一条件等价于可见项 β 正规。物理读回器还要给出图上每个合法地址的构造子或变量索引。沿已确认的构造子检查地址，就能同时得到对无效地址的拒绝，以及对任意变量和任意候选绑定者的双向对应。若一个方案在所有参考终态上的读回已经正确，同一源项可以为所有已停机的标注和调度共用一张上游见证图。[路径、正规性与共享见证](S8S10/AddressLampingPaths.lean)

有的观察接口给整个读回器一张带记录的图，有的只在查询地址 `p` 时交付该地址可用的信息。后者的精确判据是，任意两个实际停机结果中，只要同一个地址在两边都存在，且两边为该查询交付相同的信息，该处就必须有相同的构造子或变量索引。穷尽所有查询后，有限树由这些答案唯一确定。这个判据刻画数学解码的存在性，不给出识别键的算法或运行时间。每个地址都可查看整个终图时，它还原为整个终图的区分条件。对于固定读法，仍可直接证明上游路径证书。[逐地址判据](S8S10/AddressReadback.lean) · [两种公共命题的等价重述](S8S10/PhysicalAddressReadback.lean)

交错复制的两项在同一叶子分别需要变量索引 1 和 0。即使其他每个地址都能看带标签的整图，该叶子独自拿不到区别，也无法满足上述逐地址承诺。当前按图中的一位记录走线的读回器，在两个输入的所有极大物理调度上都能正确回答全部地址。[交错复制检验](S8S10/AddressReadbackExamples.lean)

另一个检验用 `λh.(λx.h x x) (C₂ C₂)`。只为可选的 η 后处理保留每个 fan 的静态分叉位置，并沿用现有规则和选线顺序，运行八次 APP 展开、四次 ANN 后仍有两个正 fan，它们的主口各接到 APP 参数口。此时没有下一步，增加任意燃料都不能清除它们。原来的带记录终图上，已有的读回器能利用外层复制历史读出两份 C₄，其答案满足上述 Lamping 路径证书。这个检验只排除指定的后处理配置。[停住的展开和可读的终图](S8S10/EtaTerminalQueries.lean)

### 全 LAPP 下的三次调用

取同一个 `T = (λf.f (f (f I))) D`。在原先卡住的 25 步处，按冻结应用复制规则的实际接线追踪两个辅助口，可以给三个相遇都取到来源。指向 `I` 的相遇只有两个对角格有绑定，所以选 ANN。另两处的实参 λ 都出自源项的同一个 `D`，一处来自最内层调用，一处来自中间调用。各自的四格都有绑定，所以两处都选 COMM。这些选择可用同一个两步源 β 历史核验。[冻结应用复制后的四个输出](S8S10/FrozenSocketOrigins.lean) · [三个具体端口表](S8S10/ThreeCallsFrozenFamilies.lean)

随后的源图见证用到大小为 2 和 4 的族。给定一轮 β 地址，先由初始标号和已发生的历史确定完整族，再用 Flatency 的标记残余规约检查每一步，直到所有被标记的残余消失。端点可以保留其他红式。[整族验证器及其可靠性](S8S10/CompleteFamilyScript.lean) 只影响如何取得图见证。对全 LAPP 的 `T`，所有由词法窗口允许的极大原生调度都在 80 步全网停机，经过 6 次 COMM 和 19 次 ANN，读出 `I`。允许的每个有限前缀都有对应的图证书。若仅把 `D` 体内的 `x x` 标为 APP，同一读法的 40 步前缀末端还有两个活跃对，两个相遇都解不出端口。即使给它无限制的源历史搜索，也无法在缺少端口时取证。[全 LAPP 的全调度结论及混合标注的缺口](S8S10/ThreeCallsFrozenFamilies.lean)

### APP 返回口遇到 LAM 体口

只将 `D` 体内的应用标为 APP 时，第 40 步剩下的两个相遇都可追到输入图里的同一条线，一端是 `x x` 的返回口，另一端是外层 λ 的体口。它们属于不同的动态调用副本。[返回口解释](S8S10/BodyReturnPorts.lean) 核对原始连线、两个对象的地址和复制历史，再对 λ 体中的所有变量位置检查 binder。这个规则只处理体内每个变量都由该 λ 绑定的情形。每处相遇的表都是 `[[2,0],[0,2]]`，两条对角线各含两个 `x` 的不同出现，只有 ANN 保持这些绑定。[第 40 步的两个完整端口表](S8S10/BodyReturnMixed.lean)

对这一类返回线，还可以完全用关系描述适用条件。[原生接线与源位置的对应](S8S10/BodyReturnDomain.lean) 给出双向定理。两个实际产生树须分别追到 APP 返回口和 LAM 体口，并且对应的源对象、复制历史、初始连线和词法检查都须吻合。单独采用这一条规则时，用这个关系定义的参考单步与程序读出的四口所允许的单步相等。该对应对任意源项成立，没有输入正规化前提。

对 `T` 的五个应用位置，有限族见证可以直接从尚未展开的源红式生成。最多取外层代换及三次 `D` 调用，得到 27 段候选源历史。每一段都重新检查是否逐轮收缩了完整族。这个搜索仅用于给相遇取得证据。[全部标注的有限见证与换序](S8S10/ThreeCallsAllPlacements.lean) 给出每个等待相遇的绑定报告，且适用于同一标注的任意可达前缀。[统一的参考 oracle](S8S10/ThreeCallsNativeReference.lean) 在这 32 种标注上都满足有限前缀覆盖，每条极大原生调度都全网停机，其根读数与 `T` 的源 β 正规形等价。这一结论没有给候选物理实现施加搜索源历史的要求。

### 同一条返回线承载多个 binder

复制开放子项时，端口两侧代表的动态变量出现可能指向同一个外层 λ。对初始接线中 APP 返回口直连 LAM 体口、且两个端口都在传递这个 λ 体的情形，先按两侧各自的请求列出它们承载的变量出现。取交集后才在整个源快照上查每个变量的 binder。任何一个口上的变量缺失或没有 binder，读表就失败。该解释仅适用于上述接线。[源代换与实际端口的双向对应](S8S10/MultiOwnerBodyReturn.lean) 的 `Window.arm_iff` 从红式输入处的接线来源、使用处和对象树形推出，端口恰好列出本次代换在该支插入的全部变量。窗口没有 ANN、COMM 或输出端口表字段。

[对照 Lamping 图的定理](S8S10/VariablePortReference.lean) 分两层。`graph_iff` 对任一匹配源快照的图，逐格逐条核对变量到 λ 的绑定，包含反向蕴含。`graph_replay` 调用上游完整族重放，为闭项的有限完整族脚本取得一张这样的实际可达图，不要求停机。`wires_agree_iff` 给出一个可复用的证明义务：两份读表中的实际绑定线相同，当且仅当两侧共同承载的每个动态变量在两个快照中有相同的动态 binder。仅证明端口都非空或都选出 ANN，不能推出这一结论。

令 `F = λx. x (λy. y z)`。在全 APP 的闭项 `λz. (z ((λf. f f) F)) ((λk. k) z)` 中，存在不经任何 fan/fan 选择的 20 步原生前缀，暴露对应于 `F` 体的相遇。左右副本里的 `x` 和 `y` 分别指向各自的 λ，两个不同的 `z` 出现仍指向根 λ。非对角格里没有共同的变量出现。只比较两侧的 binder 会因这个共享的根 λ 多报一条线。[闭项、任意成功源历史及两种次序的图见证](S8S10/CaptureBodyReturn.lean) 给出精确的六条线，四格大小为 `[[3,0],[0,3]]`，唯一允许 ANN。两个独立源红式还可先后交换，各自取得 Lamping 图见证。这个例子检验来源解释，公共规格没有加入“以这个程序解码一切相遇”的要求。

### 第一次读到四口之后还要核验哪些源历史

对承载变量出现的这类端口，复制中的标记记录了变量出现的源地址，以及它是经由哪些使用处复制出来的。一次源 β 插入实际参数时，新标记以使用处的完整标记开头，后面还带有非空的参数来源。在可达的源快照中，一个节点的完整标记不能是真正更长的另一个现存标记的前缀。因此，快照中已经存在的标记，不能在后续步骤里被新生副本冒用。逐步检查代换与 λ 下的变量重编号可得：某个已有标记在后来还带有词法绑定时，将它回溯到较早的快照，会得到同一个 binder 标记。沿途的语法地址可以改变。[有限源规约中的绑定回溯](S8S10/SurvivingMarkedWires.lean) · [从词法绑定到四口表](S8S10/SurvivingPortBindings.lean)

取一段实际源历史，从头截到四口第一次成功读出的地方。如果末端仍能读出，这个真实前缀给出的四个列表已经与末端逐项相等。后面可以收缩任意新的 β，读表也可能因擦除而失败。同一相遇的不同源历史未必经过共同的已读快照，因此仍须比较不同的首次读表。[首次报告判据](S8S10/FirstPortReport.lean) 证明，对任意两条成功历史要求完整报告相同，等价于只比较首次报告。对这种读法，在源证书中只保留首次报告，允许的原生单步也完全相同，包括原有的端口证据要求。若首次报告已经有完整族重放见证，其后仍可读出的绑定线可以在同一张 Lamping 图上核验，无需把每段后续历史也重放为完整族。

对任意右操作数 `M`，取 `λz. (z ((λf. f f) F)) M`，其中 `F = λx. x (λy. y z)`。[任意右操作数的证明](S8S10/AmbientCaptureReturn.lean) 只用到中性头 `z` 把两处源规约分开。在左侧代换以前，左支仍有旧使用位置，排除了完整新标记已经出现的可能。代换以后，六条绑定线已经全部存在。右侧无论在这之前或之后规约，都无需终止。

特别取 `M = Ω`，所得闭项没有 β 正规形。全 APP 翻译有一条不含 fan/fan 选择的 12 步原生前缀，暴露对应于 `F` 的返回口相遇。对每个自然数 `n`，先在 Ω 处做 `n` 次源 β，再做左侧代换，都是一条首次读表历史。因此首次读表的深度没有统一的有限上界。对这一处相遇的所有成功读表历史，同一张实际可达的 Lamping 图见证六条绑定，只有 ANN 保持它们。[发散闭项的原生相遇与单图见证](S8S10/LoopingCaptureSite.lean)

### 跨首次暴露时，怎样从复制记录算出 binder

每次代换把使用位置的动态标记接到实参节点标记的前面。把标记里的每个源地址用分隔符隔开，保留地址中的函数、实参和 λ 体三个方向。在同一可达快照中，节点 A 的这串路径是节点 B 的前缀，当且仅当 A 的当前语法位置是 B 的位置的前缀。一个应用两侧的现存节点在路径首次分开时，分别取函数和实参方向。这两件事在任意有限源 β 历史上成立。[标记与实际作用域的对应](S8S10/MarkedScopeOrder.lean)

设一段真实源 β 把使用处标记为 `m`，实参里的变量原来绑定到标记为 `b` 的 λ。如果 `b` 的路径是 `m` 的路径的前缀，这个 λ 包住使用处，代换后原变量仍指向 `b`。否则它属于被复制的实参，副本中的变量指向 `inserted m b`。这个分支只比较两个标记，证明来自代换前后的原生 de Bruijn 绑定。[一步代换的 binder 计算](S8S10/SourceCopyOwner.lean)

对闭输入的任一有限源运行，每个变量都能回溯到一棵有限复制树。叶是源变量位置，分叉记录哪一次变量使用接收了实参里的哪一个变量。分叉的两个来源须同在这次真实源 β 的前态。先在输入 λ 项上查一次 binder，再按上段的规则沿树更新，所得标记等于末态的词法 binder。允许四个口各自携带多个动态出现，所有树须在**同一条**源历史上获得见证。[全部变量的来源与绑定](S8S10/SourceVariableHistory.lean) · [四口报告的双向定理](S8S10/OrderedCopyHistories.lean) · [与同一参考单步及 Lamping 图绑定的对应](S8S10/HistoryWireReference.lean)

只知道压平的地址串时，它有哪些二叉切分是有限问题。可以先排除与源红式左右接线冲突的切分，再计算剩下各棵树给出的 binder。如果各个口上每个已出现变量的候选全都一致，该处两条成功报告的完整列表就相等。比较的两条历史可以互不延伸，也无需先找到共同的已读快照。这一步只验证绑定一致性，不能代替端口来源或报告存在性的证明。可行性精确条件 `Occurs` 仍量化具体源历史；有限切分不限制能暴露该相遇的前缀长度。

取 `D = λf. f f`，`G = λz. (λx.x) z`，考察 `D G`。先做外层代换，再在两份 `G` 的 λ 体中各做一次代换。对任一副本，单看变量地址串有四种切分，给出两个不同的 binder。按函数侧与实参侧的顺序筛选，只剩该副本的 `λz`。左右两处源 β 可以换序，所得的两个 binder 仍然不同。反过来，先在原来的 `G` 内代换，再复制，得到另一串地址。顺序筛选给它留下两个候选，其中一个在这个输入的任何合法源历史中都不能成为它的 binder。后一条排除结论在这个小输入上另作了源规约验证。[两个次序、实际复制事件与多余候选](S8S10/HistoryWireExample.lean)

### 可否在 Lamping 图上只查一次绑定

可以。取闭输入，在初始 Lamping 图上用根访问路径查变量与候选 λ 的绑定。经过一次普通源 β，旧变量若仍存在，可以保留它的绑定。若变量是这次代换新产生的，则须找到红式函数体中的实际使用处、实参中的原变量，以及它原来指向的 λ，再用代换时的作用域判据更新 binder。已消失且没有副本指向的变量不能继续提供绑定见证。沿任意有限合法源历史做这件事，得到的每一对标记恰好是末项中真实的变量与 binder。还可以从一张中间图接续。给定实际 Lamping 轨迹，用 Flatency 的 [有限轨迹投影](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/LabelledTraceProjection.lean#L63) 得到对应的源快照。若给定完整族前缀，则用 [有限族重放](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lamping/FiniteGivenFamilyReplay.lean#L12) 取得一张从输入可达的图。图选定以后，后续普通源 β 可任意选取，无需走完整族，也无需源项有正规形。结论描述从旧图传递过来的绑定，并未给任意源末项构造一张可达的 Lamping 图。

[公共命题等价定理 `specification_iff`](S8S10/LampingCheckpointWires.lean) 量化一个固定的端口解释，它给每个辅助口列出动态变量出现。额外的使用条件可以要求给这次相遇找到真实代换窗口。采用上述图查询或在末项直接查词法绑定，恰好接受相同的逐口报告。于是同一个 oracle 精确重放源报告、同一个局部实现满足公共规格，在两种写法下等价。终态观察、读回所能看到的 BK 信息和费用函数均保持不变。源项、整段历史和 Lamping 图只供规格引用。给所有可达相遇找到忠实的端口解释仍需 S8S10 自己的证明。

对 APP 返回口与 λ 体口共用一条原生线的相遇，[从输入窗口推出完整报告](S8S10/BodyReturnCheckpoint.lean) 只要求定位两个实际产生口，并证明一次源 β 复制了对应实参。四口上每一个变量都有来源和 binder，无须再假设复制后四口恰好可读。带 Ω 的闭项仍给出原有的六条线。[另一个单侧规约检验](S8S10/CheckpointSiblingCopies.lean) 取 `(λf. f f) (λz. (λx.x) z)`。在复制 `λz` 后选定同一张 Lamping 图，分别只规约左侧或右侧的内层红式。新变量指向本侧的 `λz`，另一侧的旧变量保留原 binder，被收缩的 `x` 已不能作为变量读出。

### 没有产生 fan 的 β 也可能改变端口的源出现

对于 APP 返回口与 λ 体口的读法，给定已识别的两个原生产生口，现在可以证明两臂列出的每次使用，在原始源项中都由相应的 λ 绑定。这个结论沿产生树回到编译器实际插入的分叉，允许中间发生复制和分支重排。[原生请求的词法来源](S8S10/FrozenRequestBinding.lean)

已识别的返回口何时能使用初始源窗口，有一个充要条件。调用者的标记须是某个初始红式函数端的原 λ，被复制对象的标记须是该红式实参内的原 λ。二者都没有此前的复制记录。满足这两个位置条件，四口的完整报告可以从编译时的绑定推出，体内允许有捕获变量。对于非初始的可达快照，可以从标记唯一找回红式地址、对象位置和各次使用的位置，并检查该快照能否提供窗口。这个单快照判定并不判定一切有限源历史上是否存在窗口。[初始判据](S8S10/InitialBodyReturn.lean) · [任意快照上的检查](S8S10/BodyReturnExposure.lean)

令 `I = λv.v`、`D = λf.f f`，考虑闭项 `λz. z ((I D) (λx. x (λy. y z)))` 的全 APP 翻译。17 个没有 fan/fan 选择的原生交互后，两处返回口相遇同时活跃。沿原产生口可以识别调用者，得到的却是最初作为 `I` 的实参的那份 `D`。源语义中，每次把实参送入变量使用位置都会增加一条历史，包括只使用一次的变量。任何最初位于实参口的 λ 都不能带着原标记成为后续红式的函数端。这个性质对任意有限源规约成立，由此可排除旧读法在这两处相遇上的一切源窗口。[原实参标记的位置不变量](S8S10/OriginalArgumentPosition.lean)

在初始源项上辨认实际的 `I D` 后，取 `v` 的标记，把它加到 `D` 及其使用位置的历史上。Lean 证明这一步对实参内任意地址精确，包括该地址原本没有标记的情形。外层实参的标记保持原样。再检查外层代换，得到整个函数体的两组三条线，以及嵌套 λ 体的两组两条线。两份 `z` 都指向最外层的 λ。两份 `x` 和两份 `y` 各自指向本次调用的 binder。两处都选 ANN，两种相反执行次序都已验证。额外读法只在旧窗口必定不存在的键上给出报告，所以两种读法并用不会使同一键得到相反决定，也保留全部原有轨迹。这个例子没有改动配对基线、原生交互或物理成本。[源 β 的标记传递](S8S10/IdentityCallerWindow.lean) · [两处相遇的全部报告](S8S10/IdentityCallerSites.lean) · [两种读法合并后的结论](S8S10/CombinedBodyReturn.lean)

### 用 Flatency 的残余核验经过仿射 β 才暴露的端口

上游 [`BetaNodeHistoryPreimage.unique`](https://github.com/Flatency/lamping-formalization/blob/935e193d1eda846c580f21f1b288277bb18d9d61/Lamping/Lambda/BetaChainExistenceReflection.lean#L81) 的方向很重要。给定一段历史和末项的一个位置，它至多来自一个旧位置。未加限制时，同一旧位置可以产生多个副本。若前缀中每次 β 的形参在其函数体里出现至多一次，[本库的反向唯一性](S8S10/AffineOccurrenceTransport.lean) 由上游的单步来源构造子归纳得到。此时一个旧位置至多留下一个残余，未使用的实参可以没有残余。对闭输入中存活的变量，先在初始项查 binder 再寻找其残余，与在末项直接查 binder 相等。这个证明不需要正规形。

[原生端口的解释](S8S10/AffineReturnPorts.lean) 先从产生交互和输出口识别 APP 返回口及 λ 体口，再在有限源历史中定位变量、函数和实参。这段定位前缀要求仿射，随后用于真正复制对象的 β 可以多次使用形参。每臂所取的使用位置都须确实绑定在调用者上，对象体的变量叶子也须双向核对。之后还可以执行任意有限源后缀；四个口仍有绑定时才给出报告。原生相遇的这项识别有自己的适用范围。

例项取 `D = λv.v v` 和 `λz.(λd.λk.d (λx.x (λy.y z))) D`。把 `D` 移到 `λk` 下面后，`z` 的下标从 4 降到 3。随后的复制分别复制了内部的 `λx` 和 `λy`，两侧 `z` 仍指向根部的 `λz`。[两处返回口相遇](S8S10/AffineReturnSites.lean) 在 16 次原生交互后同时活跃，前缀没有 fan/fan 交互。整个有限源报告空间里，同一产生历史与输出口的成功报告给出相同的四口线表，只支持 ANN。

对这种依赖源窗口的选口方法，[等价定理 `specification_iff`](S8S10/AffineReturnLamping.lean) 允许把末项的词法查询换成初始 Lamping 图上的绑定查询加有限源历史传递。它在给定任意其余端口解释、同一个 oracle、观察器、候选实现和成本函数时双向成立。图查询属于规范一侧，定理没有为物理网增加查询能力。这项替换也没有证明那些其余端口都有解释、每个终图都能读出源结果，或某个候选实现满足成本界。

### 两次动态调用已经共享同一个原地址时

[红式查找 `cuts`](S8S10/CheckpointCopySites.lean) 接受一个较早的带标记源状态以及两个动态输入，一端是实参，另一端是函数的 λ。沿有限源后缀，它枚举当前确实可收缩且这两端分别来自指定输入的全部 β。两个不同的动态输入对不能命中同一个红式。反过来，一个输入对在更早的状态里可以有两个后继红式。例项 `(λf.f f) (λz.(λx.x) z)` 中，复制前的内部 β 在复制后有两份；两份的函数和实参各有相同原地址。在复制后的状态用完整动态标记分别查找，两份便各有一个结果。对 Flatency 的置换等价历史，按同一早期状态查找得到的地址列表相等。

对[原生重复调用例](S8S10/RepeatedCopySiteCoverage.lean)，原生相遇由产生交互和输出口识别。两次调用均已由最外层源 β 分开之后，对任一有限源后缀，`complete` 证明上述查找恰好得到属于指定调用的全部当前红式，`ann_at_copy` 证明跨过其中任一源 β 时，真实四口的绑定只允许 ANN。在 `choice` 中，再作任意有限源规约仍能由当下的四口选出 ANN，当且仅当原来的两支各至少还有一条绑定后代。不能选出答案的晚期报告不否定相遇当时的绑定。`complete` 使用该输入的有限归纳证书，穷尽时检查没有余下的活跃红式。它没有给一般输入设置规约步数上限。

[后代上的逐线判据](S8S10/CheckpointPortDescendants.lean) 使用 Lamping 源 β 残余的两端。末项的变量到 λ 确有词法绑定，而且变量和 λ 分别回溯到较早状态的哪两个动态标记，二者都要核对。仅有同一个旧 λ 不足以认定它的任何一个后代都是当前变量的 binder。[通用报告](S8S10/DescendantPortReport.lean) 在每个原生辅助口上的每个源变量至少有一个绑定后代时，恢复较早状态的完整四口表。该条件也覆盖与对端各口都无交集的变量。进一步复制不构成失败；失去某个必需变量的全部后代时，报告为 `none`。

[规格上的结果](S8S10/DescendantWindowSpec.lean) 对任意已规定的源窗口成立。在原处取表，或沿任意有限后缀回查并允许空后缀，两种方法对于该原生相遇能够给出的完整表集合相等。见证它们的源前缀可以不同。保持其余端口解释、候选实现和成本函数不变，二者给出等价的公共命题。这项结论没有要求后端保存源历史。它也没有给尚缺解释的原生相遇自动提供窗口。[一次复制使旧标记全部改变](S8S10/DescendantReportExamples.lean) 和 [擦掉重复调用的一支](S8S10/DescendantReportExamples.lean) 分别检验了复制与擦除。

### 是否一定要重放中间的源规约

[复制记录与残余坐标](S8S10/CheckpointCopyWords.lean) 给出了更直接的算法。对任意可达的两个源快照，先把早期快照的每个位置看成一个新字母，同时记下该位置原有的完整复制记录。用本库 `SourceMarkSubstitution.run_eq` 的代入定理，以及可达快照的记录互不为前缀这一性质，可证明末项记录唯一解出的早期位置序列，逐字等于从早期快照重新标记、重放同一源历史所得到的记录。其中最后一个位置就是该节点的残余祖先。源项可以开放，源后缀可以多次复制，无须假设正规形。

因此 [`cuts_eq`](S8S10/CheckpointCopyWords.lean) 允许直接从两个快照计算同一批候选 β，[逐口等价 `read_eq`](S8S10/CheckpointReportWords.lean) 允许直接恢复同一份完整报告或同一次失败。可达性仍然是证明的前提。一次公共规范核验可以查看较早快照和两个端口的完整记录；这里没有为局部实现提供查阅整张图的权限，也没有把这些记录的维护开销列为免费。

### 一次相遇的两行可以在不同时刻暴露

同一 λ 的绑定口和体口提供了一个可以直接比较的片段。[SocketRowHistory.front](S8S10/SocketRowHistory.lean) 从两个主口的产生历史找到原生 LAM 的具体输出口，并从复制请求取两臂的源使用位置。[LambdaSocketGeometry.locate_iff](S8S10/LambdaSocketGeometry.lean) 刻画在当前源项中能据此唯一定位有关 λ 的情形。先枚举各 λ 体下全部变量的实际位置，再检查每个变量是否以该行的 λ 为 binder。整个定位过程没有用 ANN、COMM 或四格是否应当为空。

在每行选定的源前缀上，[SocketRowLamping.graph_iff](S8S10/SocketRowLamping.lean) 允许把变量绑定交给 Lamping 图解释。它经由 `LampingCheckpointWires.input_cell` 使用 Flatency 的初始闭项图与源项的匹配、根访问路径观察和观察唯一性。再沿普通源 β 步传递这些绑定。还有一个更强的接口 `projected_rows`。给定一段实际的有限 Lamping 图轨迹，它直接经本库的 `LampingProjection.project` 应用上游 `initial_labelled_trace_projection`，取出一个共同的源检查点，再对之后任意有限的普通 β 后缀及任意一行证明整行读回一致。所选后缀可以只规约共享函数的一个副本，无须声称上游能把任意这种调度逐步重放成图轨迹。`specification_iff` 把这种替换带入公共谓词，保留原来同一个 oracle、终态观察和成本界。

[SocketRowExposures](S8S10/SocketRowExposures.lean) 中的开放错绑例四格都有绑定，重复调用例只有对角线有绑定。两例遍历所有可达源状态验证窗口的几何，再用逐位绑定选择接线。深度上界处要求没有后继，因此结论适用于任意成功暴露该处的有限脚本。[SocketRowBindings.bindings](S8S10/SocketRowBindings.lean) 进一步限定每格实际变量和 binder 的完整原始复制记录。两个实例里，外层使用位置在词中可以再出现一次。对这两例，去掉重复出现后，比较每行的源变量和动态 binder 得到完全相同的结果，两次调用依旧可区分。这个比较没有用于定义合法相遇。两个具体输入都闭合，定理不要求源正规形。开放例的一个脚本没有任何瞬间同时具备两行。反过来，[SocketRowCompatibility.not_joint](S8S10/SocketRowCompatibility.lean) 给出分别合法却不能共存于同一脚本的两行复制记录。

上述单元素解码器要求 LAM 输出口、单一目标标记、每臂单一源使用和可以区分两臂的二次使用 binder。下面的分组解码器放宽了其中的基数限制。尚缺把任意 S8S10 可达 fan 相遇译到合适源对象的定理。一般的终态读回与全 LAPP 完备性也不能从这两例推出。

### 分组的 λ 辅助口

在 `(λx.(x x) x) I` 中，编译器产生两个 fan。上层 fan 的两条辅助边分别承载一次和两次源使用。复制品再碰到下层 fan 时，需要将后两次使用分开。若把这一步当作新的独立代换，会造出源历史中不存在的组合。[GroupedSocketBirth](S8S10/GroupedSocketBirth.lean) 复用了 `Request.through` 对继承区间的处理，根据 LAM 复制右部的两个实际输出解释组，并证明其中每个使用位置确实受该请求的源 λ 约束。

对一个选定的正组，一行会枚举其中每个正 λ，以及两个负组中各 λ 体内的所有变量。[GroupedSocketDomain.group_iff](S8S10/GroupedSocketDomain.lean) 精确刻画每条绑定的成员资格。[GroupedSocketTotality.reports_iff](S8S10/GroupedSocketTotality.lean) 证明，对闭输入和已解出的两组端口，一条脚本有完整绑定表，当且仅当它本身合法且两个正组都能在各自的前缀上找到所需的全部实际 λ。缺一个成员就不能报表。它没有断言每个相遇都有这样的脚本，也没有断言任意已读出的表都能选出接线。

[DisjointSocketBindings.copy_iff](S8S10/DisjointSocketBindings.lean) 给出一个不依赖实例的判据。在一个有限源前缀上，若两个候选 λ 地址相同或互不嵌套，负 λ 体中的一个变量绑定到正 λ，当且仅当两个 λ 的地址相同，且变量下标等于从该 λ 体到变量间越过的 λ 数。这个判据适用于任意大小的分组。嵌套的不同 λ 仍使用词法绑定查询。[与 Lamping 图轨迹的对应](S8S10/GroupedSocketLamping.lean) 保留每个成员的完整、有序读回。

在闭项 `(λu.λh.h u u u) (λy.(λx.x x) (λz.y))` 中，外层 fan 的一臂代表两个动态 λ。沿同一原生相遇核对源绑定，两列都各收到这两个 λ 的一个变量，四格数目为 `[[1,1],[2,2]]`。两条物理顺序分配了不同编号，通过产生历史识别为同一处相遇。[实例定理](S8S10/GroupedSocketExamples.lean) 也核对了三次与五次使用的各层 ANN，并量化能交出报告的任意合法源脚本。[Ω 对照](S8S10/GroupedSocketOmega.lean) 将上述闭项放入 `λh.h [·] Ω`。即使全项没有正规形，仍能取得这次 COMM 的绑定表，在另一支再做任意多次 Ω 规约后重查同一批端口，完整标记仍相同。[任意交错的源历史](S8S10/GroupedOmegaHistories.lean) 还证明，这个闭项的每一份合法报告都给出同一组经对照的变量和动态 binder；在这个原生相遇处，参考关系恰好只允许 COMM。证明对左操作数的源规约树做穷尽核验，右操作数则沿 Ω 的唯一 β 步归纳，无全项步数上界。先在右边做任意多步，再寻找左边的 λ，仍能重新定位全部端口。始终只规约右边的调度可以永远不暴露该处。

### 管理步与任意调度

在实现之前也能检验参考关系。从同一个已到达的状态任取两条有限前缀，如果都由源四口读表关系允许，应能分别追加对面前缀中尚需的动作，使两侧已经执行的动作多重集相同。追加序列要分别是对面原动作序列的子序列，ANN 和 COMM 作为不同动作保留。这里无需源项有正规形、前缀能停机，或两份原始历史相同。对精确重放源关系的 oracle，这个纯源条件与在原生参考轨迹上逐项作同样检验等价。任何满足结构精化的候选都迫使它成立。只凭此有限条件和一条停机轨迹，已能证明所有极大参考调度都在相同步数停机，且提交相同的动作多重集。尚不能凭动作多重集推出四个辅助口的词法来源相同，也不能推出一定存在局部实现。[源读表允许的轨迹及其换序条件](S8S10/SourceFiniteAgreement.lean)

若一个 S8S10 参考 oracle 有保持原生接线、允许任意参考调度重放的结构精化，物理网的带费用菱形定理还能用于参考侧。固定输入和标注，从任一侧取得一条全网停机轨迹，另一条参考前缀均能补完，补完后提交动作与见证相同至排列。两侧的所有极大调度都停机，各自的总步数固定。物理轨迹允许提交前后有任意多步有限的管理交互，实际费用多重集也固定。这里尚不需要源项有正规形或两个读回器已经正确。[补完与调度定理](S8S10/StructuralReferenceSchedules.lean)

这给出两项验证简化。在上述结构前提下，排除虚假停机与证明全 LAPP 存在停机可以使用一个确定的参考调度。依赖历史的终态读回仍需另证对其他调度也正确。对开销，在每个可停机的输入和标注上，取得一条实际停机的物理轨迹并验证其工作量界，等价于原有的全调度界。这条物理轨迹的提交数就是同一输入及标注的参考结构步数，`F` 可以不单调。

可用两条完整参考轨迹直接检验一个配对策略。令 `I = λx.x`、`D = λx.x x`，取全 APP 的闭项 `(λw.I) (D (λy.D y))`。固定一个历史相关的 oracle，它检查第一步所收缩 APP 的返回线是否接到根需求，再选择指定 fan 相遇处的处理方式。这个检查只用线和标签。已有的两种产生历史策略各自可用。合成的同一个 oracle 在此输入的每条极大调度上都正确读出 I，且分别有 9 步、15 步的全网停机轨迹。由于两条轨迹的提交数不相等，任何带记录和额外管理节点的局部实现都不可能按公共规格重放它们。这里的词法四口条件仍能区分被丢弃参数中的复制。在这个例子上说“根结果都对”，不足以为随调度切换配对策略辩护。[两种长度、任意调度的正确根及结构不可能性](S8S10/ErasedOrderObstruction.lean)
