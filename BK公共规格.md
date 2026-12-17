# S8S10 的 BK 公共规格

> **由人工智能生成，有待人工审阅。**

这个规格要让两个候选 BK 面对同一个数学问题。一个源变量该绑定哪个 λ、何时算全网停机、一次管理交互要付多少代价，都先于候选实现确定。

## 公共命题与参考解释

一种具体的终图观察是保留 fan 的产生信息和原生接线，让经典读回机在这些线上恢复 λ 的作用域。Lean 中的 `ScopedReferenceReading.reading` 只接收终图。有 fan 时，宽度搜索到图中最高 fan 索引加一就足够，无 fan 时取零。同一终图上的两次成功读回所得闭项逐个 de Bruijn 索引相等。已证任意闭输入的每条有限原生前缀都通过接线和 fan 键检查。在这样的图上，普通读回若得到 `v`，Flatency 的机器能沿原线读出同一个 `v`。全网停机时，需求相位定理还保证这个 `v` 已经 β 正规。[根分量与接线](S8S10/RootComponentWiring.lean) · [逐步读回与绑定](S8S10/NativeOrdinaryComponentRead.lean) · [原生前缀上的公共读回](S8S10/NativePrefixPublicRead.lean)

`NativeReferenceObligations.contract_iff` 给出了这项观察下公共参考契约的等价表述。每个可达 fan 相遇要有稳定的四口绑定。对普通读回成功的获准停机，只须证读出的项与源项 β 可转换。对其余获准停机，须证作用域读回器在某个有限步数内返回一个 β 正规且与源项 β 可转换的项。保守编译的义务是，若源标准步 `t → u` 的后项能到达全网只剩擦除红式的状态，前项也能到达这种状态。此后每个极大调度都会全网停机，擦除仍按实际交互计数。源 β 转换和这条逆向可达性都用于证明，后端调度器无需计算它们。[契约等价式](S8S10/NativeReferenceObligations.lean) · [擦除尾段](S8S10/NativeFrozenCleanup.lean)

`NativeReferenceCoverage.contract_iff` 进一步缩小了这四条的待证范围。首次物理 β 可以收缩任意源位置。此后，根分量以外的任意交互、根分量内除 λ 复制与 β 以外的全部交互，以及绑定口直接连回主体的 β，都能沿实际调度重建源 β 轨迹。这样的两条前缀即使采用不同标注和配对，也读出有公共 β 归约结果的项。若都全网停机，两者读出同一个 de Bruijn 项。只有首次 β 之后在根分量内又发生 λ 复制、或发生绑定口未直接连回主体的 β，终图才可能落在这条证明的覆盖范围以外。这是检验证明范围的条件，后端仍可任意选择红式。[调度与源 β 路径](S8S10/NativeCheckpointCoverage.lean) · [余下条件的等价式](S8S10/NativeReferenceCoverage.lean)

对保留正 fan 的终图，可以在实际原生线上按 fan 的产生键记录和取出左右分支，沿 λ 绑定口读取变量下标。这一遍若成功，Flatency 的公共读回一定成功并返回同一项，余下可单独检验正规性和源 β 转换。对全 LAPP 保守编译，现在也允许在整网无 fan 时结束标准化的前缀证明。从这样的可达残图出发，所有极大调度的剩余步数相同，至多为当时节点数的六倍。这个界只计算该后缀的原生交互。[带键读回的原生接线](S8S10/NativeBalancedFanReadProjection.lean) · [无 fan 残图的调度界](S8S10/NativeFanFreeCleanup.lean)

对每一个已暴露的原生 fan 相遇，正 fan 的完整产生树都能追到一次实际的 `LAM × DUP−`。这次复制的绑定侧新生正 fan 位于规则右端的 2 号节点。沿后续复制追到当前相遇时，仍能恢复当时 λ 和复制请求各自的产生树。该次 λ 复制之前已经发生过 β。这条对所有相遇成立，判定具体的 ANN 或 COMM 还需要把另一端及四条辅助线与源绑定对齐。[正 fan 的实际出生与两棵父树](S8S10/NativePositiveFanOrigin.lean)

先固定一份从源绑定和复制历史取得的报告关系 `D`，再固定终图可见的部分 `expose`，其中可以保留 BK 信息。候选机共用这两项。对一个可见值，取所有产生该值的获准全网停机所对应的源 β 正规形，作为它的语义读回关系。Lean 中的 `public_reference_iff` 证明，存在代表这些报告的参考 oracle，且这一读回单值、整个参考机满足契约，恰好等价于以下四条。[公共参考定理](S8S10/ClassicalReferenceSpecification.lean)

1. 对每个已经暴露的原生 fan 相遇，都有能区分接线的四口绑定报告。同一处所有能区分接线的报告给出相同选择。这条也覆盖没有正规形的输入。
2. 对任意 APP/LAPP 标注，一条获准轨迹一旦全网停机，其源项就有 β 正规形。
3. 即使源项或标注不同，两个获准停机若显示相同的终图信息，也须有相同的源正规形。用 de Bruijn 语法比较时，变量指向哪一个 λ 也在比较之内。
4. 对全 LAPP 加根 NFRC−，设闭项 `t` 的一个标准 β 步到 `u`。若 `u` 的保守编译可全网停机，`t` 的保守编译也可全网停机。已有源标准化和正规项编译的停机引理把这条转成保守完备性。已有原生换序定理再把一条停机见证推广到同标注的每条极大调度。[标准步与保守编译](S8S10/LampingFrozenCompleteness.lean) · [任意调度的结论](S8S10/CompleteKeySpecification.lean)

研究命题写作 `HasBookkeeping D expose I physical F`。在声明的物理端口解释 `I`、终图读法 `physical` 和成本界 `F` 下，它问是否存在满足上述语义与 `MeetsSpec` 的局部机器。若还要给出一份全体候选可直接使用的、经验证的具体标尺，需要选定来自原生接线的 `D` 与可见投影，并为它们建立这四条。对同一份报告，换成另一个准确实现这些报告的 oracle，或换成另一个已证明正确的终态观察，同一候选机在同一成本界下的验收结果相同。源端口报告本身的变更另须证明在可达相遇上等价。[研究命题与验收等价](S8S10/ClassicalReferenceSpecification.lean) · [报告间的可达对应](S8S10/ReachablePortAgreement.lean)

`Reports` 的类型只规定报告的输入和输出。要赋予它原生端口的含义，可以先指定 `PortMap`，逐臂用产生历史解释它接纳哪些源出现。在同一份 `PortMap` 下，`graph_ports_iff` 证明，用 Flatency 图上的绑定路径生成报告，和用有限源历史上的词法绑定生成报告，得到同一个 BK 存在性命题。任意可达原生端口与这份 `PortMap` 的对应仍需证明。[两种绑定报告的转换](S8S10/CompletePortLamping.lean) · [研究命题的等价](S8S10/ClassicalReferenceSpecification.lean)

选择经典共享图作为标尺时，第二、三条可一起由端口路径转换完成。固定一个只接收可见终图的转换器。在每个获准停机上，把同源可达、根部 β 正规的经典图的各地址观察传到译图。变量观察包含绑定下标。在译图满足上游的根输入与透明性条件时，Flatency 的定理给出完整匹配和有限读回。这个可执行读法实现了语义读回。`public_reference_iff` 直接使用单值关系。[逐地址传递与实际读回](S8S10/ClassicalReadbackTransport.lean) · [可执行读回的充要条件](S8S10/ClassicalReferenceSpecification.lean)

对终态读回，可以从任意已走到的 Lamping 图开始验收。设原生全网停机，观察器从终图读出有限项 `v`。取 `v` 的全部地址，在 λ 处检查构造子，在应用处额外检查函数脊以变量为头，在变量处检查 de Bruijn 索引。Lean 已证，源项以 `v` 为 β 正规形，当且仅当每一段有限 Lamping 图前缀都能继续到一张同时通过这些检查的图。检查一旦通过，任意后续规约仍通过。这里选择图后缀是证明者的自由，后端仍可任意选择原生活动对。对于保留 DUP+ 的终图，候选观察器可以用保留的 BK 信息读出 `v`。[读回与契约等价式](S8S10/StableFiniteReference.lean) · [变量到 λ 的实际图回路](S8S10/CofinalTerminalObservations.lean)

## 参考机要解释什么

四口表给出了一个完全用绑定表述的配对条件。称一张表已能区分接线，如果四格都已查明、两个对角格都有绑定，且两个交叉格同为空或同为非空。对每个可达相遇，至少要有一条有限源历史给出这样的表。其他能区分接线的历史，在左行右列这一格是否有绑定上必须和它一致。Lean 已证这两条合在一起恰好等价于现行参考机的配对条件。这个等价只涉及选哪种接线。核对某个变量究竟绑定到哪一个动态 λ，要看格内的出现标记。[Ready、StableBindings 与契约等价定理](S8S10/LampingReportAgreement.lean)

四口来源可用 Flatency 的绑定语义来表述。固定一种端口解释 `P`。在一段合法的有限源 β 历史上，每个辅助口按所属 fan 的产生历史和输出槽，独立圈出它容许的变量、候选 λ 地址对。行和列都容许一个地址对，且该变量确实绑定这个 λ 时，报告才收录两端的动态出现标记。尚未认出端口时该格为 `none`；两端都已认出却没有绑定时为 `some []`。[四口定义及逐项充要条件](S8S10/CompletePortLamping.lean)

固定同一个 `P`，直接查源项的词法绑定，与从该输入的初始 Lamping 图读绑定再沿源历史搬运，逐脚本产生完全相同的有序四口表。两种表述给出等价的参考机契约，同一候选机、读回器和成本界通过其中之一也就通过另一种。这个结论适用于发散输入的有限前缀。要选定一份可供所有候选机共用的规范实例，仍须从原生接线说明 `P` 圈出的范围，并证明它覆盖所有可达相遇。四口构造是公共规格允许的一种来源解释。[报告与验收等价定理](S8S10/CompletePortLamping.lean)

逐条说明这些范围时，可以复用原生步骤归纳。初始 DUP− 的左右端口已经对任意编译分叉精确到各自的源变量和绑定者。对 LAM × DUP−，两侧输入的来源一经识别，就能沿实际输出槽推出两个新生 fan 的分组标记。现有二元读法只在部分源历史上能进一步给出四口绑定，所需条件已单独列出。[原生步骤与端口读法](Lamping与BK规格.md#怎样固定公共标尺)

输入是闭 UTLC 项 `t` 和应用位置标注 `A`。编译保留原生 LAM、复制节点和强观察所需的根 NFRC−。保守标注把所有应用编译为 LAPP。一般标注允许 APP，不要求先给出急切化分析。

现有一份具体的端口解释，分别追踪复制 λ 的输出、输入变量分叉和经 COMM 或 LAPP 复制产生的端口。对任何闭项的一份报告，每一行都能找到同一合法源历史中的一个前缀。格内每一对标记恰好对应两个端口都容许的一条实际变量到 λ 的绑定。在开放错绑例，同一条源历史的两个前缀分别露出两行绑定，合起来得到 COMM。重复调用例中的两个动态调用各自得到 ANN。把一个调用的变量与另一个的 λ 配对时，实际 Lamping 图上的四格都已查明且为空。[逐标记充要条件](S8S10/ProducerPortFamilies.lean) · [两例的实际图对应](S8S10/ProducerPortLampingExamples.lean)

全 LAPP 的 Ω 给出了这份解释的覆盖反例。它允许一条十步轨迹，三个 fan 相遇依次选 COMM、ANN、ANN。再做一次 LAM 复制，新出现的相遇一端来自首次 COMM 的输出口 1。这份解释在该负端的两列都读不到来源，任何有限源历史都无法凭它选出接线。库中已有的复制历史定理在同一个相遇给出唯一的 COMM。缺失发生在可达的活动对上，换终态观察器也无法使这份解释通过公共契约。[十一步前缀、源绑定与覆盖反例](S8S10/ProducerPortFamilyExamples.lean)

扩充后的端口解释沿该 COMM 的产生端和输出槽查源历史，保留旧解释已能决定的全部接线。全 LAPP Ω 的一条 24 步轨迹上，三代共有九次相遇，每代依次是 COMM、ANN、ANN。若将每次报告可用的源 β 历史限制在至多 `n` 步，恰在 `n ≥ 3` 时，这 24 帧及其终点仍可重现。此阈值度量这份报告所需的证据长度。候选 BK 的开销另按实际管理节点和交互计费。对任意固定输入和有限原生步数上限，另有一个共同的源深度足以重现上限内的全部参考轨迹，尚未从中得到全域端口覆盖。[扩充与词法绑定](S8S10/ProducerEventFamilies.lean) · [三代阈值](S8S10/ProducerEventDepth.lean) · [有限前缀与全域验收](S8S10/FiniteSourceReportDepth.lean)

固定一个只使用源绑定、有限复制历史和原生端口来源的报告关系 `D`，再固定一个单值根观察 `obs`。约定全网没有原生活动对才算停机。一个活动对因缺少参考报告而走不动，不能冒充停机。[NativeHaltCriterion.raw_reference_iff](S8S10/NativeHaltCriterion.lean) 给出下面的充要条件。

- 对每种标注和每条合法有限前缀，每个已经暴露的 fan 相遇都有合法选择。同一原生位置上的报告须能协调为同一个参考决定。这里不需要源项有正规形。
- 对每种标注，只要一条参考轨迹确实全网停机，`obs` 就能从终态读出源 β 正规形。终图可以保留共享和 BK 信息。
- 对全 LAPP 加根 NFRC− 的编译，若 `t` 有 β 正规形，就存在一条全网停机轨迹。对任意标注的终止性没有这条要求。

[S8S10 的调度结论](S8S10/NativeHaltCriterion.lean)从这些条件推出。对同一输入和标注，只要一条参考轨迹全网停机，每条极大参考调度都停机，原生交互数相同，根观察给出相同的正规形。不需要公平调度，也不要求调度器执行最左最外步。

如果还要求**每个强正规源项在每种标注下都停机**，这比保守编译完备性多一条要求。[EveryMarkingOnSN 与 sn_iff](S8S10/ReportLampingStandard.lean) 将它单列为可选加强。强正规性针对 λ 项的全部上下文 β 规约。参考正确性成立后，每个这样的输入和标注只须给出一条全网停机见证，就等价于其所有极大调度都停机并读对。这条等价性已证；满足该加强条件尚未被当作既有事实。

## 怎样验收所有调度

[单轨迹验收定理](S8S10/OneTraceReference.lean)缩小了每个输入与标注上要查的范围。若有一条源报告认可的全网停机轨迹，就在这一条上核对实际执行的每个 fan 决定，并排除相反接线。[find](S8S10/SourceTraceMeetings.lean) 随后把其他调度前缀中已经暴露的每个相遇定位到这条轨迹上的一个具体事件。两处对同一份有限源历史、同一张有序四口表给出相同的报告关系。不同源历史允许携带不同的原始标记。若观察器在同一带来源终图上给出相同根答案，只需把这一次的读回与 Flatency 的实际求值结果比较。

没有全网停机轨迹的输入也要覆盖。[CofinalLampingStandard.reference](S8S10/CofinalLampingStandard.lean) 给出等价的验收方式。对给定源报告，取按完整产生者名称比较的参考策略。沿一条逐段延长的原生轨迹做检查，第 `h` 个检查点包含该策略下所有不超过 `h` 步的前缀所出现的事件。任意前缀上尚未执行的活跃相遇再走一步即可纳入检查，因而缺失的源报告无法躲在另一种调度后面。这条轨迹仅用于证明，构造使用经典选择。它不规定后端调度，也不提供运行时代价界。对已确认的报告，每个事件只须出示相应的报告见证。若从未确认的源表开始，ANN 还须排除其他历史带来的非对角绑定，见 `raw_event`。这个全称条件没有被转换成有界搜索。

## 哪些观察器已被反例排除

[CompleteObservationLimits.exclude](S8S10/CompleteObservationLimits.lean) 对任意报告关系 `D` 排除了裸语法读回、原有的 `LineageRootObservation`、以及先读裸图再退回这一 lineage 读法的组合。证据是闭项 `λz.(λx.(x x) x) (λy.z y)`。18 步全网停机，中途没有 fan/fan，因此改任何配对都救不了它。原来的读法遗漏同一绑定者三个使用位置之间的两处分叉。记录 `1 | 23` 和 `2 | 3` 两个切分的区间读回器能读出 `λz.(z (λy.z y)) (λy.z y)`，在这个输入和标注的所有极大调度上都成立。这仍不足以断言区间读回对所有闭项正确。

[I (I I) 的五步例子](S8S10/HistoryObserverCounterexample.lean) 检查了另一条边界。交换最初独立的两步，终图乃至原生节点表都相同。仅根据第一步是哪条规则来选择 `I` 或 `K` 的观察器虽然单值，却不能解释同一终图。`LineageRootObservation` 在这个例子中两边都读对，而且[对任意有限前缀的带来源图具有不变性](S8S10/CompleteLineageObservation.lean)。这项不变性本身不能消除上述三次使用的反例。

[ResidualCofinalStandard.reference](S8S10/ResidualCofinalStandard.lean) 给出了使用区间与残余复制信息读回时的验收定理。这个读回器在带来源的图上有确定的意义，任意有限前缀只要到达同一张带来源图，就有相同的根观察。它已通过上面的 18 步案例。[所有闭的源 β 正规项](S8S10/SourceNormalAcceptance.lean)在任意标注下也都能读回自身。其余输入仍须核对停机读回；所有无停机轨迹而须核对 fan 事件的输入，都可限于可做 β 步且非仿射的闭项。这些结论没有取消对发散前缀的要求，也没有指定通用读回算法。另有一条[64 步轨迹](S8S10/StackReadbackLimit.lean)在擦色后会阻断从空栈起步的路径读法。要用它排除某个参考报告与观察器的组合，还须说明该报告允许这条轨迹。

## 可达的 fan 相遇怎样命名

[CompleteMeetingKeys.pair](S8S10/CompleteMeetingKeys.lean) 覆盖任意闭项、任意 APP/LAPP 标注和任意合法的有限原生前缀，包括此前选错配对的轨迹。每对正在相遇的 fan 在此状态中有唯一的名字。初始节点按源语法位置、角色或根命名，新产生的节点按产生交互的两个输入和输出口命名。比较两条调度中的名字无需比较物理编号。若它们相同，[across](S8S10/CompleteMeetingKeys.lean) 给出相同的两侧 fan 来源，递归可追到初始绑定者的使用集合。先前发生过的交互可出现在名字里，当前这次相遇怎么接线并未写入名字。

还要另证四个端口有哪些源绑定。完整的名称本身不提供这张表。[Ω 的子相遇](S8S10/BilateralSiblingBindingContext.lean) 给出一个正例。若闭项内部的 Ω 暴露了指定的两个 COMM 子节点，可以从该处的两次源 β 和对应的原生输出口推出四格都有绑定，因而应选 COMM。这里没有正规形前提，也没有断言每个上下文都会求值到 Ω。

用完整名称索引报告后，[Contract](S8S10/CompleteKeySpecification.lean) 给出参考机的三项验收条件。在可达相遇上，若源报告能唯一决定接线，同一编译只要有一条全网停机轨迹，所有极大调度就有相同的原生交互数、带来源的终图和交互事件多重集。若要断言这个结果是源正规形，还要证明终态健全性。若要从源项有 NF 推出原生停机，还要证明全 LAPP 的完备性。[implementation_iff](S8S10/CompleteKeySpecification.lean) 保留候选机自己的局部交互、精化和计费义务。参考证明可使用任意大的来源树，它没有给候选机一棵免费的树。

对一个具体的停机输入，可以减少调度方面的证明工作。[CompleteKeyTraceCoverage.agreement](S8S10/CompleteKeyTraceCoverage.lean) 只要求给出依赖两端来源名称的固定策略、一条实际全网停机轨迹，并为这条轨迹上每个 fan 事件提供独立的源报告，证明所选接线成立且另一接线被排除。其他调度前缀中已经暴露、尚未执行的相遇，都能在这条轨迹中找到同名事件。因此源报告和策略对这次编译允许相同的轨迹，所有极大调度都到达相同的带来源终图。这个检查不要求全局分类定理。它也没有覆盖无停机轨迹的输入，或单凭停机证明根观察正确。

## Lamping 能承担哪段证明

[ReportLampingStandard.reference](S8S10/ReportLampingStandard.lean) 给出一条可以直接在 Lean 中调用的充分条件。它适用于以 `confirmed D` 确认报告的参考机。一旦证明可达位置的覆盖，已有一致性定理会确定参考策略，不必从外部传入一张 ANN/COMM 答案表。

接下来证明 S8S10 状态与实际 Lamping 图的对应。任一原生步后可以接上零至多个 Lamping 步。若图的根观察中仍见 β 红式，则原生网还有步可走；若原生网停机，则读回器能回答图的根路径查询。由[有限轨迹投影](S8S10/LampingProjection.lean)即可推出停机时的源正规形和逐变量的词法绑定。反方向只对保守编译需要。给定上游 needed 求值的有限图轨迹，证明原生网能跟上并完成剩余清理，即可得到保守完备性。严格下降的清理秩是这条充分证明路线所用的一种证据。

其他根观察可用同一文件的 `observer_iff` 接入。只要在实际可达的全网停机点能读出已验证观察器的答案，即可保留或解释终态管理信息。没有全局 η 规范化、擦色后唯一可读或后台使用 needed 调度的要求。

### 另一套 Lamping 读法要和我们对应到什么程度

[ReachablePortAgreement.exact_iff](S8S10/ReachablePortAgreement.lean)给出了充要条件。设读法 `R` 已经精确表示一个参考策略。另一套读法 `S` 表示同一策略，当且仅当在 `R` 从编译初态可达的每个活跃 fan 对上，两者允许的接线相同。只需检查一侧的合法前缀，允许报告的历史、标签和四口列表采用不同表示。若 `R` 的参考正确性已证，`reference` 与 `implementation` 将其转给 `S`，同一物理机器的精化和成本证明保持有效。把 Lamping 图作为 `R` 的依据时，仍须先说明具体 S8S10 端口对应的图路径。仅凭一次 fan 比较得到同一个位不能建立这种对应。

同一文件的 `change_reference` 把端口语义和根观察一起更换。以同一个已验证的参考策略为基准，两件事合在一起恰好足够，也都是必要条件。其一是上述可达端口对应。其二是在实际可达的全网停机点上，新的根观察给出原观察得到的源项。中间态无需能读出整棵 λ 树。

## 候选实现另交哪些证据

[MeetsSpec](S8S10/Problem.lean) 将参考正确性与候选机器的证明接起来。[Machine.rule](S8S10/Machine.lean) 读相遇的两个单元并给出局部重写。允许在边上插入管理节点。精化证明负责说明物理步如何对应参考步、纯管理步如何完成，以及物理停机如何得到参考答案。全程不增加调度优先级。无额外管理节点是更强的实例。

成本基线给参考配对答案免费，每次结构交互照常计数。若初始参考网有 `n` 个节点，参考运行有 `u` 次交互，候选端须给出明确的 `F(n,u)`，上界覆盖初始管理节点、所有物理交互和运行中新生的管理节点。线性摊销界是更强的研究目标。这里按节点和交互计数，标签的位数以及一步规则内部的计算量没有单独收费。证明硬件资源界时需要另行控制这些量。公共规格不要求 Lévy 最优性。

## 哪些源历史能直接在 Lamping 图上观察

[SeparatedFamilyReports.reports](S8S10/SeparatedFamilyReports.lean) 给出一个仅查源项的充分条件。若每段完整族规约之后，同族的活红式至多有一个，则每次普通 β 收缩本身就完成一轮。任取有限源前缀，在其中任意时刻观察四口，实际图报告和普通源报告逐份相同。这个结论也适用于发散项 `Ω = (λx.x x)(λx.x x)`。[OmegaSeparatedRedex.positions](S8S10/OmegaSeparatedRedex.lean) 证明它在任何有限并行展开后仍只有根红式。报告相等本身不保证给定读法已经识别所有原生端口。

[FamilyPortReports.exact](S8S10/FamilyPortReports.lean) 给出了闭项上逐份报告的充要条件。固定一个从实际产生交互和输出口取得端口观察位置的读法。若能沿一条从初态出发的 Lamping 图轨迹，在各个指定位置分别读到一张四口表，那么源端也能构造同一份报告。源端须给出一条有限的完整族规约，允许在每一轮的边界设观察点。反过来，满足此条件的源历史可以在一条实际图轨迹上重放。两边的 β 地址序列、窗口所在的源检查点和报告中的有序列表均得到保留。无须假设源项有正规形。这里的族边界约束适用于这种图观察方法，S8S10 的任意调度和公共规格中的普通有限历史仍然保留。

为何不要求把所有源前缀都重放到图上？令 `I = λz.z`。对 `(λx.x x)(I I)` 先收缩根，再只收缩左边的 `I I`，得到 `I (I I)`。这段 β 归约合法，但两个副本属于同一族，右边的副本尚未收缩。[严格反例](S8S10/PartialFamilyPortCut.lean)排除了任何能以这段精确地址序列结束的完整族推导。[在同一项的全 APP 编译上](S8S10/PartialFamilyMeeting.lean)，四步后确实有一个活跃的 fan 相遇，之前没有发生过 fan 配对。半轮结束时，普通源读法已有一张足以选定 ANN 的表。补上右侧收缩后，实际图上也有 ANN 的见证，两张表所含的具体复制标记不同。二者对同一处相遇给出同一个唯一决定。

[FamilyPortReference.agreement](S8S10/FamilyPortReference.lean) 把这一区别写进参考机验收条件。假设普通源读法已经覆盖它自己的可达相遇。要换成上述图读法，必要且充分的是，每处已经确认的决定至少有一份在完整族轮次边界取得的正面见证。ANN 所需的反证排除可以沿用普通源端对所有合法历史的证明，因为每份实际图报告都来自合法源历史。这个条件不保证每种端口形状均已覆盖，也不给物理 BK 增加调度次序。

### 已有端口观察之后怎样接入新的源历史

固定一个已经读过端口的实际 Lamping 图前缀，再独立指定同一闭项的一段普通 β 前缀。[JoinedPortWindows.exists_join](S8S10/JoinedPortWindows.lean) 从原先那张图继续执行。在源端，指定前缀也能追加一段合法展开，两路到达同一带标签 λ 项。原先记录的图、观察点和端口表都保留。两路源标记树的擦除相同，具体复制记录可以不同。新图段的 β 事件数至多等于所请求的有限族列表长度，辅助图步另计。物理 BK 成本界仍按原定义计算。[相对族展开](S8S10/LampingFamilyCompletion.lean) 和 [实际图后缀](S8S10/LampingRelativePortReplay.lean) 均不以源项有 NF 为前提。

在独立源历史的一格里选一个绑定变量。只要它有副本存活到会合点，`Join.variable` 就在新图上给出该副本的唯一绑定者。擦除的变量可以没有后继。对追加观察所得的四口表，`Join.select_iff` 用先前保存的线、变量残余和当前端口的行列条件刻画它支持哪种接线。要据此确认 ANN，仍须排除其他合法源历史中的非对角见证。对于上面的 `(λx.x x)(I I)`，[from_root](S8S10/JoinedPartialFamilyExample.lean) 从任何已投影一次根收缩的实际图继续。一次图 β 按左、右顺序完成两个普通收缩，返回图的四口表选定 ANN。

### 原生 fan 的祖先和覆盖

[BilateralPortAncestry.live](S8S10/BilateralPortAncestry.lean) 对任意闭项、任意标注、任意原生 oracle 和合法有限前缀成立。每个活 fan 都能从产生它的交互和输出槽追溯到初始 λ 绑定者的使用划分。普通复制记下移动的 fan，COMM 的每个子节点记下两个父 fan 和自己的行或列。[meet](S8S10/BilateralPortNames.lean) 证明，两条前缀若暴露了同一对可命名的产生交互和输出口，就能得到相同的两棵祖先树，不要求当前物理节点编号或整段交互顺序相同。这里没有导出任意祖先树的 ANN/COMM 分类。

[Ω 的两处相遇](S8S10/BilateralPortExample.lean) 检验了覆盖的量词。全 LAPP 编译的前七步没有 fan 选择，单独使用递归读法时已经在自己的可达状态中遇到无报告的活动对。另有一段对合并读法合法的十一步前缀，先前决定依次为 COMM、ANN、ANN。随后相遇的负端出自先前 COMM 的一行，正端经过另一行和一次 LAM 复制。这种形状使递归读法在每条源脚本上都没有报告。[解码器的定义域引理](S8S10/BilateralPortGeometry.lean) 给出了原因。合并读法可以沿用源项两次根收缩提供的见证，在这一处唯一选出 COMM。

### 全 LAPP 下的恒等函数应用

对任意闭项 `t`，`(λx.x) t` 的原生网在两步后与单独编译的 `t` 全图同构。[FrozenResidualTransfer](S8S10/FrozenResidualTransfer.lean) 证明，只要 oracle 对这两步的历史处理保持其初始记忆，且它查询的是标出当前交互双方的同构类，后续每条有限终止轨迹均可双向重放，保留终图和每一步的交互，费用相差两次原生交互。无限轨迹的存在性也双向保持。使用当前带标记整图及按顺序记录的历次 fan 相遇和决定的参考策略满足这个条件。裸 oracle 则可以查看历史长度。`history_counterexample` 在 `Ω` 和 `(λx.x) Ω` 的残余上验证了同一裸 oracle 可以允许不同的下一次接线。公共源读法能否在任意根 β 后重放，仍须证明。

[ConservativeSourceExpansion.inverse_beta](S8S10/ConservativeSourceExpansion.lean)把 `(λx.x) t` 的结果从裸网推进到了同一份源报告。若大小两项的报告各自一致，且在 `t` 的一条停机轨迹上，四个端口的可读性及有无绑定随产生者名称的嵌入得到保留，那么包一层恒等函数后仍有源报告认可的停机轨迹，恰好多两步。两侧的源展开和记录不必逐字相同。一般源报告对这种嵌入的保持性，以及其他 `nextBeta` 形状的逆向封闭性，仍须证明。

### 发散源项的有限前缀

全 LAPP 的 Ω 上，每一代的三处相遇都能按产生交互和输出口识别。取周期轨迹的第 `10 + 7h` 步，长度至多 `h` 的任意调度前缀的交互都能在该轨迹中对应。因此对任何实际等待的相遇，源端口报告都有唯一选择，每代为 COMM、ANN、ANN。由此得到所有有限轨迹的逐帧对应，所有极大调度都发散。带有限源树补充的分组读法也满足这个结论。[所有世代与任意调度](S8S10/ProducerOmegaCofinal.lean) · [同一补充读法上的发散定理](S8S10/CompletedOmegaSchedules.lean)

### 丢弃任意闭实参的 β 步

包装项与主体可以分别从自己的初始 Lamping 图搬运绑定，也可以分别解释四个辅助口。只要对应的口同时缺失，或对每条真实绑定的接纳情况相同，四格报告的顺序、缺失情况和接线判定都得到保留。两端动态标记在源位置和复制历史中的每个地址上都多出 `[fn, body]`。原生网清理前后实际辅助口是否满足这个条件，仍须由端口来源证明。[单个绑定与整表对应](S8S10/DiscardedLampingWires.lean)

设 `P = (λ_. b) a`，其中 `b` 和 `a` 各自闭合，所有应用均标为 LAPP。任意合法的有限 λ 展开只要收缩了外层 β，β 之前在函数体和实参中的步就能按地址拆开。在函数体中重放其自身的步，再接上 β 之后的历史，即可还原每个存活变量、绑定者和复制记录。记录中的每个源地址多出 `fn/body` 两段，可以逐一还原。对给定的四口地址查询，两项所能得到的表恰好逐格对应，包括查询失败和空格。这个结论覆盖发散实参。[有限源历史与四口表](S8S10/DiscardedSourceHistories.lean)

在原生网上，最初两步由根需求和 β 确定。随后整张网由单独编译的 `b` 和一个与根断开的冻结实参组成。任意交错前缀都投影为两条可独立重放的原生轨迹。实参侧每一步都是擦除，每步恰好减少一条线。全图停机时，这一侧的节点和线均为空，整张裸终图就是主体的裸终图。若单独的 `b` 有一条耗费 `n` 步的裸规约停到 `G`，则 `P` 有一条耗费 `n + 4 + 3 × 应用数(a) + 2 × 未使用绑定者数(a)` 步的裸规约停到同一张 `G`，反向也成立。允许原生 fan 任选接线时，存在无限调度的条件在两项上亦等价。这个量词允许两侧分别使用适合重放各自历史的 oracle。[终图与步数](S8S10/DiscardedHaltSpectrum.lean) · [任意交错前缀](S8S10/DiscardedScheduleProjection.lean) · [无限调度](S8S10/DiscardedInfiniteSchedules.lean)

对公共报告 `D`，若 `b` 已是源 β 正规形，则任意闭 `a` 都可丢弃，任意极大调度均读回 `b`。例如 `(λ_. C₂) Ω` 在所有这类调度上都是 23 步，主体 10 步，根需求、β 与擦除共 13 步。若 `b` 自己会经历 fan/fan，则应当核验一个额外的对应。把体网的端口搬到清理后的网时，`D` 是否能用合法源历史给出嵌入之后的四口表？这项对应足以推出同一 `D` 下的逆 β 停机；证明从对应构造新调度。[公共参考定理](S8S10/DiscardedArgumentReference.lean) · [C₂ 与 Ω 的实例](S8S10/DiscardedChurchExample.lean)

由任意闭源正规项起步，可以有限次套上恒等应用或丢弃闭实参的应用。这样的整族输入都已满足保守翻译的停机义务，附加步数逐层相加。其余输入上的逆 β 封闭性仍是规格的证明义务。[余下输入上的等价验收条件](S8S10/ConservativeHeadAcceptance.lean)

## 当前证据的边界

[同一 Lamping 图下的两个分组](S8S10/SameOperandShape.lean)说明了为什么还要证明端口来源。一次快照中的四个变量和它们的绑定者完全相同。混合标注的实参端按内层使用分组，四格数目是 `1,1,1,1`；保守标注的另一个相遇按外层使用分组，四格数目是 `2,0,0,2`。同一套词法检查分别推出 COMM 和 ANN，二者都没有作为前提。

[GateFamilyGap](S8S10/GateFamilyGap.lean)给出了早期读法漏掉的实际端口。当正 fan 来自前一次 COMM 的输出时，需要保存穿过的是哪一支。这个现象导出了一个可独立检验的规范片段。

[PortHistoryMeaning.Admits](S8S10/PortHistoryMeaning.lean)处理原生接线能追溯到 λ 主体或 LAPP 实参、途中可以连续经过正 COMM 输出口的相遇。一个绑定见证包含最终变量和它实际绑定的 λ。沿**同一条合法有限源历史**回溯时，两者必须一同来自先前所经各端口允许的绑定线。把四个口同时暴露后即可比较源绑定与候选接线。ANN 还要求任意合法有限历史都没有非对角线见证，即使该历史只露出一部分端口。这个定义允许查阅复制历史，不要求 BK 能在本地计算它，也不假设源项有 NF。[at_native_pair](S8S10/PortHistoryMeaning.lean)证明它与这部分读法在实际相遇上的决定等价。

[投影](S8S10/PortHistoryProjection.lean)把一段实际 Lamping 图前缀给出的共同源检查点用于后续端口查询；[换序](S8S10/PortHistoryPermutation.lean)复用上游的残余置换等价。两条置换等价的源展开会把早先端口保存的绑定带到相同地址。如果再追加一个端口观察，还须验证新观察在这些存活的绑定线上一致。这一条件不能从先前观察的一致性中省去。

[有限前缀判据](S8S10/PortHistoryTrace.lean)给出这部分参考语义的充要条件。对于任意原生轨迹，轨迹上每一处实际执行的 fan 决定都有上述端口见证，当且仅当整段轨迹合法。闭项上可以用 Lamping 绑定查询核对同一条件。[正反两个实例](S8S10/PortHistoryTraceExample.lean)使用同一个输入和标注。一条 112 步运行中的十四处 fan 决定都有来源，其中四处沿途经过两个 COMM 输出口，均选择 ANN。另一条 49 步前缀也完全遵守原生接线规则，但较早的一次 COMM 已被源绑定否决。到达后来那个无合法答案的相遇不能反驳参考覆盖。

[物理计费恒等式](S8S10/ReferenceCostAccounting.lean)适用于任何已证明精化的机器。每条停机物理调度的工作量恰等于参考结构步数、纯管理步数、初始管理节点数、运行中新建管理节点数之和。结构步附带分配的管理节点也在最后一项内。该恒等式本身没有给出任何具体 BK 的复杂度上界。

[全部标注上的参考正确性实例](S8S10/GeneralPortAllPlacements.lean)使用闭项 `(λu.λz.z u u) (λx.(λv.v v) ((λc.λw.c) x))`。六个应用位置可独立取 APP 或 LAPP。对全部 64 种标注，合并后的同一读法为每个可达相遇提供来源。每条极大调度都在全网停机，根读出 `λz.z I I`，其中 `I = λx.x`。每条运行恰有一次 COMM。参考交互数随标注变化，全 APP 为 24，全 LAPP 为 61。比较调度时保留产生交互、输出口和实际决定的多重集；不同调度可以交换这些相遇发生的先后次序。证明中缓存的八份相遇表已分别[与真实参考运行核对](S8S10/GatePlacementRepresentatives.lean)，并且[每一项都另有源绑定证明](S8S10/GeneralPortChoices.lean)。

[实际 Lamping 图上的复核](S8S10/ActualPortAllPlacements.lean)在上述 64 种标注中预先固定两张可达图，供新的端口读法核对 192 次相遇。另 96 次相遇沿用早先的绑定处或初始接线观察。[112 步实例](S8S10/ActualPortTraceExample.lean)中，十四次相遇都能由同一个实际图检查点见证。[两张先后到达的图](S8S10/FamilyWindowExample.lean)还显示，变量副本可随下一次观察换到另一列。它的原绑定者仍可追溯，旧列也确实被观察为空。

对任意闭合根红式 `(λb)x`，[FrozenHeadGraphStep.checkpoint](S8S10/FrozenHeadGraphStep.lean)给出了全 LAPP 下的首个 β 对应。原生前两步对应 Flatency 初始图的一次 `.beta 0`，其中不夹杂辅助图步，残余项和逐变量绑定都一致。所有闭项上的可达相遇覆盖、后续任意原生交互与图的对应，以及全 LAPP 翻译的清理与完备性仍待证明。

### 全 `LAPP` 无条件闭合、混合标注 `T5` 反例与标注三分法

- **全 `LAPP` 参考机与物理机的全称闭合：** [AllLAPPGrandSlam.lean](S8S10/AllLAPPGrandSlam.lean) 在保守 `allLAPP` 标注下，针对**全体闭 UTLC 项**（同时覆盖正规化项与发散项）建立了 `FrontCopyFanHistory.compareRequests` 的全局 `O1` 汇合（`CompareBisim.retained_eq`）、无条件 `O4` 展开封闭（`upstream_expansionClosed_compareRequests`、`upstream_expansionClosed_frontCopyReader`）、最左最外 β 步精确守恒（`betaCount fs = loSteps`）与停机等价于正规化（`allLAPP_halts_iff_normalizing`），从而闭合了 `AllLAPPReferenceAdequate`（涵盖 `bareReferenceObservation`、`FrontCopyTerminal.fanObservation`、`FrontCopyRefinement.observation` 及 `ScopedReferenceReading.reading.observe retained` 四种观察器）和物理机 `FrontCopyMachine.implementation` 的零开销全调度正确性（`allLAPP_grand_slam_four_obligations`、`allLAPP_physical_machine_grand_slam`）。
- **混合标注上标量 `withScopes` 的反驳与按键 `maskRead` 升级：** [MixedPlacementMaskRead.lean](S8S10/MixedPlacementMaskRead.lean) 给出了闭强正规反例 `T5 := λa. λb. λc. c ((λf. f (f b)) (λy. b (λz. (a (z z)) y)))`。其在全 `APP` 标注下沿 24 步无 fan/fan 配对轨迹停机，对任意 `D : Reports` 均满足 `Halt D (fun _ => true) T5 fsT5 zT5`，但在所有标量宽度赋值 `w : Node → Nat` 下均无法被 `ScopedReferenceReading.reading` 读回（`T5_no_scoped_reading`），从而给出 `upstream_contract_unsatisfiable` 与 `upstream_O3_refuted`。引入按 `(λ, ForkKey)` 掩码的 `maskRead` 后，`T5` 得以正确读回正规形（`T5_maskRead_succeeds`），与 `T3` 一同严格分离了四层读回谱系（`readback_hierarchy_strict_separations`）；同时证明了 `allTrue` 盆地对全部 26 条原生规则无条件封闭（`step_allTrue_stackRead_all_26_unconditional`）。
- **标注三分法与指数共享差距：** [PlacementTrichotomy.lean](S8S10/PlacementTrichotomy.lean) 在任意标注上证明了 `O1` 汇合与仿射闭项全标注一致；在 `sharedIdTower n = D^n I` 上证明了 `allAPP`（`4n + 2` 步）相对 `allLAPP`（`12·2^n - 6n - 10` 步）的指数共享分离（`sharedIdTower_allAPP_vs_allLAPP_exponential_gap`）；证明了全 `APP` 对擦除发散参数不满足展开封闭（`allAPP_not_expansionClosed`）；并在 `K (D^n I) Ω` 上建立了 `allAPP`（发散）/ `allLAPP`（指数停机）/ `mixedArgGate`（线性停机）的三向三分法（`k_sharedIdTower_omega_grand_trichotomy`）。
