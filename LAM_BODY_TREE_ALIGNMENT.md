# 有限普通共享体的 λ 复制读回

`NativeLamBodyTreeRead.BodyTree` 以真实旧图接线定义有限主体：保留 λ、APP、LAPP，
叶子为被复制的外层 binder 或保留 λ 的 binder。所有语法节点都给出实际驻留和幸存
证据；没有新图接线、读回结果或下标一致性前提。`BodyTree.of_chain` 接受此前的
任意有限 λ 链，`tree_layer` 给出非根游标也可复用的局部对齐。

两侧跨过保留 application 时，函数和参数后继均从该层同一个输入 context 开始，
不把函数读取的末栈传给参数。保留 λ 同步进入两侧词法前缀。外层 binder 的索引由
前缀长度推出；保留 binder 的位置列表由替换一个不同 owner 的外层 frame 保持，
包含缺失或重复 owner 时的失败。整个递归传递直接复用 `NativeRelationalRead`。

`iff_readable` 要求闭源编译可达的真实 LAM-copy、一个这样的有限主体、所选复制
分支的保留外部入口，以及不含旧/新外层 owner 的共同外层环境。输入栈可独立任取。
两侧这次使用同一个外层环境，不能把此前 λ 链允许独立外层环境的条件照搬过来。

为了给出无需新增 fan 的非平凡 application 见证，第一版允许读取保留 binder。
真实源项为 `((λh.h h) (λx.(λz.z) x))`：实际 β 后复制 LAM 5 × DUP− 4，主体
application 6 与内层 λ 7 保留并由两分支共享。函数支路读取 λ 7 的 binder，参数
支路读取外层 binder。正式 `NativeLamBodyTreeWitness.body_tree` 从接线构造通用
证书，`branch_equiv` 和 `restored_read` 使用通用定理；旧、新 fuel 5 都读出
`λx.(λz.z)x`。两分支与独立输入栈均已量化。

此前 `λx.λz.x` 的实例化已在基线提交 d1502cc 的正式 `NativeLamChainWitness`
中提供，本增量直接复用而不重复修改它。

范围是所选复制分支入口的有限普通共享体。未处理体内 fan、任意透明路径、动态
分支变化或整网任意上下文；也未证明任意编译体都自动具备 `BodyTree` 证书。

本轮采用固定 Lean 4.24.0 的直接轻量检查；具体命令、缓存引用与公理审计结果见
交付报告。没有重建旧重型依赖，直接检查通过不代表 Lake 目标、默认审计或全库通过。
