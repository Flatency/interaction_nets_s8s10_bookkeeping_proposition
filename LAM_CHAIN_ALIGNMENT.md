# 两复制分支共享的有限普通 λ 链

`NativeLamChainRead.BodyChain` 从实际体入口出发，沿任意有限个保留 λ 的主端、
体端前进，最终连接被复制的旧 λ binder。字段只有旧图接线、驻留 λ 和幸存条件，
没有旧/新读取结果或下标一致前提。它刻画 `λx.λz₁…λzₙ.x` 的实际读取结构；
一般定理对任意给定有限链成立，编译见证目前具体核验 n=1。

`chain_layer` 是可用于非根 retained λ 游标的局部归纳接口。两侧跨过同一个
保留 λ，保持各自上下文；新侧沿共享链保留真实请求 key 上的分支位 b，末端
绑定前沿弹出 b 并选中对应新 λ。已进入的 λ 前缀在两侧同步增长。

旧 owner 不在该前缀由幸存条件保证，新 owner 不在前缀由旧节点驻留和分配新鲜性
保证。因此末端两侧 de Bruijn 索引均为前缀长度，不是假设 positions 相等。
`BodyChain.old_read` 还给出任意链长度的精确读取结果。

`alignment` 和 `iff_readable` 复用既有 `NativeRelationalRead` 的递归定理。
输入栈可以独立选择；外层环境须各自不含所选 owner。当前轮没有把整个共享链的
旧成功进一步提升为该外层新鲜性的自动证明。

真实见证从 `((λx. x x) (λx.λz.x))` 编译，实际 β 后执行 LAM-copy。
保留 λ 6 被两新 λ 8/9 共享：新体前沿 11 连接 λ 6 主端，λ 6 体端连接绑定前沿
10。两分支实际读取旧 4 层、新 5 层均得到 `λx.λz.x`。

范围仅是所选复制分支入口的有限普通 λ 链。链内没有额外 fan 改变分支，也没有
application 双后继；尚不覆盖这些情形、任意共享体或整网任意上下文。

小范围入口：

```sh
python3 scripts/verify.py modules S8S10.NativeLamChainEnvironment S8S10.NativeLamChainPorts S8S10.NativeLamChainRead S8S10.NativeLamChainWitness
```

使用固定 Lean 4.24.0。构建或公理检查的实际执行范围以交付报告为准，目标通过不代表全库通过。
