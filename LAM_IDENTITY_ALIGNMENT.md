# Identity-body λ 复制的完整入口读回

`NativeLamIdentityRead.IdentityBody` 只要求实际旧 λ 的体端 2 与自己的绑定端 1
直接相连。给定闭源编译后的真实 LAM-copy，以及连到旧负 fan 分支 b 的保留外部
入口，`alignment` 从真实接线和 retained key 构造 `NativeRelationalRead.Alignment`：
旧入口跳过一层 fan，新体端跳过两个新前沿，随后对齐 λ 或 binder 层。

`iff_readable` 对任意输入栈给出该入口的完整有限读回等价。左右栈和外层环境可以
独立选择；只要求各自选中的 λ owner 不在自己的外层环境中，不假设读取结果、
精确下标相等或整体 owner 映射。`reads_identity` 进一步证明旧 3 层、新 4 层都
读出 `λ.0`，因此不是成功集合为空时的等价。

`old_success_shape` 从旧读取成功本身推出旧 owner 缺席。`forward_of_success`
只再要求目标环境中的 owner 均驻留于旧图，由分配新鲜性推出新 owner 缺席，并
调用 Alignment 的通用转移。目标环境驻留性仍是前提，尚未从任意完整图遍历导出。
返回项相同不声明终栈相同。

这是直接 identity body 的结构子类，未覆盖共享体、通过任意透明路径返回的绑定，
或完整复制上下文中的全根语义。推广时，后继关系须记录 fan 压栈/弹栈后的动态分支、
λ 展开时的 owner 与词法位置对应，并对 application 的两个递归后继分别维持关系。
同一物理 owner 的多次展开不能直接替换为一个固定新 owner。

固定 Lean 4.24.0 的定向入口：

```sh
python3 scripts/verify.py modules S8S10.NativeLamIdentityRead
python3 scripts/verify.py audit
```

无 Elan 时加 `--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`。
本增量包含实际复用的 `NativeRelationalRead` 接口。默认审计仅追加通用
`NativeRelationalRead.iff_readable`、实际 `NativeLamIdentityRead.iff_readable` 和
`old_success_shape` 三条。结论只覆盖所选复制分支入口及任意合格环境，不是整网
任意上下文的读回保持；目标构建及审计通过不代表全库通过。
