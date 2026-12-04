# 真实 λ 复制的局部读取边界

`NativeLamCopyLocalRead` 连接实际 `LAM × DUP−` 的接线、retained key 和执行
reader。分支 `b` 的新 λ 为 `base+b.toNat`；绑定前沿 `base+2 : DUP+` 与
体前沿 `base+3 : DUP−` 的辅助口 `b.toNat+1` 均连接这个 λ。

`NativeLamCopyKeys.front_keys_of_steps` 从闭源项编译后的真实可达前缀推出：
两个新前沿的 `NativeRetainedFanNames.labelKey` 均等于被消费负 fan 的实际
key，无需测试键或预设读回成功。这是 `Option ForkKey` 的等式；旧键解码成功
时，两新键也解码为同一值。本模块没有另证所有可达 fan 的 key 均非空。

`body_enter` 在真实 key 上压入分支；若随后到达绑定前沿并携带相应栈，
`binder_exit` 弹出同一分支、恢复整个原栈，`selected_binder` 读到同一新 λ。
`binder_compare` 比较旧绑定层与新绑定前沿的两步通路，保留准确 de Bruijn 索引。

**环境关联是前提。** `NativeLamCopyEnvironment.IndexedOwner` 要求旧、新
环境对被选中的 owner 有相同的位置掩码；不是仅要求 owner 出现在两边。
`split_occurrences` 展示把同一旧 owner 的重复出现拆给两个新 owner 会破坏
这个关联。该环境反例没有声称来自对应的根展开路径，因而不是全局保语义失败
的反例。任意复制体遍历中的栈与环境关联仍待证明；这里没有证明整个 LAM-copy
或 root-visible 读回保语义，也没有新增 ANN、幸存键、COMM 或 AG 终点结论。

体端直接连到自身绑定端的子类已进一步得到[完整复制分支入口读回](LAM_IDENTITY_ALIGNMENT.md)；其环境条件和推广边界见该文档。

## 验证

使用仓库固定的 Lean 4.24.0：

```sh
python3 scripts/verify.py modules S8S10.NativeLamCopyLocalRead
python3 scripts/verify.py audit
```

无 Elan 时加 `--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`。
组合目标导入四个局部模块；默认审计仅新增 `front_keys_of_steps`、`body_enter`
和 `binder_compare` 三个入口。定向构建及审计不代表全库或旧重型证明闭包通过。
