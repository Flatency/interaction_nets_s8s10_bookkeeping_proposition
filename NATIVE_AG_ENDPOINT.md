# 普通读取到实际 AG 端点：范围与复跑

候选基于 main `acfaa7ce626d031422b0d54523b024e601f1f8a5`；不包含或依赖
`af4defc` 新增的 `NativeAnnLastWitness` 固定 ANN 见证。九份 Lean 文件保持
已核验切片 `ea61c71382b8fba705e7abc37cb8e00431794176` 的原 blob。

`NativeOrdinaryAGEndpoint.reduces` 的输入是闭源项 t、从同一 t 的实际 AG 初网
出发的有限 `AG.GraphTrace`（终图 g），以及值 v 的单向同地址 indexed observations。
`Observations g root v` 对 `encode v` 的每个有效地址 p，要求同一 g 的实际
`RootAccess` 在 p 观察到相同 `AG.AccessShape`；变量观察包含 de Bruijn 下标。
不要求反向覆盖、正常形、AG 停机或原生全网停机。

证明复用实际的 `LampingProjection.project` 得到 `t.Reduces u` 和 `AG.Matches`
u，再以 `shape_iff`、`AddressReadback.fits_iff`、`unique` 从单向观察推出 v=u。
`quotient_eq` 进一步给出 `Quot.mk Term.Beta t = Quot.mk Term.Beta v`。
`same_term` 可独立用于任意有限命名类型的实际 AG 图；它不需要可达性。

这是一个端点组合接口，不是原生轨迹模拟。v 可取成功原生读取的值，但调用方仍须
从获准的原生轨迹构造上述**同源实际 AG 轨迹及同一终图上的 indexed observations**。
本模块没有证明该构造，没有把固定 ANN 或显式单键等同公共产生键，也未闭合②。
中间普通读取可以失败；端点定理不对中间读取作假设，但也不能凭它跳过模拟义务。

## 实际依赖切分

原入口经词法动态、终态策略导入 `NestedProjectionMeeting`。本改动将原声明搬到
四个轻量模块，保持原命名空间和定理名称，旧模块重导出它们：

- `LexicalSubtermCore`：纯词法地址引理；三个旧私有辅助引理改为公开，供原动态后半部调用。
- `LampingProjectionCore`：原投影声明和证明体；旧 `LampingProjection` 继续导入词法动态。
- `AddressReadbackCore`：原 Query、Fits、assemble、lookup 及其引理。
- `AddressLampingShapeCore`：原实际 AG Shape 与 shape_iff。

原声明从旧文件删除，未保留同名复刻；端点导入的就是被旧入口重导出的实际接口。
新的本地依赖闭包不含 `NestedProjectionMeeting`。旧重入口的兼容构建须单独核验；
轻量目标通过不意味着重入口或全库通过。默认入口不改。

前一切片实际运行旧 `AddressLampingPaths` 入口，在 180 秒依赖构建预算内超时，
尚未完成；该次日志未重新出现退出 137，不能据此声称修复了 `NestedProjectionMeeting`。
本候选保留这一兼容性边界，没有把轻量入口通过升级为旧重入口兼容通过。

## Lean 4.24.0 复跑

```sh
python3 scripts/verify.py modules S8S10.NativeOrdinaryAGEndpoint
python3 scripts/verify.py audit
# 原重入口兼容性单独检查；此前 180 秒未完成
python3 scripts/verify.py modules S8S10.AddressLampingPaths --timeout 180
```

无 Elan 时加 `--toolchain-bin /absolute/path/to/lean-4.24.0-linux/bin`。
默认清单保留原 34 项，仅新增 `NativeOrdinaryAGEndpoint.reduces` 与
`NativeOrdinaryAGEndpoint.quotient_eq` 两项，共 36 项。
交付包另有包含三个端点定理及实际上游接口的 `axioms.json`，可传给
`verify.py audit --manifest ...`；`Whitelist.lean` 强制检查三标准公理白名单。
