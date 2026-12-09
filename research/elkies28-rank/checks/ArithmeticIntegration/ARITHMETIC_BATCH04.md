# Batch 04：WeakApproximation 的连续性证明兼容修复

## 范围和真实结果

本批只有 `Lib.Adelic.Unitary.WeakApproximation` 的直接 proof repair，并验证其 consumer
`Lib.Adelic.Unitary.RationalPoints`。这是当前 Main 环境中的编译兼容修复，不是最终 rank
证明或全部 proof 构建的证明。

原始源码 SHA-256：
`48f1f459e2a76dc17693bf2d09007e2a50c6fa63fe8fdea50651f2fe155ca8eb`
候选和当前输出 SHA-256：
`11a0b2af72b2128b543717ccf874cd06317554d2c569823119a33d7a2294baa1`。

## 修复对象

`New.Space.eventually_tendsto_cayleyMap` 原先在 `u_cont` 的
`fun_prop (disch := assumption)` 处发生 `whnf` 超时，default 上限 200000；其后未知
declaration 是该失败的级联，不是独立破坏。

替换后的 36 行 proof-only 文字显式给出：

- `continuous_id.matrix_map hf` 与共轭转置后 `matrix_map` 的连续性；
- 逐个 matrix entry 的标量乘法连续性；
- _γ_ 处的 Cayley-transform 连续性，及两个显式 `ContinuousAt.comp'` 合成；
- 原先的 Cayley-transform 与 `J` 的乘积和标量相减式的连续性。

这避免的是自动搜索的病理展开，不是把超时默认上限增大遮蔽目标。
声明、binder、Cayley/J/star 的方向、被近似对象和结论均不变；没有新增 import、
elaboration option、axiom 或非标准假设。

## 独立验证

成员来源：`smxe74uq9/m2`。coordinator 从复制的会员目录
`.scratch/elkies28-smxe74uq9-m2-review/member` 运行 fresh replay，而不是引用其自报通过。
副本候选输入 SHA 仍为 `11a0b2af…`。

- fresh raw elaboration 从 **2026-12-08 05:37:44Z 到 05:37:54Z**，RC0；
- 未修改的 `RationalPoints.lean` 导入该私有 fresh `.olean`，05:37:57Z 到 05:38:03Z，RC0；
- 副本的新 artifact SHA `e8b41374d5049e0ac013b1f5d790fb96bb577e073c973abf1c8b4766dfab8f28`，
  与缓存 audit 导入的字节一致；
- 五个依赖路径由实际 Main `lake env printenv LEAN_PATH` 给出，overlay 独立重建。

实际核对过的四个声明：
- `New.Space.eventually_tendsto_cayleyMap`
- `New.Space.weak_approximation`
- `New.Space.cayleyMap`
- `New.G.tendsto_componentOn`

四组 `#print sig`、`#print axioms` 共四条报告，全部恰好为：
`propext`, `Classical.choice`, `Quot.sound`。

把相同候选放到分支实际 destination 后，另一个独立 Lake 变体验证：
`ADOPTED_WEAK_APPROXIMATION_AND_RATIONAL_POINTS_RC=0`，
`Build completed successfully (18315 jobs)`，其中
`WeakApproximation` 7.4s、`RationalPoints` 4.3s。

## 未验证的其它 consumer

`Lib.Adelic.Reduction.FiniteVolume` 暂不纳入：它仍需要
`Lib/Adelic/Reduction/MinkowskiTheorems.olean`，以及更深的
`Lib/General/LinearAlgebra/PolarDecomposition.olean`。本批并没有证明这些依赖。

原始 replay 输出与 scratch artifacts 不纳入源码提交。provider manifest 保留 canonical
输入和 SHA，当前输出与动作 `entrywise-continuity-repair` 另行标记。
用户已决定后续统一清除跟踪的 `.log`，此报告不再添加任何 `.log` 文件到 Git。
