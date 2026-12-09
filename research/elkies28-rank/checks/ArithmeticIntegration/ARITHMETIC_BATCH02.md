# Batch 02：TestCategory 张量化证明的 compatibility repair

## 范围

本批只有 `Lib.PadicComparison.Descent.TestCategory` 的来源兼容修复。原始方向为
`smxe74uq9/m6`（Direction 6）。本批不证明全库构建通过，不证明 ordinary 生成、
整数核精确性或最终 rank 结论。

## 根因与修复

原 canonical 源码
`26a9e2ecedeba8575216e387f00b9967fec5543e8bb4477466d0ad003b6c89ae`
在当前 Lean 4.36 Main 环境的 declaration `New.Variety.isSMulRegular_tensor_of_flat_mod`
中出现 `⊢ Function.Injective ⇑?m.202`，对应两次
`lTensor_injective_of_exact_of_exact_of_rTensor_injective` 使用的中间模块和映射未能被确定。

候选源码
`d87872fe51fb0283c4b7738f486bdabbbecc3bdb7ff920868c08b96cf373fc3e`：

- 显式提供每次使用的六个 module 参数和四个 map 参数；
- 保留原来的 exactness、surjectivity 和其它赋值 witnesses；
- 用 `Module.Flat.lTensor_preserves_injective_linearMap ι Subtype.val_injective`
  明确给出 kernel-subtype 与 `S` tensoring 时的注入性；
- **不增加 freeness、flatness 或任何其它数学前提**；
- 不改变 `IsSMulRegular (L ⊗[S] M) m` 的公开声明、binder 和结论；
- 不添加 elaboration option、import、axiom 或新的简化接口。

源码之外的 43 行 diff 只在该 proof body 内。独立检查确认：目标声明之前及本节
结束之后逐字节一致；从声明名到 `:= by` 的目标类型也不变。

## 独立 coordinator 复核

复制 member 源码与脚本到 `.scratch/elkies28-smxe74uq9-m6-review/member`，只把
审查脚本的工作目录和显式 Lean 4.36 工具链调用切换到该副本，不在 member 目录
删除或覆盖任何缓存或收据。候选和 canonical 源都被独立 SHA 对照。

验证包括：

| 检查 | 结果 |
|---|---|
| 原 canonical，当前 Main 环境 | RC1，重现 `Function.Injective ⇑?m.202` |
| 复制后的候选，fresh raw Lean | RC0 |
| 新写 Audit 源，导入私有候选 olean | RC0，展开带 `@` 的实际签名 |
| `#print axioms New.Variety.isSMulRegular_tensor_of_flat_mod` | 仅 `propext`, `Classical.choice`, `Quot.sound` |
| 源码范围、禁用 additions、artifact SHA | 全部通过 |

没有以原 member 的报告作为独立验证。随后将同样的候选字节应用到分支目录，
并再次执行：

```bash
lake build Lib.PadicComparison.Descent.TestCategory
```

得到 `ADOPTED_TEST_CATEGORY_RC=0`、`Built ... (7.9s)`、
`Build completed successfully (18271 jobs)`。这里的 job 数包括依赖复用，不是新增定理数。

## 来源与边界

成员原始记录位于 `.ultramath/smxe74uq9/m6/`。coordinator 复核的原始日志位于：

- `.scratch/elkies28-smxe74uq9-m6-review/validate.console`
- `.scratch/elkies28-smxe74uq9-m6-review/member/logs/original.fresh-setup.log`
- `.scratch/elkies28-smxe74uq9-m6-review/member/logs/candidate.fresh-validation.log`
- `.scratch/elkies28-smxe74uq9-m6-review/member/logs/candidate.cached-audit.log`
- `.scratch/elkies28-main-migration/logs/adopted-test-category.log`

这些原始日志与 `.olean` 不提交到 git。provider manifest 保留原 canonical 输入
路径与原始输入 SHA，另将当前实际输出 hash 记为 `d87872fe…`。

唯一直接 consumer 为 `Lib.Shimura.Uniformisation.HolomorphicFamilies`。完整的该
consumer 检查最初被 `Lib.General.Geometry.ProjectiveSpace.olean` 缺失挡住；
这由 `smxe74uq9/m4` 独立方向处理，**不由本批顺带宣称解决**。

旧 `research/elkies28-rank/checks/K28ScalarRelations/logs/K28ScalarAllIntervals.log` 修改
仍保持未纳入本批的状态。保留原始日志只是保护已有工作和复核材料，并不代替编译与
公理核验。
