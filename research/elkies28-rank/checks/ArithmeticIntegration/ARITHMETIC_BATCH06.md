# Batch 06：FittingIdealsAndLengths 与 HallAlgebra

## 范围

所验收的来源为 `smxe74uq9/m5`（Direction 5）。本批包括
- `Lib.General.Algebra.FittingIdealsAndLengths`
- `Lib.LocalGL.Green.HallAlgebra`

并验证直接 consumer：
`CoefficientRings`、`SelmerModules`、`CuspidalFunctions`。

不把它扩张为全库、最终 rank、普通生成或整数核完整性的主张。

## 原错误与证明修复

### Fitting

在新 Main 中 `length_obeying_relationsOn_le` 原本缺少 `Free O ↥φ.range` instance。
候选只在已有 proof 的内部建立：
- `Free O Z`（源于已有 finite torsion-free DVR module）；
- 其 dual 的 `Module.Finite`；
- `φ.range` 的 `Module.Finite`；
- `Free O φ.range`，也来自 finite torsion-free module。

关键是这里使用 `Module.free_of_finite_type_torsion_free'`，而非修改 theorem
签名或伪造所需的 freeness。`Finite`、`Free` 等的实例已经实际 typecheck。

最终源 SHA-256：
`047c5a4d92c724b75f8eed3f7dd7b0b607b7df219676d32dab2f03e523578394`。

### Hall

`simClassOf_eq_dualMap` 的 polynomial-quotient 等式改用逐点
`Algebra.smul_def`、`Ideal.Quotient.algebraMap_eq` 和 `ring` 完成，实际闭合原来
残余的 summand equality。另对 `classInner_evalGL_prod` 使用局部
`set_option maxHeartbeats 400000 in`，对应一个已经实际重现的 `whnf` 超时；
不把它用于绕开前述代数错误，也不提高全库资源限制。

最终源 SHA-256：
`59f9b07557406bad005f267988b00a13cdaec0d3fdf2a43e099393a248fe3193`。

## 独立 coordinator 复核

源复制到 `.scratch/elkies28-smxe74uq9-m5-review/member`。初次 replay 停在
setup overlay 的目录 guard（RC65），原因是原脚本保护只能重置原会员路径。
只对副本添加相同精确路径保护，仍然仅 reset 副本的 `overlay-build`；没有改动
canonical 或 member proof sources。随后 `scripts/replay-all.sh` 返回真正的 RC0：

| 阶段 | 结果 |
|---|---:|
| Fitting fresh raw Lean | 11.20s，RC0 |
| Hall fresh raw Lean | 34.25s，RC0 |
| CoefficientRings fresh source | 4.88s，RC0 |
| SelmerModules fresh source | 3.11s，RC0 |
| CuspidalFunctions fresh source | 18.80s，RC0 |

fresh object 在 private overlay 中以 regular file 取代同名 dependency artifact；
没有其他 provider 被覆盖。
canonical integrity checks 与三文件的 code scan 均无禁用构造或新增公理。

三条实际展开声明：
- `New.length_obeying_relationsOn_le`
- `New.simClassOf_eq_dualMap`
- `New.classInner_evalGL_prod`

各自公理报告均为 `propext`, `Classical.choice`, `Quot.sound`，不含其它项。

## 分支中的 Lake 验证

应用到目标路径后，直接调用：
```bash
lake build Lib.General.Algebra.FittingIdealsAndLengths \
  Lib.LocalGL.Green.HallAlgebra Lib.General.NumberTheory.CoefficientRings \
  Lib.GaloisRep.Main.SelmerModules Lib.LocalGL.Green.CuspidalFunctions
```

输出 `ADOPTED_FITTING_HALL_AND_CONSUMERS_RC=0`，整体依赖任务全部执行完成。
原始输入和更新输出的 provider hashes 分开记录；表示 canonical 原文
byte-identical 的数量相应缩减，不把历史 stdout 文件当作此批验证依据。
