# Batch 12 — LowerBoundLocal 行列式去重（有界验收）

## 验收范围

`smxewx8z8` 已结束：

- `m1/d1`：`LowerBoundLocal` 侧修复，经过独立复制源码重放后验收；
- `m2/d2`：反向 vendored 重导出方案的**有界负面结果**，不是可采用的修复。

这只是解决一个 import 碰撞的有界工程修复，不是完成 `K28Arithmetic`、
`K28Arithmetic.Audit`、普通生成或 rank 28。

## 实际修复与哈希

原 `proof/LowerBoundLocal.lean`：
`6fb80dfb6c2ec43c61a202d4a9356492ef392cefd3c57fb94afb74d75d6c22bf`。

采用的完整候选：
`0116db8f8385b2b371916dd9d160b5a45ee3179f13c5767071a7981aa52e74bd`。

精确补丁：
`a5d4693df07314c0f7abc1cefd551bb307a2ca62dfb9ee353aa0546de15a9e21`。

迁入的 `DependentBlockDeterminant.lean` 保持字节不变：
`d66f3904d00d731e84802b5491f402d1e81497e5ad79e6d253c0e8d50d0e245d`。

实际变更只有：在 `LowerBoundLocal` 中导入迁入 determinant 模块并删除其重复
`Matrix.det_blockDiagonal'` 声明。应用补丁逐字节复现候选。没有新增假设、
axiom、proof hole、禁止证明捷径或资源选项。

## 有界的独立重放

复制源码后的 coordinator replay 在 Lean 4.36.0、完整根/package artifact
镜像和 descriptor-9 flock 下运行，21 个测试项目与 18 个 fresh artifacts
均按预期返回。这里的 21 包含明确的负测试，**不是 21 个通过的数学定理**。

| 实际 fresh 测试 | RC | 秒 |
|---|---:|---:|
| 原 collision 的负测试 | 1 | 1.28 |
| 两组原始 signature / 两个方向数学陈述 | 0 | 2.05 / 0.76 / 2.00 / 0.74 |
| 迁入 determinant | 0 | 0.61 |
| 修改后的 `LowerBoundLocal` | 0 | 68.16 |
| `CoordinateVectorSeparation` | 0 | 0.76 |
| 联合 import 和 signature/axiom 审计 | 0 | 1.95 / 1.95 |
| 旧具名 `ι` 的兼容性负测试 | 1 | 1.86 |
| 新具名参数 | 0 | 0.70 |
| 三个直接 `LowerBoundLocal` 消费者 | 0 | 2.64 / 3.90 / 2.10 |
| `SelmerUnitClass`、`FactorRingTransport`、`K28SmallResidueFactor`、`K28OrdinaryClassTransport` | 0 | 6.11 / 3.23 / 2.71 / 2.80 |
| `K28Arithmetic` 的后续负测试 | 1 | 9.67 |
| `K28Arithmetic.Audit` 缺 producer 的负测试 | 1 | 0.06 |

八个关于 `Matrix.det_blockDiagonal'`、`LinearMap.det_pi'` 与
`LinearMap.det_piMap` 的 axiom 报告都只含 `propext`、`Classical.choice`、
`Quot.sound`。其他 package/root artifacts 作为缓存依赖，不冒充全部 fresh
重编译；member `.olean` 不是验收凭据。

## 必须公开的 API 差异

删除的旧局部定理与迁入定理在数学上互相可证，实际仓库 rewrite 消费者通过。
公开定理不是 binder-identical：

- 旧 `{ι}`、其 instances、`{η}`、其 instances、`{R}`、`[CommRing R]`，
  变成迁入的 `{o} {R} {m}` 与其后的 instances；
- 宇宙参数顺序也改变；
- 旧具名 `(ι := …)` 调用会失败，迁入具名 `(o := …)` 能编译；
- 迁入定理具有 `@[simp]`，旧声明没有。

`LinearMap.det_pi'` 的公开 statement 保留。不可称这份补丁完全保持旧 API。

## 反向路线的负面证据

 candidate v1 保留 `DependentBlockDeterminant` 为 `module` 并试图
`public import LowerBoundLocal`，直接失败，因为后者为非 `module`。
candidate v2 删去 `module` 后，孤立 re-export 和两种 import 顺序虽然可编译，
但真实 `CoordinateVectorSeparation` 因不能导入非 `module` DBD 而直接失败。

coordinator 对两个方案的负向 replay 均按预期成功：基线 0，v1 RC1，v2
负面检查满足，6 条 API/axiom 报告标准三公理。该方向没有候选用于采用，也不
被画成绿色修复。它只在上述文件边界内关闭两种直接重导出尝试。

## 后续未闭合

`K28Arithmetic` 在实际私有 trace 中已越过 determinant 冲突，随后仍 fails on
`FractionalIdeal.toPrincipalIdeal_eq_one_iff`，来自 `LowerBoundLocal` 与
迁入的 `TauCeti.RingTheory.FractionalIdeal.Operations`。因此 Audit 不完整。

按字节接入根目录后，`K28Audit.All` 与选定迁移消费者的根 Lake 重跑已经**完成并返回 RC0**：
19,219 jobs，7,424.80 秒，末尾 K28Audit.All 的 34 条公理报告仍只有标准三公理。
机器收据为 `ARITHMETIC_BATCH12-ROOT-VALIDATION.json`。构建开始时的 HEAD 是 `ffa468c`；
其后 `8fec8a9` 只删除已跟踪日志，未修改任何 Lean 源文件。没有全部 fresh 重编译的含义，
日志与 `.olean` 不进入提交。

全部 133,640 non-scalar 行、ordinary generation/saturation、整数核精确性、
真实 ordinary class number、最终 Selmer/descent 和 rank 28 仍然开放。
