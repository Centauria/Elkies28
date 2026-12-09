# Batch 15 — DedekindDomain.Ideal.Basic 三声明修复（私有验收）

## 验收范围

`smxfcuvit` 两个方向均已验收：

1. `m2/d1`：实际 K28 import 闭包中的三声明普查及属性/API 分类；
2. `m1/d2`：对应的 LowerBoundLocal 去重与完整私有 Arithmetic/Audit 构建。

这项验收支持的是**全局三个无关定义/定理的迁移兼容修复**，不是普通生成、类数、二局部饱和或最终 rank 证明。不要把“能够统一审计”误读为原先的数学输入全部被供给。

## 精确的源码变更

原 `LowerBoundLocal`：`ab0e34bdb22707625852df6de352a8f2c06e28e11d6a9071dbea10b187b54ee7`。

完整候选：`935139eed194dd799e5f5d52bab4703b7ed9df061ce05837847b87f9672b90bb`。

精确补丁：`9425a0b80f25121e9a71f967890c393ff076908e243bcdfad82e0e56f7e7be65`。

实际变更只有：

- 添加 `import TauCeti.RingTheory.DedekindDomain.Ideal.Basic`；
- 删除局部 `IsDedekindDomain.HeightOneSpectrum.eq_maximalIdeal`；
- 删除局部 `IsDedekindDomain.HeightOneSpectrum.comapOfNeBot`；
- 删除局部 `IsDedekindDomain.HeightOneSpectrum.comapOfNeBot_asIdeal`。

迁入 Ideal.Basic 保持 `ad0053f6c23ed93bea404ab514b9e04fc26c4db428b58e9b252acbc3a5583fec`，之前 determinant/FractionalIdeal/ClassGroup 修复以及不同的
`SInteger.exists_mem_notMem` 保持不变，没有条件包装、axiom、proof hole 或禁用的资源掩盖。

## 语义/API 而非仅名字比对

- `comapOfNeBot` 的展开 type/body 一致（除以 universe/private-proof 名称的差异）；构造含三个真正的理想字段。
- `eq_maximalIdeal` 相同全称、相同 type 和证明体（除 universe 名）。
- `comapOfNeBot_asIdeal`：迁移版仅保留两个 `CommRing` 实例，旧版另外包含两项 `IsDedekindDomain` 前提。因此老 specialization 的数学结论保留，
  迁移 API 更一般。直接声称“API identity”是不准确的。
- 投影在两个版本都是 `[simp]`，但旧版还有自动推导的 `defeq/backward_defeq = true`；迁移版无这两个属性。这个 metadata 变化被独立属性探针记录，未隐藏。

coordinator 独立的静态普查重现了 9,288 个本地 imports、804 个外部 import 名、95 个 candidate modules 与三条完整名称冲突，不是只查第一个重名。
完整清单在 `research/elkies28-rank/checks/IdealBasicCollisionCensus/`。
隐私/源名称、private proof prefix 比较所用的 normalization 仅是审查后处理器；不改任何 Lean statement/proof object。

## 独立 coordinator 重放

复制 member source 后，使用正常当前 root artifacts 的完整 mirror，并去除任何已重建 root artifacts 的 fallback。分开 fresh、cached、baseline；没有拿 member `.olean`
直接当作验收对象。曾中断的执行没有默认视为成功；保留已正式记录的 fresh targets 后续继续完成。

最终 `replay-clean-1/RESULT.json` 给出：

| 项目 | 结果 |
|---|---:|
| 符合预期的成功 targets | 55 |
| 符合预期的负测试（pair-only 及原环境碰撞） | 2 |
| fresh ordinary artifacts（非 root-symlink） | 95 |
| 显式 cached mirror symlinks | 92,189 |
| 所有检查标准 axiom reports | 221 |
| coordinator checklist unexpected failures | 0 |

重点实际 Lean 时间：

- fresh candidate LowerBoundLocal **67.50 秒**；
- K28Arithmetic **557.87 秒**；
- K28Audit.All **4.43 秒**；
- K28Arithmetic/Audit **796.12 秒**；
- fresh original LowerBoundLocal 以及剩余 signature/API/attrs probes **77.34 秒**；
- actual eight arithmetic `axioms ok` assertions。

只删除 `comapOfNeBot` 的投影与定义的 pair-only 版本确实失败在另一个真实的 `eq_maximalIdeal`；不能漏写为 pair-only 已修。合并环境中旧的
`SInteger.exists_mem_notMem` 与新 `HeightOneSpectrum.exists_mem_notMem` 共存，证明没有误删。

全部 221 条 `#print axioms` 验证都只含
`propext`、`Classical.choice`、`Quot.sound`。八项 Audit `assert_axioms_only` 同样通过。
其中 `ordinary_class_card_dvd_presented_card` 仍显式需要：全部149155行及 `ordinaryPi` 的真实 integral surjectivity。
`FinalProof.rank_ge_92618` 也不改变它是矩阵秩界限而非最终 rank 28 的含义。

## 根目录验证状态

根目录已采用完整候选，逐字节对比相同。实际 root `K28Arithmetic.Audit` 随后已**完成 RC0**：
**37,513 个 Lake 任务，16,255.71 秒，最大 RSS 12,251,292 KB**。
真正有8组 arithmetic `assert_axioms_only` 声明通过；完整任务没有错误行。
这一验证约定的是候选 source SHA `935139ee…` 的 root 集成，不是最终 rank 或普通生成判定。日志和编译产品不纳入提交。

全局数学缺口仍然存在：真实 ordinary generation、133,640 non-scalar 行关系、mod-2/int saturation、
R = ker ordinaryPi、真实类数、完整 g_S=13/Selmer/descent wiring 和原 rank_elkies28。
这些不能被 Audit 的 bounded scalar/right-kernel/valuation/finite-index 工具证明替代。
