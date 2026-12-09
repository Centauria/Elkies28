# Batch 14 — ClassGroup 及 classGroupMk 去重（有界验收）

## 范围与新增事实

`smxf8ne75/m1/d1` 处理 `ClassGroup.mk_eq_one_iff_exists` 和
`ClassGroup.mk_toPrincipalIdeal`。实际编译证明，**只做这两项删除不足**：

```text
LowerBoundLocal.lean: error:
IsDedekindDomain.HeightOneSpectrum.classGroupMk has already been declared
```

因此最终最小完整候选还删除同名的 `HeightOneSpectrum.classGroupMk`，并添加
`TauCeti.RingTheory.ClassGroup.Basic` import。它不删除其它定义、不虚构另一个碰撞、
不改 Basic/Operations/determinant，也不绘制成完整迁移完成。当前 `K28Arithmetic.Audit` 仍未放行。

## 源码和可逆补丁

输入：`f7f7e0320f9097bdce2e09ce1bbf60415d09c3b8ad7fb06a4fd3904da75d361f`。

候选：`ab0e34bdb22707625852df6de352a8f2c06e28e11d6a9071dbea10b187b54ee7`。

精确补丁：`9971904f0fa48e5681e03c917bb4b84b528c6df84ba6ad0b577cc6d6a6abf004`。

迁入 Basic 保持：`9924d008bad3bf53518c07dcd858232df2ee4794e405f15263f9f8ef791be1dd`。

独立 replay 先检查 pair-only 与 final patch 的 round-trip，以及 final patch 反向应用恢复原输入的字节一致性。
只增加 Basic import，删除上面两处定理与一个同体定义；没有新声明、包装、假设或资源选项。

## 公开 API 与透明度

对 pair 中的两个定理，旧 context 在 fraction-ring 数据之后给出 `[IsDomain R]`；
迁入 Basic 把它放在 `[CommRing R]` 之后、`{K}` 之前。数学假设和结论相同，两个 universe 参数相同，
但完全显式 `@` 的 instance 顺序不同，不能声称保持旧 API。

- `mk_eq_one_iff_exists` 仍为普通 lemma；
- `mk_toPrincipalIdeal` 仍然 `[simp]`；
- 原有重写调用保持 public consumer 的 signature；
- `classGroupMk` 的完整 type、原定义与新定义的 body 一致，不作 theorem/非 Def 替换。

coordinator 单独重跑四个 transparent checks：

1. 原始 `classGroupMk` 展开为显式 `ClassGroup.mk0` body（RC 0）；
2. 迁入版本的展开（RC 0）；
3. 候选导入后的展开（RC 0）；
4. 迁入 `classGroupMk_eq_mk0`（RC 0）。

故额外同步删除不是按名字猜测，而是保留真实类映射的必要构造。
文中此前“只修两个”的方案以其真实失败为准，不冒充通过。

## 独立重放

复制 source，并将 ROOT project artifact 从 fallback LEAN_PATH 移除。
完整 mirror 中 **92,165** 个 unchanged artifact symlinks；编译输出按 baseline、pair-only
experiment 与 final candidate 分开。Pair-only 的真实失败必须保留，不能拿根旧 artifact 代替。

| 项目 | 结果 |
|---|---:|
| 总测试数 | 50 |
| 符合预期的 RC0 | 44 |
| 符合预期的 RC1 NOT_PASSED | 6 |
| 新产生的真实 artifacts | 68 |
| 各目标 Lean 时间求和 | 348.07 s |
| 组件+消费者标准公理报告 | 34 |
| 私有 `K28Audit.All` 标准公理报告 | 34 |

这 **68** 条报告全部只含
`propext`、`Classical.choice`、`Quot.sound`。
原候选与现候选 LowerBoundLocal 分别用 70.79 与 67.14 秒 fresh compile；
三个直接 LBL importers、选定 descendant chain、
`K28UniversalPrincipalRelations`、`K28OrdinaryRankBridge`、migrated
HeightOneSpectrum / SInteger.ClassGroup 均按预期编译。
私有 `K28Audit.All` 通过，但它是完整镜像上的 direct-Lean 验证，不是重复宣称 root 全局
K28Audit.All fresh 全构建通过。

## 聚焦到的实际根验证

根目录 byte-identical adoption 之后，对实际受影响消费者的独立 Lake 验证返回：

```text
Build completed successfully (20533 jobs)
ROOT_FOCUSED_RC=0
OUTER_FOCUSED_RC=0
ROOT_FOCUSED_TIME elapsed=44.20
```

具体范围是 LowerBoundLocal、migrated determinant、Operations、ClassGroup.Basic、
三个 direct consumers 及选定的 Ordinary/Normal/Universal/RankBridge 消费者链。
包含先前保留 artifacts/cache；并不表示 20,533 个任务都来自重新 elaboration。
收据见 `ARITHMETIC_BATCH14-ROOT-VALIDATION.json`。

## 下一阻塞

候选 `K28Arithmetic` 在 24.57 秒的真实尝试后，报告独立的下一碰撞：

```text
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic failed,
environment already contains 'IsDedekindDomain.HeightOneSpectrum.comapOfNeBot'
from LowerBoundLocal
```

`ClassGroup.mk_eq_one_iff_exists`、`ClassGroup.mk_toPrincipalIdeal`、`classGroupMk` 冲突均不再出现。
`K28Arithmetic.Audit` 因缺 producer 未 elaboration，不宣称其 endpoint 公理检查完成。
`smxfcuvit` 正在分别进行下一个实际修复和真实剩余闭合的重复定义普查；没有已验收的下一 patch。

原 rank、133,640 non-scalar 行、ordinary generation/saturation、integral kernel、
真实 class number 与最终 Selmer/descent 仍未解决。日志和编译产物不进入这笔提交。
