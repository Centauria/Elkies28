# Batch 01：类域论透明化与局部兼容性验证

## 范围

本批次只包含以下三个已实际编译的模块：

- `ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.FinitePadicAuxiliaryField`
- `ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.Factorization`
- `Lib.ClassField.Global.FullIdeleCohomology`

这不是完整 rank 证明，也不是 `K28Arithmetic.Audit` 的完成证明。普通生成、
剩余 non-scalar 行关系、整数核精确性、完整 odd-primary 数据和最终 $g_S=13$
仍然未完成。未通过的其它 source targets 不纳入本批次。

## 实际修改

### 1. FullIdeleCohomology

只增加局部：
```lean
set_option maxSynthPendingDepth 3
```

这保持声明和证明体不变。原 canonical 源码能够编译；新 Main 的默认配置
在该文件中此前出现 idele quotient/idele class 的类型和定义相等错误。
单独使用该 synthesis-depth 设置通过源码级对照与新 Lake 构建。
没有全局铺开旧选项，也没有改变定理的前提或结论。

输出 SHA-256：
`d86b4f93d52b0577f20307286d71322d5a960ad816bcff848994726bb6577106`

### 2. 六处命题的透明化

`Factorization.lean` 中 3 处、`FinitePadicAuxiliaryField.lean` 中另外 3 处
（合计六处命题）由原 `opaque` 改为 `theorem`。这些声明的 binder、所表达的
命题和证明体保持原样。

### 3. 一处数据见证

`numberFieldTowerFinitePadicAuxiliaryLocalGlobalRepresentative` 返回的是
`{z // P z}` 数据子类型，而不是命题，所以不能改为 `theorem`。

直接改成透明 `def` 时，实际出现了 `isDefEq` 超时；机械增大 heartbeat 也没有完成。
当前采用：

1. 保留完整辅助域、范数下降和兼容性质证明，作为实际证明出的
   `exists_numberFieldTowerFinitePadicAuxiliaryLocalGlobalRepresentative`；
2. 由原公开名称和原有 binders 定义一个 `def`，返回原来的 `{z // P z}`；
3. 通过 `Classical.choose` 和 `Classical.choose_spec` 提取该数据及两条性质。

公开返回类型不变。下游 `Factorization.lean` 只使用
`data.1`、`data.2.1` 和 `data.2.2`。

**不声称这个 choice-extracted 对象与原 opaque 见证的隐藏计算形式完全相同。**
也不声称选择的代表元唯一。`Classical.choice` 属于允许使用的三个基础公理之一，
没有新增假设、外部 `External.*` 输入或自定义 axiom。

新有限辅助域文件输出 SHA-256：
`210cb003cdf50c89a7bab73a9777662af746f05835bcc33d76f16b29ff45d676`

`Factorization.lean` 输出 SHA-256：
`b2376ada8838f4e03ad43e10c1c0999788a2a7b70ce0d68e5f0a4e0f94bda4ea`

原始 canonical provider 路径和原始输入 SHA 保留在
`ARITHMETIC_PROVIDER-MAP.tsv`。`ARITHMETIC_TRANSPARENCY.json` 另外记录
公开签名不变、但不承诺原计算见证完全一致的范围。

## 实际构建结果

使用当前 Lean 4.36.0 和固定的模块依赖，在外部 descriptor-9 共享锁下运行，
通过 `LEAN_NUM_THREADS=1` 控制 Lean 线程，不累加未通过实验的缓存成功记录。

### 类域论两文件及下游

```bash
lake build ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.FinitePadicAuxiliaryField ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.LocalGlobalArtinCompatibility.Factorization
```

结果：
- `FINITE_PADIC_PUBLIC_HELPER_RC=0`；
- `Build completed successfully (10305 jobs)`；
- `FinitePadicAuxiliaryField`：9.1 秒；
- `Factorization`：5.4 秒。

这里的 `jobs` 包含依赖与复用缓存，不代表有 10305 个新的数学定理。

### FullIdeleCohomology

```bash
lake build Lib.ClassField.Global.FullIdeleCohomology
```

结果：此前实际输出 `Built Lib.ClassField.Global.FullIdeleCohomology (8.4s)`。
随后对该单目标单独执行同一命令，得到 `FULL_IDELE_STANDALONE_RC=0` 和
`Build completed successfully (19965 jobs)`。两次输出区分了首次编译与后续缓存 replay；
没有把含其它失败项的联合命令的退出码记为此单目标的成功值。

## 签名与公理

对以下九个声明分别运行了 `#check`（名称可解析）、`#print sig` 和
`#print axioms`：

1. `exists_finitePlaceNormDescent_localGlobalRepresentative`；
2. `exists_finitePlacePrimaryNormDescent_localGlobalRepresentative`；
3. `exists_finitePlacePrimary_cyclicFixedFieldRepresentative`；
4. `numberFieldTowerFinitePadicAuxiliaryTopPlace_automorphism_apply`；
5. `numberFieldTowerFinitePadicAuxiliaryAutomorphism_mem_topPlaceDecomposition`；
6. `numberFieldTowerFinitePadicAuxiliaryTopDecompositionGroup_eq_chosen`；
7. `numberFieldTowerFinitePadicAuxiliaryLocalGlobalRepresentative`；
8. `exists_numberFieldTowerFinitePadicAuxiliaryLocalGlobalRepresentative`；
9. `New.fullIdeleToClass_equivariant`。

`TRANSPARENCY_SIGNATURE_AUDIT_RC=0`。实际解析得到九条陈述报告，全部只含：
```text
propext, Classical.choice, Quot.sound
```

特别地，原数据见证的输出是 `def ... : {z // ...}`，而没有被偷换成
`∃ z, ...` 的命题接口。辅助存在性定理与该数据对象的区别也在展开签名中可见。

运行审查的工作目录与原始日志：
- `.scratch/elkies28-main-migration/transparency-validation/Audit.lean`
- `.scratch/elkies28-main-migration/transparency-validation/Audit.log`
- `.scratch/elkies28-main-migration/transparency-validation/Audit.axioms.json`
- `.scratch/elkies28-main-migration/logs/finite-padic-public-helper.log`
- `.scratch/elkies28-main-migration/logs/local-compatibility-focused.log`

这些是本地验证记录，不提交 `.olean`、`.lake` 或临时日志。

## Hash 和记录

更新后重新运行：
```bash
sha256sum -c research/elkies28-rank/checks/ArithmeticIntegration/ARITHMETIC_PROVIDERS.sha256
```

全部 **9,149** 个输出通过。canonical provider 输入没有改动；验证中显式保留
来源字节变化和局部兼容改动，不把全部 provider 再称为 byte-identical。

其它既有 working-tree 内容没有并入本批次，特别是原先已修改的
`research/elkies28-rank/checks/K28ScalarRelations/logs/K28ScalarAllIntervals.log`。
