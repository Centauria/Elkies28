# Batch 13 — FractionalIdeal 去重（有界验收）

## 范围

`smxf2qvy5/m1/d1` 的私有方向已经验收，只处理
`FractionalIdeal.toPrincipalIdeal_eq_one_iff` 的重复声明。并非完整
`K28Arithmetic` 或 `K28Arithmetic.Audit` 通过，不是 rank 28 的证明，也不是普通生成。

## 实际源码变更

输入仍为 Batch 12 验收后的 LowerBoundLocal：
`0116db8f8385b2b371916dd9d160b5a45ee3179f13c5767071a7981aa52e74bd`。

候选完整源：
`f7f7e0320f9097bdce2e09ce1bbf60415d09c3b8ad7fb06a4fd3904da75d361f`。

精确补丁：
`99d86b02c00723658689bdf3a01937b5d526c77d1e3276c79130389e81c2bc19`。

增加 `import TauCeti.RingTheory.FractionalIdeal.Operations`，删除旧的六行局部引理。
Operations 的 SHA 不变：`0f671ae6f9159918a7800740a219954eb572012b0fe05c9a66b77eb11ef0c15d`。
独立重放中的补丁 round-trip 与源码 byte comparison 都成功。没有修改 determinant 或新增定义、
包装、公理、资源选项或证明捷径。

## 公开签名和 API 差异

旧声明的显式参数为：

```text
{R} [CommRing R] {K} [Field K] [Algebra R K] [IsFractionRing R K] [IsDomain R] (u : Kˣ)
```

迁入定理（也是候选公开结论）为：

```text
{R} [CommRing R] {K} [Field K] [Algebra R K] [IsFractionRing R K] (u : Kˣ)
```

因此，旧上下文的同一数学结论被泛化：量化参数中不再有那项显式 `[IsDomain R]`。
它不增加数学前提，但也**不是 binder-identical 的旧 API**：旧的完全显式 `@` 调用
包含另一个 instance 参数。

候选与迁入 target 的完整 type text 一致。coordinator 独立比较还确认
`FractionalIdeal.nthRootClass_eq_one_iff`、`ClassGroup.mk_eq_one_iff_exists`、
`ClassGroup.mk_toPrincipalIdeal`、`Matrix.det_blockDiagonal'` 的公开 type 保持一致。
两处 in-file target 使用与 Operations 中的 negation 使用都是位置参数推断；旧上下文和更一般
no-domain 具名参数 probes 都通过。没有生产代码 named-argument/`@` 调用需要改写。

旧、新 target 均不是 `[simp]`；迁入的 `toPrincipalIdeal_neg` 保持 `[simp]`。

## 独立重放

复制源并明确**移除根 artifact fallback**后重放，统共 31 项：26 项预期 RC0，5 项预期
RC1 NOT_PASSED。每项目源码输出 fresh，缓存依赖仅在完整的 private mirror 中给出。

- 原候选与现候选 `LowerBoundLocal` 分别用时 **78.11 s / 78.22 s**；
- `DescentToSelmer`、`K28KummerArtinBridge`、`UpperGapUnified` 三个直接消费者与所测链路在原、
  新环境均重新编译；
- `TauCeti/.../Operations`、`ClassGroup/Basic`、determinant 模块和 Coordinate 重新编译；
- 全部 31 项用时合计 **245.25 s（逐目标时间求和）**；
- 完整 cached mirror 有 **92,226** 个 symlinks，fresh outputs 为 **36** 个真实文件；
- **5 + 2 + 5 = 12** 条 axiom 报告，均只含
  `propext`、`Classical.choice`、`Quot.sound`。

原最小 import 与原完整 K28Arithmetic 再现金句 `toPrincipalIdeal_eq_one_iff` 冲突；
候选两个后续 probe 都越过该项而进入 `ClassGroup.mk_eq_one_iff_exists`，目标标签没有残留。
称这是 bounded proof build，不是完整迁移 RC0。

## 实际根目录验证

候选逐字节接入根目录后，`K28Audit.All`、`LowerBoundLocal`、vendored determinant 及
Coordinate、`TauCeti/.../Operations`、三个直接消费者、Selmer/FactorRing/small-residue/
ordinary-class-transport 的构建已达到：

```text
Build completed successfully (19221 jobs)
ROOT_TARGETS_RC=0
OUTER_TARGETS_RC=0
```

末段主 `K28Audit.All` 的 **34** 条 axiom 报告都只含标准三公理。源码签名比较和产品哈希
另有 `ARITHMETIC_BATCH13-ROOT-VALIDATION.json`。

最初几次前台调用触发了运行时限（约一小时、约二十五秒、约一小时），没有将它们的
中断当成 Lean 失败。保留已完成 cache 后，最后成功调用于
**2026-12-08T21:51:19Z** 获得锁，**189.08 秒**完成。这个数字只是成功续跑一次的用时，
不是整个尝试的总时间，也不是全部 fresh 编译量。没有将早期中断或中间对象冒充完整新验证。

## 下一道阻塞，不作绿色宣称

现在可以确认的下一冲突是：

```text
import TauCeti.RingTheory.ClassGroup.Basic failed,
environment already contains 'ClassGroup.mk_eq_one_iff_exists'
from LowerBoundLocal
```

`ClassGroup.mk_toPrincipalIdeal` 在源码中也重复，但先前只由源码检视知其存在，不能把它冒充
已经由编译器独立触到的第二个错误。`smxf8ne75` 的任务是将这两个声明作为一个整体处理，
而不是再为第一个留下第二个。`K28Arithmetic.Audit` 因没有 producer，未运行其全部检查。

全部 133,640 non-scalar 行、ordinary generation/saturation、精确整数核、
真实 ordinary class number、最终 Selmer/descent 与 rank 28 仍然是开放缺口。
日志和编译产物不进入提交。
