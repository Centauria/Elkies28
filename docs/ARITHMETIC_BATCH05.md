# Batch 05：MinorBasis 与 ProjectiveSpace 兼容修复

## 范围

本批包含 `Lib.GLn.SchurModule.MinorBasis` 和
`Lib.General.Geometry.ProjectiveSpace`，来源 `smxe74uq9/m4`（Direction 4），
以及已实测的直接消费者 `SchurMatrix`、`DenseComplexPoints`。

原始 canonical 输入和 SHA 不改动，输出两文件分别为
`2f5fc66a93611118a23eedc55ae0bf11f6539aa9b16a2d00f4234ea926b7e0e5`
与 `a1f9dc23204ec3cfd6bde870d0f401597d1fd27127e16d373ee13120727227dc`。

## 证明与类型改动

### MinorBasis

- 用显式 `MvPolynomial.aeval (R := R) (S₁ := P)`、`MvPolynomial.X` 和
  `Finsupp.single`，确定嵌套多项式与 indicator 的类型；
- 将原本的 `AddMonoidAlgebra.commRing (R := P) (M := ℕ →₀ ℕ)` 显式提供给对应
  `MvPolynomial` 结构，不增加 freeness、commutativity、flatness 或其它假设；
- 保持原 `degree_rowExpansion_mem_interlacing` 的声明和矩阵/多项式对象；
- `maxHeartbeats 800000` 只包裹这一个 theorem。默认限制下，同一保留的
  h_factor simp/ring 计算确实实际超时。它不是遮蔽未知类型或赠送原假设。

### ProjectiveSpace

在两处使用整数、零次齐次子模和 `MvPolynomial` 的组合上提供：

```lean
letI : IsScalarTower ℤ (homogeneousSubmodule _ ℤ 0) (MvPolynomial _ ℤ) :=
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
```

这是 algebra-map 复合的直接相等，未添加新的代数条件。公共 hyperplane 和
properness 声明不变。

## 独立 coordinator 复核

复制 member 到 `.scratch/elkies28-smxe74uq9-m4-review/member`，显式调用 Lean 4.36。
分别运行 `replay.sh fresh` 与 `replay.sh cached`，均 RC0。新候选对象存入独立
private overlay，而不是使用源会员报告代替验收。

fresh 阶段的两个文件和 fresh source 的 `SchurMatrix`、`DenseComplexPoints` 均通过。
两次 source/private-olean receipts 都一致。实际公有签名包括：
- `New.GL.degree_rowExpansion_mem_interlacing`
- `New.ProjSpace.isProper_specZIsTerminal_from`

十组公理报告恰为：
- `New.GL.degree_rowExpansion_mem_interlacing`
- `New.GL.HasLeadingTerm.leadingCoeff_mem_nabla`
- `New.GL.nabla_le_span_of_hasLeadingTerm`
- `New.GL.exists_isStdMinorFamily`
- `New.ProjSpace.hyperplaneBundle`
- `New.ProjSpace.isProper_specZIsTerminal_from`
- `New.ProjSpace.isLinearSystem_hyperplaneBundle`
- `New.isProjEmbedding_projSpace`
- `New.LineBundle.IsLinearSystem.exists_hom_projSpace`
- `New.LineBundle.exists_picClass_eq_pull_hyperplane`

全部仅依赖 `propext`, `Classical.choice`, `Quot.sound`。

## 分支落地后再编译

```bash
lake build Lib.GLn.SchurModule.MinorBasis Lib.General.Geometry.ProjectiveSpace \
  Lib.GLn.SchurModule.SchurMatrix Lib.General.Geometry.DenseComplexPoints
```

`ADOPTED_MINOR_PROJECTIVE_AND_CONSUMERS_RC=0`、
`Build completed successfully (18267 jobs)`。实际用时：
MinorBasis 18s、ProjectiveSpace 5.2s、DenseComplexPoints 6.4s、SchurMatrix 7.7s。

`Lib.Shimura.Uniformisation.HolomorphicFamilies` 随后独立检查，已不再因为它先前
缺失 `TestCategory.olean` 而失败，但现给出两个真正的后续类型问题：第 666 行
矩阵/标量写法顺序，以及第 970 行 Riemann form 的等式变换。这些不在当前批次的
验收范围内，将另行修复和验证，不能称为该 consumer 也已通过。

不新增渲染出的 `.log` 文件到 Git。后续 docs/provenance 保留原始输入 SHA 与新的
输出 SHA；不把原输入和输出误称为 canonical byte-identical。
