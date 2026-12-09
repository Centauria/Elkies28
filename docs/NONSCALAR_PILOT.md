# Non-scalar 前 20 行 pilot：已验证结果

## 结论

当前分支已经把真实 `FullData.A` 的 0-based 前 20 行逐行接到普通类群，并完成 Lean 核验。对 `N = 0, …, 19`，[GeneratedPilotAssembly.lean](../proof/NonScalar/GeneratedPilotAssembly.lean) 分别给出无条件定理：

```lean
theorem rowNNNNN_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨N, by decide⟩) = 0
```

实际声明名从 `row00000_ordinaryPi` 到 `row00019_ordinaryPi`。这里使用原始 149155×92638 有符号 CSR 的真实行、真实保留列和实际 `HeightOneSpectrum`；不是重新选择 20 个关系、奇偶支持矩阵、局部化类群或模 2 类群。

本结果只覆盖 `[0,20)`。它不声称其余 149135 行已经验证，也不单独推出满秩、整数核精确性或最终曲线秩定理。

## 证明链

1. [replay_data.py](../scripts/non-scalar/replay_data.py) 从固定祖先提交提取五个有哈希锁的原始输入，重建 signed CSR、保留列映射和前 20 行源数据；独立校验器重新计算整数范数、符号、列顺序及 scaled 分子。
2. [ClassRowCertificate.lean](../proof/NonScalar/ClassRowCertificate.lean) 和 [ClassRowFinal.lean](../proof/NonScalar/ClassRowFinal.lean) 把 packed `FullData.A` 行、实际 merge 关系、scaled/raw 分子分母及类群线性组合接合。
3. 普通列使用精确 Hensel/理想计数证书。特殊列分别处理 2、3、5，二次 7/11/13，以及 17/19 的线性和分歧位置；另补入 scaled 分子所需的三个二次辅助位置。所有实际用到的素理想两两不同。
4. [PilotScaledAssembly.lean](../proof/NonScalar/PilotScaledAssembly.lean) 由局部理想幂和完整绝对范数等式证明每行的 scaled 分子分解，并证明公共 `c1` 分母分解。[GeneratedPilotAssembly.lean](../proof/NonScalar/GeneratedPilotAssembly.lean) 最后应用 `ClassRowFinal.ordinaryPi_A_row_eq_zero_of_scaled_and_c1`，不依赖有缺口的 `Row16Sparse` 证书。

Python 生成器只产生证书文本；理想等式、范数等式和最终类群关系均由 Lean 内核检查，外部脚本不是数学公理。

## 独立重放与 Lean 检查

在仓库根目录执行。第一条命令只在私有 `.scratch` 目录恢复带哈希锁的输入；`--output` 必须指定一个尚不存在的新目录，重放器会拒绝覆盖已有结果。JSON manifest、日志及构建产物不纳入 Git。

```bash
python3 scripts/non-scalar/replay_data.py \
  --repo . \
  --inputs .scratch/non-scalar-pilot/input \
  --output .scratch/non-scalar-pilot/replay-fresh \
  --extract
python3 scripts/non-scalar/check_pilot_scaled.py \
  --inputs .scratch/non-scalar-pilot/input
python3 scripts/non-scalar/generate_pilot_assembly.py --check
lake env lean proof/NonScalar/PilotScaledAssembly.lean
lake env lean proof/NonScalar/GeneratedPilotAssembly.lean
```

最终模块还包含 20 个 scaled 分解及 20 个 `ordinaryPi` 定理的 `#print axioms`。根代理独立直接检查的 40 份报告均只含：

```text
propext
Classical.choice
Quot.sound
```

没有 `sorryAx`、`sorry`、`admit` 或 `native_decide`。历史阶段 0 的停止条件及原始设计保留在 [NONSCALAR_MAIN_AUDIT.md](NONSCALAR_MAIN_AUDIT.md)，其中的 “NOT YET” 描述不再代表当前状态。
