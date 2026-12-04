# d4 / C：localized class quotient 的 sound interface

## Scope 与结果

本轮完成并实际编译了一个从旧普通类群 factor-base presentation 到
`SelmerUnitClass.classTorsionRank2 (S.integer K)` 的接口。**没有**证明
`Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28`，没有证明
`OMA.solution`，没有证明 `dimNormRestricted ≤ 16 + g_S`，也没有声称已把真实
K28 数据全部导入 Lean。

交付文件：

- `LocalizedClassInterface.lean`：全部证明与 `#print axioms`；
- `LocalizedClassInterface.olean`：本轮生成的编译产物；
- `build.log`：源文件编译与 10 个 axiom 报告，exit code 0；
- `ConsumerCheck.lean`、`consumer.log`：从上述 olean 独立导入后的类型/公理检查，exit code 0。

## 严格证明的数学内容

设 `C = Additive (ClassGroup R)`、`D = Additive (ClassGroup (S.integer K))`，
`φ : C →+ D` 是 `ClassGroup.extendedHom` 的加法形式。证明完全使用现有的
`SInteger.extendedHom_surjective`，没有引入 GRH 或文献公理。

### 1. 生成性下推

`twoSpan_restrict_range_comp_eq_top_of_surjective` 证明：若完整 family `f`
生成 ordinary `C/2C`，且每个 `φ(f j)` 都属于 retained images 的 `twoSpan`，则
retained images 生成 `D/2D`。证明用二次特征标及 `φ` 的满射性。

`..._of_kill` 是特别适用于 17 列删除的版本：被省略的生成元只需在局部化后
为零。这里**不需要也不假设** retained generators 仍生成 ordinary `C/2C`。

### 2. 关系下推与数值接口

`sum_restrict_columns_map` 先把完整整数主理想关系限制到 retained columns，再
经 `φ` 下推；不要求已有行完整。

`classTorsionRank2_integer_le_card_sub_of_le_rank_of_restricted` 将上述两部分同
已有 `ClassRankMatrix.twoRank_le_card_sub_of_le_rank` 连接。于是数值特化

```
classTorsionRank2_integer_le_fifteen_of_restricted_payload
```

在明确列出的 `hgen/hkill/hempty/hA/hr` 输入下给出
`classTorsionRank2 (S.integer K) ≤ 92621 - 92606 = 15`。
这是现有 149155×92621 新矩阵的正确消费方式，而不是一次新的秩计算。

另一个版本 `..._of_local_relations` 允许直接使用只在局部化后成立的关系。
其数值特化

```
classTorsionRank2_integer_le_twelve_of_three_extra_relations
```

接受真实的 149158×92621 局部关系矩阵 `B`、逐行关系证明 `hB` 及
`rank B ≥ 92609`，给出 `g_S ≤ 12`。这使“旧 149155 行加三个额外
presentation-level 行”的证书有直接可编译的去处；**本文件没有提供 `B`、`hB`
或这个增秩证明**。

这里的 `hr` 是矩阵 row rank，不是三个 ramified classes 在真实类群商中的
linear independence。m6/f4 报告的实际关系 `[r1]+[r2]+[r3]=0` 与这一区分相容：
incomplete presentation 中的 lifts 仍须单独核验。本接口不以该 GP 结果为证明依赖，
也不声称三条实际无关类存在。

### 3. `f=2` 与 `r^2*u` 的精确代数形式

- `mem_twoSpan_singleton_of_add_eq_zero`：`x+y=0` 时 `y` 已由 `{x}` 的
  `twoSpan` 覆盖；
- `mem_twoSpan_empty_of_two_nsmul_add_eq_zero`：`2 • r + u = 0` 时 `u`
  已属于 `twoSpan C ∅`，即在平方类意义下自动消失；
- `twoSpan_insert_eq_of_mem`：据此可删除冗余生成元。

这两条 parity 事实**不是**上述 ≤15 接口的隐藏额外假设。17 个旧基生成元的
`hkill` 和扩张同态满射已足够；三个不在旧因子基中的 residue-degree-two primes
也自动被其所在的局部化杀死。大素数的类向量/新增行仍是进一步降低到 12 的未闭合数据。

## 实际执行命令与收据

工作目录为 `.ultramath/smx441els/m5/`，Lean 为 4.33.1。执行了（且仅串行执行）
以下两个大量 import 的检查，没有并行大编译：

```bash
export LEAN_PATH="../../../.scratch/descent-export:../../../research/elkies28-rank/checks:$LEAN_PATH"
lean -o LocalizedClassInterface.olean LocalizedClassInterface.lean > build.log 2>&1
# exit code: 0, wall time about 2.9 s

export LEAN_PATH=".:../../../.scratch/descent-export:../../../research/elkies28-rank/checks:$LEAN_PATH"
lean ConsumerCheck.lean > consumer.log 2>&1
# exit code: 0, wall time about 2.1 s

rg -n '\b(sorry|admit|axiom|native_decide|opaque)\b' LocalizedClassInterface.lean
# no matches
```

`build.log` 中全部 10 个主声明，以及 `consumer.log` 重查的两个数值声明，
`#print axioms` 均严格为：

```
[propext, Classical.choice, Quot.sound]
```

没有 `sorryAx`、新增 axiom、`native_decide` 或 opaque shortcut。没有重跑 M4RI、
原 BigPrimeProbe、无界搜索或随机关系枚举。

最终 artifact hashes（SHA-256）：

```
18215ea71bf1739e1cee83d39589378b2984985993050ed30e670b7e7f036605  LocalizedClassInterface.lean
460135dbd818b9973824d8693c74b861ee7440b88d0ec0a7624a0aab2c8198bb  LocalizedClassInterface.olean
a68e23865b7f6e4f0063cc5489b62a221694e18cf23ae3ea0901177eddd333c1  build.log
c8bd4d768b30dd848a8a72bd157b0fb159ca6a01dc021b70bcfd555dd7b64f4a  ConsumerCheck.lean
7af2fe85289f9a74c1956745fea198c0121340552c4555fba4a1bea1f14891da  consumer.log
```

## 尚未闭合的条件（不能从本接口省略）

1. **真实对象导入**：尚未构造 K28 maximal-order 的具体 `f : Fin 92638 → Cl(O_K)`、
   `keep` 及逐列标签对应；本文件是一般 Dedekind/S-integer 接口。
2. **hgen**：完整旧因子基生成 ordinary `Cl/2Cl` 仍是外部输入，含既定的
   quadratic Dedekind GRH 生成性问题；本轮没有消解它。
3. **hkill**：需要由 17 个被删素理想确属相应 `S` 推出其 `extendedHom` image
   为零，并和真实 `keep` 对齐。
4. **hA/hempty**：149155 行必须是这些真实类的主理想关系，删列规则须逐行成立；
   本接口只证明其数学下推，不重验 GP/HNF identities。
5. **hr (15)**：`92606 ≤ rank` 仍是矩阵证书输入。本轮没有重算秩，也没有把旧
   M4RI 证据提升为完整 Lean kernel certificate。
6. **hr/hB (12)**：三个额外 presentation-level 行、它们在目标局部化类群中的
   真实关系及 `92609 ≤ rank B` 全都没有构造；故没有得到 `g_S≤12`。
7. **曲线桥**：candidate `16+g_S` 到实际 `NormRestrictedSelmer` 的 bridge 属于
   其他方向且仍未闭合；即使填上类群输入，本文件单独也不推出 Selmer/rank 上界。
8. `[Finite (ClassGroup (S.integer K))]` 是显式接口前提；在通常数域应用中由
   Mathlib 的有限类群实例提供，但本通用环定理没有隐瞒该要求。

因此本轮结果是 scoped、可复用的 sound interface 与精确的证书契约，而不是
`rank_elkies28` 或最终 28 上界。
