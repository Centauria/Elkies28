**PARTIAL：真实 signed `FullData.A` 的模 2 核、模 4 核和 two-primary 群已在 Lean 中核证；确定性 `2^20 ∣ Nat.card (V ⧸ R)` 已接入，外部全局 index 重放得到 `Nat.card (V ⧸ R) = 2^20`。Lean 中的数值全局 index、真实 ordinary 类数，以及只保留 `hrows/hpi` 的整数核连接器仍是 NOT YET。**

## 1. 实际对象与其证明

这里沿用仓库原有的

- `V = K28IntegralKernelObstruction.OrdinaryCoordinates = Fin 92638 → ℤ`；
- `R = K28IntegralKernelObstruction.fullMatrixRelations`，由全部 149155 行
  signed `FullData.A` 生成；
- `Presented = V ⧸ R`。

没有在另一端创建一个替代的 normalized 矩阵或 ordinary 类群。实际源码是
[K28ActualModFourMath.lean](../../../../proof/K28ActualModFourMath.lean)、
[K28ActualArithmetic.lean](../../../../proof/K28ActualArithmetic.lean) 和
[K28ActualOddPrimary.lean](../../../../proof/K28ActualOddPrimary.lean)。

实际聚合输入是 `Elkies28.K28ParityData.literal_kernel`、
`literal_rank`、`literal_ker` 和 `Elkies28.K28FourData.literal_product`，
见 [K28ParityCertificate.lean](../../../../proof/K28ParityCertificate.lean) 与
[K28ModFourCertificate.lean](../../../../proof/K28ModFourCertificate.lean)。
后者为全部原始列与所要 double selectors 建立模 4 行组合等式；前者给实际
signed binary matrix 的精确右核表示、秩 `92618` 和所属 nullity 证书。

这些结果不是只看局部维度或抽查几行，而是所有原始生成行与保留列的实际
稀疏核验。通过 [K28ModFourConsequence.lean](../../../../proof/K28ModFourConsequence.lean)
的整数格–模 2、模 4 推导，它们给实际 ordinary 关系商的有限性和 2-primary
等式；不假设 ordinary 生成。

`K28ActualModFourMath` 公开了真实 `Presented` 的有限性、模子群包含关系，以及
two-primary 不变量。它的实际输出为：

```text
finite_literal : Finite Presented
literal_rational_rank : (FullData.A.map (Int.castRingHom ℚ)).rank = 92638
literal_right_kernel_eq_bot : LinearMap.ker FullData.A.mulVecLin = ⊥
literal_twoPrimary_equiv : primaryComponent Presented 2 ≃+ (Fin 20 → ZMod 2)
literal_twoPrimary_card : Nat.card (primaryComponent Presented 2) = 2 ^ 20
```

[K28ActualOddPrimary.lean:35](../../../../proof/K28ActualOddPrimary.lean#L35)
由此无条件接入：

```text
literal_two_pow_dvd_global_index : 2 ^ 20 ∣ Nat.card Presented
```

这排除了无穷的 `Nat.card Presented = 0` 情形，并且是整数关系商的实际
cardinality，而不是 `Class.card`、mod-2 行秩或 ordinary 生成。

还有两条显式附条件的推论：

```text
literal_presented_card_of_lt_two_pow_21 :
  Nat.card Presented < 2 ^ 21 → Nat.card Presented = 2 ^ 20

literal_presented_card_of_minor_bound :
  ∀ s r c {d}, det(selected s) ≠ 0 → cᵥ* selected s = d • A r →
    (∃ u v, u*d + ∑ j, v j*c j = 1) → 0 < d →
    |det(selected s)| < 2^21*|d| → Nat.card Presented = 2^20
```

第二条不隐藏其前提：选中行矩阵必须非奇异，原始行必须等于整数组合的
`d` 倍，需有 primitive Bézout 组合、`d > 0`，以及严格 bound
`|det(selected)| < 2^21 |d|`。见
[K28ActualOddPrimary.lean:48](../../../../proof/K28ActualOddPrimary.lean#L48)。

另有两个**明确以同一个实际全局基数为唯一额外算术输入**的新连接：

```text
literal_full_addEquiv_of_global_card :
  Nat.card Presented = 2 ^ 20 →
    Presented ≃+ (Fin 20 → ZMod 2)

literal_odd_primary_subsingleton_of_global_card :
  Nat.card Presented = 2 ^ 20 → ∀ p, p.Prime → Odd p →
    Subsingleton (AddCommGroup.primaryComponent Presented p)
```

它们把已有的有限性、二主部同构和 `K28OddPrimaryClosure` 合成，覆盖全部奇素数，不另加 mod-3、mod-5 抽查条件、类数条件或 ordinary generation 条件。这里 `hcard` 是普通显式证明前提，不是匿名的输入结构字段。

**没有为数值 `Nat.card Presented = 2^20` 自动填入上述前提。** 因而这两个
偏后的连接并不是无条件 global-index 定理；新 Lean 陈述不包含名为
`GlobalIndexDatum` 的结构，也没有把完整商结构或 actual class-number
结论放到 `Fact` 类型类字段里。

## 2. 外部全局 index 证书，和它与 Lean 的界限

[GlobalIndex/RESULT.md](../K28GlobalIndex/RESULT.md) 给出同一份 signed
`FullData.A` 的完整外部证书。独立 GMP row-order 比较及原始 Lean 矩阵导出
逐非零项匹配。有限、非奇异选中 minor 和原始行的 primitive extension，
配合严格 determinant bound，给出：

```text
rank_Q R = 92638
[V : R] = 1048576 = 2^20
Smith invariants = (Z / 2Z)^20
all odd-primary components = trivial
```

这里全局 index 和 Smith 结论**有完整外部验证**，没有仅凭 mod-2 行秩、
mod-3 rank、单个 mod-5 rank 或 `Nat.card = 0` 的约定推断。严格数值重放得到
`delta ≤ 5.70675613224678438e-08`、hex upper `1003ae < 2^21`，而不是只拿
近似 determinant 当作 index。

**尚需的 Lean 集成**是把确切的非奇异 minor、integer row tape、Bézout
primitive relation 和严格 bound 作为可重放输入交给上节第二条连接器，或
独立构造等价的认证上至 `Nat.card Presented < 2^21`。不能把外部打印的
`index=1048576` 称为一个 Lean 中的无条件 `k28_presented_card`。

## 3. 实际重放

Python-only、标准库启动器为 [replay.py](replay.py)。默认四个 worker（在逻辑核较少的机器上自动压低），每个
Lean leaf `-j1`；`K28_LEAN_JOBS` 上限为 4，并至少保留一个逻辑核。
从仓库根目录执行 `python -B research/elkies28-rank/checks/K28LiteralTwoPrimary/replay.py NEW_SCRATCH_OUTPUT`，其中目标必须是 `.scratch/` 下的新目录。
它是由原始 Bash 运行移植的 Python 驱动，只调用指定的 Lean/ Lake 环境；
不调用已删除的 shell 入口。它重编译实际证书输入、
`K28ActualOddPrimary`、`K28ActualArithmetic` 和 `K28OddPrimaryFiniteIndex`，
以 `LITERAL_TWO_PRIMARY_KERNEL_REPLAY_OK`、各 `RC=0` 和相应 `.olean` 为成功条件。
当前不写逐文件源码 SHA-256，源码身份由本分支 Git 提交锁定。没有
`native_decide`、`sorry`、`admit`、`opaque`、`unsafe`、`implemented_by`、
自定义公理或隐藏的目标 data 字段。旧的 shell wrapper 已完成旧任务后删除。

原初 fresh replay 使用 `K28_LEAN_JOBS=4`，每个独立 leaf
`lean -j1 -M14000 -s65536`、`LEAN_NUM_THREADS=1`。它在自己的输出目录下创建
`build`、`src` 和 `receipts`，不覆盖 `.lake` 或其它工作流。Lean 为
`4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。

收据位于未提交目录
`.scratch/k28-odd-primary-index/literal-fresh-20261211-021215-611/`；
`src` 是该次运行复制（不是污染 source-tree）的 proof 树，`build` 是其
Lean object 根。它不是使用彼时尚不存在的产物来宣告成功。

- 运行 2026-12-11 约 02:12–04:21 UTC，终态
  `LITERAL_TWO_PRIMARY_KERNEL_REPLAY_OK`，退出码 **0**。
- 主核验器检查 **539 个模块**的每一条 RC receipt 和 `.olean` 均有相符退出码/文件：
  369 个 `K28FourData`、160 个 `K28ParityData`、10 个根/helper 阶段。
- 其中 31 个实际 `#print axioms` 输出均只含
  `{propext, Classical.choice, Quot.sound}`；`K28ActualModFourMath` 的六个
  声明均各有原始 axiom print 和 `assert_axioms_only` 检查。
- 不再有正在读取旧 `replay.sh` 的解释器。新的启动器是 Python，而不是要求
  Git Bash、WSL、Conda 或 Python 第三方库。

运行完毕后，在新建目录
`.scratch/k28-odd-primary-index/endpoint-20261211-045219-300/` 再次使用
**上面 fresh 的 `build` 路径，不是主仓库潜在旧 cache** 编译新
`K28ActualOddPrimary.lean`。最初四个新 theorem 的 `#print sig` 位于 `odd.txt`；
全部四个 `#print axioms` 与 `assert_axioms_only` 输出均符合上面的三axiom白名单。

随后同源补编上述两个完整呈现/全奇主部连接器，实际命令使用同一个已核验
`literal-fresh-20261211-021215-611/build` 作为 cache boundary、当前源码作为被编译输入，
`lean --root=proof -j1 -s65536 -M6000`。收据为未提交的
`.scratch/k28-odd-primary-index/odd-presentation-20261211-123932-145/receipt.txt`，
实际 UTC `2026-12-11T12:39:34.5239929Z–12:39:50.0831571Z`，退出码 **0**；
两个新增声明的原始 `#print sig`、`#print axioms` 和 `assert_axioms_only`
均通过且只含上面三种 axiom。此前几次路径/命名空间和 tactic 错误保留在相邻私有目录，
没有当作成功收据。此次没有启动所有消费者的 Lake 闭包重编译。

消费者 `K28ActualArithmetic.actual_kernel_eq_of_rows_and_surjective` 保持原有的
`hrows`（所有原始 ordinary 行之 image 为零）、`hpi`（`ordinaryPi` surjective），
以及一个明确前提：`Nat.card Presented = Nat.card OrdinaryClassGroup28`。
这里没有把该 cardinality equality 称为已经证明，也没有宣称
integer-kernel exactness 已经闭合。
另 [K28LiteralCardConnector.lean](../../../../proof/K28LiteralCardConnector.lean)
把将来的精确呈现商基数与独立真实类数整齐组合后交给原有 real-object
criterion；它显式带 `hpresented` 和 `hclass`，**不是只带 hrows/hpi 的最终连接器**。
consumer 在 pinned imports 辅助、fresh certificate 优先的独立 build 中退出码 **0**。

## 4. 独立的全局 index 重放

同一 Python 3.12.14 的完整 matrix replay：

```text
python -B research/elkies28-rank/checks/K28GlobalIndex/replay.py INPUTS OUTPUT
```

本次使用 private 新目录
`.scratch/k28-odd-primary-index/python312-index-20261211-044925-156/`；外部
候选是来自 `v2minor.ids`, `v2minor.pivots`, `inact64.ops`,
`dixon-extra4-full.cert` 的原始 inputs。实际执行记录
2026-12-11T04:49:25.1587716Z–04:54:14.5553647Z，退出码 **0**。

关键边界数据：

```text
SIGNED_SPARSE_MATCH rows=149155 cols=92638 nnz=2848019
MOD2_PROJECTED_INJECTIVE residual_rank=9200 exact_nullity=20
replayed_units_only pivots=76892 core=15746×15746 nnz=11987260
DET_TRANSFORM_NONSINGULAR
STRICT_BOUND_CERTIFIED
EXTERNAL_MATRIX_CERTIFICATE rank_Q=92638 finite=true index=1048576
EXTERNAL_PRESENTATION invariant_factors=2^20 elementary=true odd_primary=trivial
```

代表性输入/中间文件 SHA-256：

```text
A = 64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45
drop.frame = d7b269695181fca7c8b176d13ca5d6398fffc4ec262721e190a21f13289eab2d
core.sparse = c323e2fa885417edcf03fa28d5e97fd76e6be83f8168daa9754bb7b7ae464910
primitive tape = 83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2
minor ids = 455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f
minor pivots = c351f6b66acbdf2e7d815cbae18549502bb0eb082dae93cc74f8aacb3ba544ff
sparse operations = 3e74455a4149990d3ee4c5dcfb6d32f9e6f3d93c42ad251caa8d3cf5f56a8236
```

外部算术还用到 native clang 23.1.7、GMP 6.3、Julia 1.13.4/OpenBLAS 0.3.30 ILP64。
整数行关系与消元保持精确整数意义；BLAS 用于候选 canonical frame 运算，
其后计算带方向、舍入和残差上界的严格 enclosure。近似数值没有在脱离区间
证书的情况下冒充 determinant 的精确值，也没有作为 Lean 数值命题的输入。

该次 Julia 自报的所测 `RSS_MIB=8398`，进程退出时外部采样
`DIRECT_CHILD_RSS_KIB=9000`；这不是声称采集到了所有瞬时峰值的统一 machine
maximum。sparse-unit 进程约为 536700 KiB。运行时使用四线程 BLAS；大量
原始 Lean leaf compilation 不是此 Python matrix replay 的一部分。

## 5. 尚未删除的缺口

- **真实 `NumberField.classNumber K28Cubic.K = n` 尚未求得。** 既有
  `four_dvd_classNumber : 4 ∣ ...` 是整除性，不是上界、有限枚举或类数定值。
  外部两个原始单位组合和 log-covolume 不自动提供完整单位基、saturation 或
  true regulator，也不填补 ordinary generation。不能把 subgroup covolume
  错写成 true regulator。
- **本组件没有构造 Lean 中无条件的完整 global-index/Smith certificate。**
  这个数值上界仍等待把外部证书变成可核证的证明输入。
- **终端 integer-kernel 等式仍缺真实类数/cardinality equality，以及原有
  `hrows`、全部 ordinary generation 的 `hpi`。** 本任务没有补完这两个
  独立红节点，也没有把条件连接器改名为无条件 exactness。
- 外部 reports/候选生成尝试中出现的失败不替换上面的成功收据；特别旧
  `α/dn` 归一化、数值单位秩/单位指数和 GRH/BNF 调用不是类数证明。

因此这里**没有**将 `docs/PROOF_FLOW.mmd`、`docs/PROOF_FLOW.md`、
`docs/PROOF_PATH.md` 的总体红色节点改绿，也没有把本组件称为
`rank_elkies28` 已证。