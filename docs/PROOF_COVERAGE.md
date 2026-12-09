# Elkies28：当前证明路径与形式化覆盖快照

**项目文档索引**：这是完成 root `K28Arithmetic.Audit` 之前的覆盖快照。
当时的分支名、HEAD 和“尚未通过”描述保留供追溯；当前项目状态只以
[PROOF_FLOW.md](PROOF_FLOW.md) 为准。

## 1. 分支与当前状态

- 分支：`local/elkies28-arithmetic`；没有切换到其他分支或工作区。
- 核对时 HEAD：`ffa468ca04c09be7d1beb929afa9b0e9d1e20208`，包含已验收的
  `Characters`（前一提交）与 `PrimeError` 修复。
- 工作树中有经过独立验收、尚未提交的 `proof/LowerBoundLocal.lean` 行列式候选。
  其 SHA-256 为 `0116db8f8385b2b371916dd9d160b5a45ee3179f13c5767071a7981aa52e74bd`。
- 无关既存日志 `research/elkies28-rank/checks/K28ScalarRelations/logs/K28ScalarAllIntervals.log`
  仍保留未提交，未混入证明修复。
- 原始目标 `rank_elkies28` **尚未证明**；`K28Arithmetic.Audit` **尚未通过**。

配套 Mermaid 源文件：[PROOF_FLOW-BEFORE-INTEGRATION.mmd](PROOF_FLOW-BEFORE-INTEGRATION.mmd)。
既有总体说明：[PROOF_PATH.md](PROOF_PATH.md)，逐批工程验证记录为 `ARITHMETIC_BATCH01.md` 起。

## 2. 本表四种状态的含义

1. **已证明/已核验**：已有 Lean 形式化证明和实际编译证据；某些结果还逐条检查了公理。
2. **条件归约**：证明体通过，但数学家真正需要的输入仍是显式前提或显式缺口。
3. **未供给**：没有所需的无条件证明、实际证书或实际算术实例，不是“这个名字没有定义”。
4. **工程未闭合**：源文件已迁入，但当前 import/elaboration 链未能通达所要求的统一审计。

“有定义”“有完整数据对象”“有统一审计通过”是不同事实，不能互相替代。

## 3. 已形式化的内容及其真实范围

| 内容 | 已有形式化/验证结果 | 没有因此得到什么 |
|---|---|---|
| 历史独立下界 | `28 ≤ Module.finrank ℤ E.Point`；保留 main 中没有采用上游带 `sorry` 的下界代替 | 不给上界，也不推出精确秩 |
| 三个大分歧类 | 两个真实局部 Kummer / 类特征泛函求值给出独立下界，与已证上界合成 `Elkies28.K28Final.dimW_eq_two` | 只是相关局部空间的维数为 $2$；不是普通生成或 rank 28 |
| 实际素族与数据对象 | 已构造普通最大阶保留素族 `ordinaryPrime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K)`、真实 `classGroupMk` 与 `ordinaryPi`；有原始列、保留列、删除的零列及原始根的语义和证书 | 定义了完整映射并证明坐标语义，不等于证明它是类群满射，也不自动给出全部行关系 |
| Scalar 行 | `Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows`：全部 $i \ge 133640$ 的 **15,515** 条实际 scalar 行关系 | 其余 **133,640** 条 non-scalar 行不在该结论中 |
| 右 $\mathbb F_2$ 矩阵核 | `Elkies28.K28TwoLocal.ker_eq_Nrange`，实际 `A * retainedN = 2 • ANHalf`，CSR parity、保留列和 $20\times20$ minor 数据 | 不是整数核精确性、完整 integral Smith 分解或二局部饱和 |
| 局部赋值证书 | 已验证 norm-factorization、`RootCert`/`Datum` 到最大阶素理想的识别；零基第 16 行、保留第 19 列的一个实际证书和单项值 | 不是整个第 16 行，更不是全部 non-scalar 行 |
| 一般生成工具 | 一般 Minkowski 生成结论，以及 K28 中相应 prime-norm/degree-one 闭包工具；不使用 GRH | *不*证明当前所需 `Fin 92638` 保留素族或较小保留素族的真实 generation 条件 |
| 有限指数/饱和数学工具 | 增广秩公式、二秩与类数的条件结论、有限饱和接口及相应反模型 | 所要求的实际 residual rank、完整行/生成/整数核/index 前提没有凭空提供 |
| 解析类数工具 | K28 的判别式、扭转阶、Dedekind residue 与 `classNumber * 4 * regulator` / ordinary-class-cardinal 的桥 | 所需残数区间尚未给出，故真实 ordinary class number 尚未确定 |
| 上界归约 | `Elkies28.E28Norm.rank_elkies28_le_normRestricted`；以及 `rank_elkies28_eq_28_of_dim_le_28` 的条件归约 | `dimNormSel ≤ 28` 本身仍是缺的条件 |
| KSW/Brumer–Kramer 簿记 | `OMA.Gap.KSWUpperData.rank_le` / `rank_eq` 在三个实际算术字段下形式化 | `descent_le`、`selmer_le_class_add_eight`、`class_le_twenty` 的实际无条件实例尚未实例化 |
| BDF 的有界负结果 | 实际 K28 上，特定范围内 $1<T\le2^{34}$ 有 $S(T)<D(K28)$ | 不是 BDF 的反例，不是普通素理想不能生成的证明，不覆盖其它截断或方法 |

除上述局部算术内容外，`Characters`、`PrimeError` 及前几批迁移兼容修复也已完成声明、消费者和部分审计的实际编译；这些属于让既有 Lean 源码在同一 pinned 环境中工作的工程结果，不能算作原目标新增的无条件算术证明。

## 4. 仍未形式化的关键输入

| 缺口 | 实际需要供给的内容 |
|---|---|
| **剩余 non-scalar 行** | **133,640** 条实际 `ordinaryPi (FullData.A i) = 0` 关系，或其等价且合法的完整证明 |
| **普通生成** | `ordinaryPi` 的真实整数满射，及路线所要求的保留素族生成；不能由 scalar 行或 Minkowski 的一般定理替代 |
| **二局部饱和** | `twoSpan (range ordinaryClass) = ⊤`、实际 mod-2 核包含，及每个 `2e_j` 在整数关系 row span 内的提升 |
| **整数核精确性** | 实际 `R = ker ordinaryPi`；包括把右 $\mathbb F_2$ 核信息提升为真实整数信息所需的额外证书，而非猜测 Smith 结构 |
| **奇部和类数** | 实际 ordinary class number、完整 odd-primary presentation 和全局 index certificate；排除因子 3 并未排除因子 5 |
| **最终下降接线** | 把 $g_{S0}=15$、`dim W=2`、相关素/Selmer 数据接成最终所需的 $g_S=13$ 及真实上界输入 |
| **数值方向闭合** | `dimNormSel ≤ 28` 这条当前归约真正缺少的数值条件，以及对应对象之间的真实兼容关系 |
| **KSW 数据实例** | 真实 Selmer、真实 cubic field 上的 `descent_le`、`selmer_le_class_add_eight`、`class_le_twenty`；条件 `KSWUpperData.rank_eq` 不是无条件 rank 定理 |
| **最终目标** | `rank_elkies28` 及最终提交接口所要求的原始目标适配；目前只有下界、局部结果和条件上界 |

因此，不能用“已有 Lean 接口”这一说法把上述输入标为已形式化。

## 5. 当前迁移工程状态

### 已修并提交

- `dec1f5c`：`PadicHodge/Characters`；根目标和六个标准公理报告通过。
- `ffa468c`：`New/Reduction/Zeros/PrimeError`；独立八个目标重放、26 条公理报告、根 Lake 29,761 jobs 与 12 条审计均通过。
- 两次修订后的 9,149 个非 main provider 来源/目标哈希检查全部通过。哈希一致不代表这些文件均已编译。

### 已验收并完成选定根构建验证

`LowerBoundLocal` 的行列式去重方案已经独立重放；三个直接消费者、六层消费者链与八条公理报告通过。随后根 `K28Audit.All` 与选定迁移消费者也已实际返回 RC0。它把公开 `Matrix.det_blockDiagonal'` 统一为迁入模块中的定理，但：

- `o/R/m` 隐参及宇宙顺序替代了旧的 `ι/η/R` 顺序；
- 旧具名参数调用不再兼容；
- 迁入定理的 `@[simp]` 变得可见；
- 两个方向的数学陈述交叉可证，实际仓库 rewrite 消费者通过，但**不是旧公开 API 的完全保持**。

另一方向的模块重导出方案未能同时满足 `LowerBoundLocal` 为非 `module` 和真实 `CoordinateVectorSeparation` 为 `module` 的约束。两种错误已独立重放，两个失败补丁均未采用。

### 仍未闭合

根目录构建 `K28Audit.All` 与选定迁移消费者已实际返回 **RC 0**，共 19,219 jobs，耗时 7,424.80 秒。末尾 34 个主审计声明仍仅使用 `propext`、`Classical.choice`、`Quot.sound`。这是对该行列式候选的验证，不是完整 `K28Arithmetic.Audit` 或 rank 证明。

私有 `K28Arithmetic` 重放已越过行列式碰撞，随后遇到：

```text
environment already contains 'FractionalIdeal.toPrincipalIdeal_eq_one_iff'
from LowerBoundLocal
```

它还来自迁入的 `TauCeti.RingTheory.FractionalIdeal.Operations`。因此：

- 行列式碰撞已有一项有界修复，但**完整迁移没有通过**；
- `K28Arithmetic.Audit` 尚未完成其目标检查和公理审计；
- 构建工程上的待办和非 scalar、生成、核精确性、实际类数这些数学缺口是**两批不同的问题**。


## 6. 后续核验更新：Batch 13

`FractionalIdeal.toPrincipalIdeal_eq_one_iff` 已由独立 coordinator 重放和选定根构建验证。新 target 删去旧声明末尾的显式 `[IsDomain R]` 前提；这是旧上下文数学结论的泛化，但完全显式 API 调用并不保持相同参数个数。不能写成“公开 API 完全不变”。

实际 root 结果为 `K28Audit.All` 及所选迁移目标 **RC0、19,221 jobs**，主审计 34 条报告仍仅含标准三公理。早期 launcher timeout 的记录已另行披露，成功续跑为 189.08 秒，投入 fresh 与 cached artifacts 已经分开。

下一步处理 `ClassGroup.mk_eq_one_iff_exists` 和 `ClassGroup.mk_toPrincipalIdeal` 这一对重复声明，而不是只修复其中一个。`K28Arithmetic.Audit` 尚未闭合，即使得到了这两个有界兼容性修复，原 rank 目标和 non-scalar 行、ordinary generation、整数核与最终类数/下降数据仍未完成。


## 7. 后续核验更新：Batch 14

`ClassGroup.mk_eq_one_iff_exists`、`ClassGroup.mk_toPrincipalIdeal` 以及编译器随后实际要求的 `HeightOneSpectrum.classGroupMk` 已通过同步去重进入独立重放。只处理前两个的候选被明确判为 NOT_PASSED，未纳入根源码。

coordinator 复核了全部 50 个重放目标的 44 个预期成功及 6 个预期失败，以及 68 条标准公理报告。额外定义的类型、定义体和 `rfl` 透明性均经过独立验证。三个直接 LowerBoundLocal 消费者、更长的下游链、UniversalPrincipalRelations 和 RankBridge 均通过，private `K28Audit.All` 也通过。

实际根选定目标构建返回 RC0（20,533 jobs，44.20 秒，含已有 cache）。这不是重复宣称一个全 Main fresh 重编译。ClassGroup 对外 argument order 与先前 root 不一样，故仍披露 API 差异；classGroupMk 本身则通过同体、同类型和透明性审计。

下一项是 `HeightOneSpectrum.comapOfNeBot`；K28Arithmetic.Audit 和原 rank 目标仍未完成。维护中的 `smxfcuvit` 还增加了真实依赖闭包层面的重复声明普查，避免把一大类交叉声明逐个拆成孤立进度点。


## 8. 全局迁移快照：DedekindDomain.Ideal.Basic 三声明修复

三声明（comapOfNeBot、comapOfNeBot_asIdeal、eq_maximalIdeal）组成了该次迁移必须一起处理的接口边界。这两类 Ideal.Basic 命名空间下的真实素理想和吸收投影可继续提供原 raw/scaled 的基础对象；并非任意名字相似的新定义都能忽略。

privately coordinated replay 中，K28Arithmetic、K28Audit.All、K28Arithmetic/Audit 全部通过，55 个预期成功、两个预期负测试、95 个真实新对象的产出与 221 条标准公理报告都被独立检查。这样已形成足够稳定的源码/文档候选供 main 集成准备使用。
迁移投影参数更少、`simp` 仍存在，但不会保留原 LBL 推导的 defeq/backward_defeq 属性，合入前应通知下游开发人员。

同样地，主流目标 `Elkies28.K28Final.dimW = 2` 和三处大分歧类支撑不是新的 rank theorem；原 rank goal，以及所有 133,640 non-scalar relations 的取证、generation、integral kernel 与最终类数还没有完成。实际 root Audit 状态必须区分于以上私有构建结果。
