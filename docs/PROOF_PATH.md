# Elkies28：当前证明路径、已形式化内容与缺口

**分支**：`local/elkies28-arithmetic`
**HEAD**：`e4ab38ddebd9db6d9b23c5230f768492d307f0eb`
**状态**：原始目标仍未解决，不能把这张图当作一条已经完成的证明。

本文区分：
- `main`：迁入 main 基线时已有的证明，不是本分支新证明的 rank 定理；
- `已验证`：已有实际 Lean 编译/独立重放和标准三公理报告的局部结果；
- `条件`：证明体通过，但仍有未满足的数学前提；
- `未闭合`：目标式算术结论尚未建立；
- `工程未结`：源码已迁入，但尚未完成所需 Lean 验证。

箭头表示依赖方向或尚需搭建的联系，**不是表示下游结论已经随上游证明完成而自动成立**。

## 1. 目标与总体还原

```mermaid
flowchart TB
  LOWER["历史独立下界：28 ≤ finrank_Z(Point)"]:::base
  UPPER["证明 finrank_Z(Point) ≤ 28"]:::conditional
  GOAL["rank_elkies28：finrank_Z(Point) = 28"]:::todo

  LOWER --> GOAL
  UPPER --> GOAL

  GS["真正证明 g_S ≤ 13；结合已有下界得到 g_S = 13"]:::todo
  WIRE["完成普通类群 / S-类群 / Selmer 数据到最后下降条件的接线"]:::todo
  GS --> UPPER
  WIRE --> GS

  MAINW["main 已有 dim W = 2：三个实际大分歧素理想类所张成的空间"]:::base
  MAINW -->|只是一项输入，不能单独推出最终上界| WIRE

  EXACT["普通类群的精确呈现、生成与完整 index / odd-primary 数据"]:::todo
  EXACT --> WIRE

  ROWS["全部149155行：ordinaryPi(FullData.A i) = 0"]:::todo
  GEN["ordinaryPi 的整数满射（ordinary generation）"]:::todo
  TWO["二局部饱和关系，包括 2e_j 在整数关系 row span 内"]:::todo
  INT["R = ker ordinaryPi：整数核精确性"]:::todo
  ODD["完整 odd-primary / class-cardinality / index 证明"]:::todo

  ROWS --> INT
  GEN --> INT
  TWO --> INT
  ODD --> INT
  INT --> EXACT

  SCALAR["已验证15515条 scalar CSR 行"]:::done
  SCALAR --> ROWS
  NONSCALAR["仍缺133640条 non-scalar 行"]:::todo
  NONSCALAR --> ROWS
  VAL["已编译 valuation atoms：认证素理想上的局部赋值公式及一个实际元素"]:::done
  VAL --> NONSCALAR

  FK["已验证右F2右核基与 A*N = 2H；但不是整数核或Smith结论"]:::done
  FK --> TWO
  AUG["已验证通用增广秩公式；实际 residual rank 与 Smith 推导仍缺"]:::conditional
  AUG --> TWO
  FIN["已编译有限指数/基数的条件结论；前提未供给"]:::conditional
  FIN --> ODD

  MIN["已验证一般 Minkowski 生成结果；不覆盖所需 Fin92638 保留素族的生成"]:::conditional
  MIN --> GEN

  BDF["已验证特定小截断不可用：1<T≤2^34 时 S(T)<D(K28)"]:::done
  BDF -.不是普通生成或rank的反证.-> GEN

  classDef base fill:#dbeafe,stroke:#1d4ed8,color:#172554;
  classDef done fill:#dcfce7,stroke:#15803d,color:#14532d;
  classDef conditional fill:#fef3c7,stroke:#b45309,color:#78350f;
  classDef todo fill:#fee2e2,stroke:#b91c1c,color:#7f1d1d;
```

这里的 `g_S` 是最后下降/class-group 分析中需要控制的量，而不是已经由 `dim W = 2` 决定的对象。所需的精确关系是普通生成、整数核精确性、奇部/index 数据与最终 Selmer 接线的组合；不能用矩阵核等式或一个条件接口代替。

## 2. 已有实际 Lean 证据的组件

### 2.1 main 基线中已有的完整局部证明

**`dim W = 2`**，见 [K28FinalDimTwo.lean](../proof/K28FinalDimTwo.lean) 与 [K28Audit/Independence.lean](../proof/K28Audit/Independence.lean)。

1. 构造两个真实类特征/局部 Kummer 泛函；
2. 对三个实际大分歧素理想对应的类求值，得到 `(110)` 与 `(101)`；
3. 两个泛函的合成映射满射，得到 `2 ≤ finrank W`；
4. 结合已有的 `finrank_largeRamifiedW_le_two`，得到严格等式。

实际构建：
- `K28Audit.All`：`MAIN_BASELINE_RC=0`，`Build completed successfully (19211 jobs)`；
- 解析出 2,297 条公理报告，包括 34 条最终审计报告；
- 范围为 `propext`、`Classical.choice`、`Quot.sound`。

**它是 main 迁入的一项支撑成果，不是本分支证明的 rank 28，也不证明精确类群呈现或普通生成。**

### 2.2 历史下界与点无关性

- 28 个公开点的 `F₂` 无关证书给出 `F₂` 中 rank 28 的 28×29 矩阵；
- `LowerBoundLocal` 的 Lean 记录给出 `28 ≤ finrank ℤ elkies28.Point`，原始记录的标准三公理也通过了检查；
- 没有采用 Formal Conjectures 上游带 `sorry` 的下界声明作为证明前提。

参考：[历史 proof.md](../research/elkies28-rank/proof.md) 和 [LowerBoundLocal.lean](../research/elkies28-rank/checks/LowerBoundLocal.lean)。

这建立了 rank 的下界，**不把精确等式变成已证结论**。

### 2.3 Scalar 与矩阵组件

已全部形式化的 15,515 条 scalar CSR 行：
```lean
Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
```
其范围是 `i ≥ 133640` 时的 `ordinaryPi (FullData.A i) = 0`。这只是全部 149,155 行的一部分，剩余 133,640 行没有完成。

右 `F₂` 核组件：
```lean
Elkies28.K28TwoLocal.ker_eq_Nrange :
  LinearMap.ker Amod.mulVecLin = LinearMap.range Nmod.mulVecLin
```
以及实际矩阵的 `A * retainedN = 2 • ANHalf`、CSR parity、保留列和 `20×20` F₂ minor 数据。

已有独立核心重编译与 12 条标准公理报告。**完整 539 模块 fresh replay 没有完成**；目前两个时段合计只有 58 个成功模块，不能宣称“539 已重放”。

另外已有一些普通的 transport、Selmer/descent、unit 和正规化条件接口；这些接口不等价于它们所要求的普通行关系、生成、类群 index 或 rank 输入已经获得。

### 2.4 新增验收的三个 bounded directions

#### M1：增广秩接口和反模型

形式化内容：
- `(rank [A | H]) = rank A + finrank(residualKernel A H)` 及其残差基/增广基定理；
- 字面 `FullData.A` 上、显式保留 `hres` 与 `hrank` 的特例；
- 一个反模型：即使具有指定 F₂ 右核、`A*N=2H`、奇 `1×1` minor 和 `det=-12`，商中仍有四阶元。

验证：三个模块独立重放均 RC0，11 条公理报告全部标准三公理。

**没有供给实际 K28 的残余维数，没有把 M4RI/PLUQ 证据变成 Lean 定理，也没有完成 Smith/cokernel 推导。**源文件仍在 `.ultramath/smxdac9lu/m1/`，尚未迁入根 `proof/`。

#### M2：赋值原子与实际单项证书

见 [K28ValuationAtoms.lean](../proof/K28ValuationAtoms.lean) 和 [K28Row16ValuationAtom.lean](../proof/K28Row16ValuationAtom.lean)。

形式化内容：
- 在给定 `RootCert` 或 `Datum`、`p ∤ b` 和相应根同余的条件下，raw/scaled valuation 等于 integral scaled norm 的 p-adic factorization；
- `primeOfCert_certOfDatum` 给出两种包装下实际最大阶素理想的识别；
- raw 侧实际使用 `count_c1Unit_primeOfCert`，不是默认 raw 与 scaled 无修正地相等；
- 零基第 16 行、保留第 19 列的 `41 r21` 证书，以及 `FullData.A ⟨16⟩ ⟨19⟩ = 1`。

验证：目标在新的 Lake 工程中实际编译，121 秒和 118 秒；聚焦单目标 replay RC0，十个目标声明的标准公理报告合规。这一 replay 使用了相同源码的已编译缓存，不冒充第二次全新编译。

**它只是局部公式及一个元素，不是整个第 16 行，也不是整批非 scalar 行。**

#### M3：有限指数/基数的条件结论

见 [K28OddPrimaryFiniteIndex.lean](../proof/K28OddPrimaryFiniteIndex.lean)。

形式化内容：
- 有限加性交换群若 `twoRank = 20` 且 `Nat.card < 2^22`，则基数为 `2^20`、`2^21` 或 `3·2^20`；
- 排除因子 3 后只剩前两种；
- `hrows + hpi` 推出真实类群基数整除呈现商基数；
- 整数满射诱导模平方商满射；
- 在给定行关系、生成、下界 20 和解析不等式等前提下的类群/类数结论。

验证：`Build completed successfully (21951 jobs)`，原始 `RC=0`；八个目标声明都有展开签名及标准三公理报告。

**全部行关系、生成、秩下界、解析上界与 mod-3 前提仍是未供给的前提。排除 3 并不排除额外的因子 5，不证明完整 odd-primary saturation 或整数核精确性。**

### 2.5 有界的负结果

已形式化特定 BDF Corollary 5.2 小截断的不可用性：在指定范围 `1<T≤2^34` 内，`S(T)<D(K28)`。

它只说明这个小截断不足以用于所求界，**不是**：
- BDF 的反例；
- 一般 Theorem 5.1 的否定；
- 任意大截断的失败；
- 普通素理想不能生成的证明。

## 3. 条件成立但前提未补齐的内容

| 条件性材料 | 仍需供给的实际输入 |
|---|---|
| `K28FiniteIndexSaturation` 等有限指数/饱和接口 | 全部实际 `ordinaryPi` 行关系、kernel vector mod-2 reduction 在 raw row span 内、每个 `2e_j` 在整数关系 row span 内 |
| 增广残差秩接口 | Lean  replay 的 residual witnesses、实际 `rank = 92618`、正式 Smith/cokernel 推导 |
| M3 的 mod-2 rank 恰好 20 和类数情形 | 全行关系、对应的整数或模平方生成、真实下界 `20 ≤ twoRank C`、实际解析类数界 |
| `classCard ∣ presentedCard` | 全部行关系及 `ordinaryPi` 的整数满射 |
| 排除因子 3 后的二分情形 | 呈现商（或真实类群）的 `¬3 ∣ card`，并另需排除全部其它奇素指数/完整 index 证明 |
| 一般 Minkowski 生成 | 所需保留素族 `Fin 92638` 或相应更小素族的 generation、后续整数核数据 |
| KSW/BK/descent 的最终归约 | 无条件实际算术输入，而不是额外 GRH 假设或尚未满足的接口前提 |

“条件性代码编译通过”不得等同于原始输入已经被构造或证明。

## 4. 目前尚未形式化或尚未验证完成的关键结论

1. 剩余 **133,640 条 non-scalar 行关系**；
2. `ordinaryPi` 的真实整数满射，及所需小素族生成；
3. `twoSpan (range ordinaryClass) = ⊤` 及其后的二局部饱和关系；
4. 整数关系与核的精确等式 `R = ker ordinaryPi`；
5. 实际 ordinary class number 的确定值、完整 odd-primary presentation 和全局 index certificate；
6. 把 `g_{S0}=15`、`dim W=2` 及相关素/Selmer 数据接成最终的 `g_S=13`；
7. `rank_elkies28` 本身及允许提交形式的目标适配。

因此，当前最强结论是：**存在一组经核验的局部定理和条件归约，而没有闭合最终无条件 upper bound。**

## 5. 工程状态不等于证明状态

- `proof/` 当前登记 9,632 个 Lean 源模块，9,149 个非 main provider 的来源和输出 SHA 已核验；这不是全部源码已通过 Lean 编译。
- `FullIdeleCohomology` 已在局部兼容设置下真实构建通过（8.4 秒），并已提交第一批。`Lib.PadicComparison.Descent.TestCategory` 也通过显式给出两处 tensor elaboration 的模块与映射完成修复；其公开声明未改、没有新增 freeness/flatness 等假设，并纳入第二批（详见[第二批兼容性验收](ARITHMETIC_BATCH02.md)）。第三批继续独立验证 `ExistenceTheorem` 与 `RayClassGroup`：前者显式处理加法、有限商和角色分离；后者保留 canonical 的有限 adele 商群交换性实例。13 个实际声明的公理报告均为标准三公理，详见[第三批兼容性验收](ARITHMETIC_BATCH03.md)。第四批已从原 `fun_prop` 超时改为显式逐项矩阵/标量/Cayley-transform 连续性证明，四条相关声明通过标准三公理检查，详见[第四批兼容性验收](ARITHMETIC_BATCH04.md)。第五批 `MinorBasis` 和 `ProjectiveSpace` 已用显式多项式类型/局部标量塔完成兼容修复，十条相关声明标准三公理检查通过，详见[第五批兼容性验收](ARITHMETIC_BATCH05.md)。第六批 `FittingIdealsAndLengths` 与 `HallAlgebra` 及三个直接 consumer 也已实际构建；`Free O φ.range` 在已有 DVR 条件内推导，相关三条公理报告与三个 public consumers 均合规，详见[第六批兼容性验收](ARITHMETIC_BATCH06.md)。第七批两个离散级数模块和三个真实根模块 consumer 也已最终 RC0；13 个签名与九条标准公理报告通过，详见[第七批兼容性验收](ARITHMETIC_BATCH07.md)。
- `K28Arithmetic.Audit` 尚未获得全目标 RC0。较早总装中出现 11 个失败 target 和 35 条 `error:` 行（包含级联）。
- `FinitePadicAuxiliaryField`（9.1 秒）及其下游 `Factorization`（5.4 秒）现已真实构建通过。原始数据子类型对象保留原返回类型，由已证明的存在性定理和 `Classical.choose` 提取，而不是错误地改成 `theorem`；没有把不同计算代表当作原 opaque 见证的同一份证明。九个相关签名与公理报告均为标准三公理。
- 最新输出 hash 收据已在[第一批兼容性验收](ARITHMETIC_BATCH01.md)更新，不代表尚未通过的所有依赖均已构建。
- `lakefile.toml` 没有遗留全局旧选项实验；局部选项只放在实际需要的迁移模块中。
- 第八批现已纳入六个迁移源码修复及其实际 consumer：`HolomorphicFamilies`/`GaloisCovers`、`GlobalFundamentalClass`/`GlobalClassFormation`/`K28QuadraticBackward`、`HighestVectorsAndFiltration`/`SquareIntegrability`、`ZeroTerm`/`ThetaInvariance`。这些是当前 Main 依赖下的 fresh private 编译，23 个要求声明的展开签名与标准三公理报告均已通过，详见[第八批兼容性验收](ARITHMETIC_BATCH08.md)。另外，`smxeb0f9h/d3/m3` 的六个未改源码 adelic 模块已由 root aggregate 真正构建，另由 coordinator 核对其源码/对象收据并完成 23 条标准公理报告；该验收不包括 `Characters`、完整总装或 rank。没有将任何未编译候选或条件接口当成算术主结论。
- 第九批 `smxes0ewr/m1/d2` 的 `KernelFixes` 已通过独立镜像重放和实际 root Lake 构建：KernelFixes 9.3 秒，唯一直接 importer `Grading` 10 秒，四条展开签名与五条标准三公理报告均通过，详见[第九批验收](ARITHMETIC_BATCH09.md)。该组件仅使用声明局部实例优先级以及原有证明步骤，不改变公开定理前提或结论，也未新增假设或外部结果。第十批 `smxes0ewr/m2/d1` 的 `Characters` 也已独立重放并在 root Lake 构建通过：Characters 12.0 秒，唯一直接 importer `AttachedRepresentations` 3.8 秒，六条展开签名及标准三公理报告均通过，详见[第十批验收](ARITHMETIC_BATCH10.md)。公开定理未改，也没有提高 heartbeat 限额；这些验收仍不等于全部迁移通过。
- 另有既有的 `K28ScalarAllIntervals.log` 修改，未纳入本次文档或后续 scoped 提交。

第八批源码字节与成功 private 候选已逐字节匹配；**真正的 root Lake 选中目标验证现已 RC0**（29,605 jobs，23 个要求的展开签名与标准三公理报告，详见[第八批收据](ARITHMETIC_BATCH08-ROOT-VALIDATION.json)）。较早完整 post-Batch08 `K28Arithmetic.Audit` 的 RC1 暴露出 `KernelFixes` 和 `Characters`；二者随后分别在第九、十批独立重放、验收并通过实际 root Lake 选中目标构建。第十一批已通过 `smxev7otx` 两个匹配的独立修复进入 `New.Reduction.Zeros.PrimeError`：coordinator fresh replay 的八个 target 与26条公理报告通过，实际 root Lake 的29,761 jobs 及12条展开签名与标准三公理报告也通过，详见[第十一批验收](ARITHMETIC_BATCH11.md)。这次中间 aggregate 失败之后，`smxewx8z8` 的行列式去重已通过定向重放与实际 root Lake 构建，详见[第十二批验收](ARITHMETIC_BATCH12.md)。其后新问题转为 `FractionalIdeal.toPrincipalIdeal_eq_one_iff` 的重复声明；完整 `K28Arithmetic.Audit` 仍未通过。原始 rank 目标保持不变，仍缺133,640条 non-scalar 行、ordinary generation/saturation、整数核精确性、实际类数和最后下降接线。


### 第十三批增量：FractionalIdeal 的参数化兼容修复经过验证

`smxf2qvy5` 的 `toPrincipalIdeal_eq_one_iff` 去重，已经通过 26 个成功目标、五个预期边界失败、36 个 fresh artifacts 及 12 条标准公理报告。迁移后的 target 不包含旧声明末尾的显式 `[IsDomain R]`：这泛化了旧上下文的同一数学结论，但不是 binder-identical 的旧 API。其他已比较的消费者公开 type 保持一致。

随后选定根构建与 `K28Audit.All` 已达到 RC0（19,221 jobs），主审计 34 条标准公理报告通过，详见[第十三批验收](ARITHMETIC_BATCH13.md)。先前运行器超时不计为 Lean 失败；保留部分 cache 后成功续跑 189.08 秒，也没有宣称这是一次完整 fresh 全库构建。

下一处实际冲突是 `ClassGroup.mk_eq_one_iff_exists` 和 `ClassGroup.mk_toPrincipalIdeal`，由 `smxf8ne75` 作为一组修复。完整 `K28Arithmetic.Audit` 仍未通过，所有关键行关系、生成、整数核、类数及最终 rank 缺口仍然开放。


### 第十四批增量：ClassGroup 及必要的 classGroupMk 同步去重

两个 ClassGroup 定理的去重补丁已先通过预期负测试，证明还会触及第三个实际重复定义 `HeightOneSpectrum.classGroupMk`。最终三组处理在同一方向一起完成；第三个定义与迁入版具有一致 type、body 及穿过原/新/候选环境的 `rfl` 透明性，不能省略也不能改成不同语义对象。

coordinator 的 50 项重放得到 44 个预期成功与 6 个预期边界失败，68 条报告全部只含标准三公理。选定真实根消费者构建也 RC0（20,533 jobs，44.20 秒，含已有 cache）。两个 ClassGroup 定理的 IsDomain 参数位置不同，仍不能称完整保持旧 API，更不能把此说成整段迁移完成。

其余当前阻塞是 `HeightOneSpectrum.comapOfNeBot`。`smxfcuvit` 正分别进行该具体冲突修复及实际剩余 import 闭包的重复声明普查；其余 133,640 non-scalar 行、generation、整数核、真实类数、最终 Selmer/descent 和 rank 缺口没有因此关闭。详见[第十四批验收](ARITHMETIC_BATCH14.md)。


### 第十五批增量：DedekindDomain.Ideal.Basic 及完整私有 Arithmetic/Audit

`smxfcuvit/m1/d2` 的完整私有重放已验收：同一 real import 闭包中发现三条真实重复声明，导入现有的 `TauCeti.RingTheory.DedekindDomain.Ideal.Basic` 且只删除它们即可完成协调修复。原来的 pair-only 补丁已因真正的第三个 `eq_maximalIdeal` 失败，没有被误算为进展。

独立的 50 余个 targets 得到 55 个预期成功和两个预期负测试，另有 95 个 fresh artifacts；全部 221 条公理报告仅含标准三公理。K28Arithmetic、K28Audit.All、K28Arithmetic/Audit 全部独立通过，八项 arithmetic assert_axioms_only 实际成立。投影较少实例前提而保持原 specialized 数学结论，`simp` 保持，但旧版自动的 `defeq/backward_defeq` 不再具有相同的 metadata。真正实现少量数据结构与共享主理想/类群语义并不等于最终无条件普通生成、整数核或者 rank。

Audit 始终带着全部行关系/满射的实际前提；`rank_ge_92618` 仅为已核验矩阵的秩界。继续需要 133,640 non-scalar rows、ordinary generation/saturation、
integral exact kernel、真实 ordinary class number 与最终 Selmer/descent。
实际 root 集成的最新状态另见[第十五批验证收据](ARITHMETIC_BATCH15-VERIFICATION.json)，不以私有成功冒充 root 全目标通过。


### Root K28Arithmetic.Audit 已完成的更新时间

`jmxfh42c4` 的真实 root `K28Arithmetic.Audit` 已返回 **RC 0**，构建任务 37,513 个，Arithmetic 专属断言实际为 8 项；连同 `K28Audit.All` 的 34 项审计与检查辅助命题均按范围通过。无论是右 F2 核、15,515 scalar 行还是 finite-index 接口，都不能替代全体 non-scalar 生成关系/ordinary integer surjection/true class number/integral kernel 的未供给输入。详细收据见[第十五批验证记录](ARITHMETIC_BATCH15-VERIFICATION.json)，其文字不以 K28Arithmetic 完整可编译冒充 rank 28 证明。
