# Elkies28：non-scalar 的 main 能力审计与 20 行 pilot 设计

> **后续状态更新（2026-12-09）：** 前 20 行真实 `FullData.A` 类群关系已经完成 Lean 核验，见 [NONSCALAR_PILOT.md](NONSCALAR_PILOT.md)。以下正文保留阶段 0 的历史审计和设计；其中的 “NOT YET”“未启动”及基线缺失描述不代表当前分支状态。

**阶段 0 结论：NOT YET — 基线没有目标矩阵 `FullData.A`，也没有其列顺序 `FullData.keep` 与对应的实际素理想列映射。** 真实普通类群、主分式理想及素理想分解接口存在；缺的是把它们同目标数据关联起来的入口。依照停止条件，本轮只完成源码审计及设计，未启动生成或 Lean 证明；`[0,133640)` 中 **0 行获本轮形式化验证**。

## 1. 基线和锁定版本

- 工作开始于 2026-12-09（Asia/Shanghai）。`git ls-remote --exit-code origin refs/heads/main` 对 `https://github.com/Centauria/Elkies28` 返回 `3e046f2836bf459078f7ceb032f24d5a20fd1b50`。该对象已在本地，且同原本的 `refs/remotes/origin/main`、`refs/heads/main` 和原工作区 `HEAD` 一致；无需更新任何既有 ref。
- 原工作区 `/mnt/sdc/Centauria/Elkies28`：`main`、upstream `origin/main`、`+0 -0`，无暂存、未暂存或未追踪文件；`git status --porcelain=v2 --ignored=matching` 无输出。当时 `git worktree list --porcelain` 只列出该工作区。
- 本地分支 `proof/non-scalar-main-pilot` 从此 SHA 创建。阶段 0 曾使用临时工作树；随后按用户更正在原目录 `/mnt/sdc/Centauria/Elkies28` 执行 `git switch`，迁回本文并移除临时工作树。`main` 的提交指针未变；未读取其他分支或历史材料、复用其构建产物、修改依赖、push 或开 PR。
- [lean-toolchain](<../lean-toolchain#L1>)：`leanprover/lean4:v4.36.0`。本机已有 elan；显式指定该 toolchain 后，`lean --version` 为 `Lean 4.36.0`，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`；`lake --version` 为 `5.0.0-src+611c117`。这两次仅查询版本，不是编译。
- [lake-manifest.json](<../lake-manifest.json#L1-L96>) 格式版本 `1.3.0`，`packagesDir = .lake/packages`；以下是解析后的 `rev`，不是 `inputRev` 分支名。[lakefile.toml](<../lakefile.toml#L1-L15>) 也固定同一 mathlib 提交。

| 依赖 | 锁定 Git 提交 |
| --- | --- |
| mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| plausible | `054b228ce0ac61d767c6e71ba73a24728f191b72` |
| LeanSearchClient | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` |
| importGraph | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` |
| proofwidgets | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` |
| aesop | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` |
| Qq | `ff055a2fcc835935e0ae607339b455a5f5896b4b` |
| batteries | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` |
| Cli | `50810f72af7618bee62fe9800dc26e806c188703` |

基线锁文件 SHA-256（命令输入路径相对于仓库根目录）：

```text
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
092dd8b788bf0f0b3bf750c9d2ecfbf0acfc821d536ff72ce07185a094870a3c  lake-manifest.json
016b2ea3435c2074447c9c7eb244b8b108f081499890aafd8c9946ecdfe9468d  lakefile.toml
```

## 2. 能力清单：存在什么，不存在什么

### 2.1 目标矩阵与 0-based 数据锚点：缺失

- 基线共 490 个追踪文件，其中 481 个 Lean 源；非 Lean 文件只有锁文件、Lake 配置、`.gitignore` 和 Markdown 文档。对基线树按路径与精确标识符搜索，未找到 `FullData`、`FullData.A`、`FullData.keep`、`ordinaryPi` 或可作为该目标的等价矩阵/完整数据源。没有可查取第 `i` 行的实际矩阵声明，没有该 `Fin` 列坐标的成员、顺序、原始列 ID 或删除列表。基线源码中也没有 `K28RawPrincipalRelations`、`K28UniversalPrincipalRelations`、`K28ValuationAtoms`、`K28OrdinaryPresentation`、`K28Arithmetic`、`K28ScalarAllIntervals`；未导入或查看其分支版本。
- [ClassRankMatrix.lean:304–333](<../proof/ClassRankMatrix.lean#L304-L333>) 中 `Elkies28.ClassRankMatrix.classRank_le_twenty_of_payload` 接受参数 `(f : Fin 92638 → Additive (ClassGroup (NumberField.RingOfIntegers Kk)))`、`(A : Matrix (Fin 149155) (Fin 92638) ℤ)`，以及 `(hA : ∀ i, ∑ j, A i j • f j = 0)`、`hgen`、`hk`。这些是参数和假设，并不是公开的具体 `A`、`f` 或 `hA`。专化到 K28 的 [FactorRingTransport.lean:129–144](<../proof/FactorRingTransport.lean#L129-L144>) 仍有这些参数。`149155` 和 `92638` 因此只定位到预期形状。
- [ClassRankMatrix.lean:30–43](<../proof/ClassRankMatrix.lean#L30-L43>) 把外部行校验记作缺口；其 `307` 个空列的描述不提供 `keep`。`sum_restrict_columns_of_empty` 也只在给定注入、被删列零值及全列关系的前提下成立（[ClassRankMatrix.lean:137–172](<../proof/ClassRankMatrix.lean#L137-L172>)）。
- [K28KummerWitnessData.lean:1–12](<../proof/K28KummerWitnessData.lean#L1-L12>) 留存的是两个 Kummer witness 的选中 `(a,n)`，历史 `RelationInput` 的 0-based 行号只是注释。例如历史标签 `3,12,18` 在 [chi110 首块](<../proof/K28KummerWitnessData.lean#L78-L83>)，`6,7,8,9,14,15,16` 在 [chi101 首块](<../proof/K28KummerWitnessData.lean#L41331-L41340>)。在这份 witness 源中没有其余 10 个 `[0,20)` 标签；即使有标签，也没有 Lean 定理说明其值等于目标矩阵该行。不能按这些子序列的列表位置重新给矩阵编号。
- [K28NormParity.lean:16–62](<../proof/K28NormParity.lean#L16-L62>) 对 witness 积分因子校验绝对范数和同余，并输出奇指数流；其 key 第一分量甚至无须是素数。它不是 signed row、素理想 ID 表，或从历史 `RelationInput` 到 `FullData.A` 的重建规则。

### 2.2 真实普通类群和可用桥：存在

- [K28Cubic.lean:121–164](<../proof/K28Cubic.lean#L121-L164>) 定义 `K28Cubic.K : Type := AdjoinRoot K28Cubic.hQ`，有 `NumberField` 实例及 `[K:ℚ]=3`。令 `R := 𝓞 K28Cubic.K`（全整数环），ordinary class group 是 `ClassGroup R`；加性写法为 `Additive (ClassGroup R)`，不做局部化、不模 2，也没有窄类群的全正条件。[FactorRingTransport.lean:73–83](<../proof/FactorRingTransport.lean#L73-L83>) 有 `Elkies28.FactorRingTransport.factorClassGroupEquiv_K28 : ClassGroup FactorIntegers ≃* ClassGroup (𝓞 K28Cubic.K)` 及对应的 `HeightOneSpectrum` 等价。`W` 则明确使用 small-localized class group 再模 2（[K28LargeRamifiedW.lean:22–36](<../proof/K28LargeRamifiedW.lean#L22-L36>)），不是普通类群的替代物。
- 在 Dedekind 域上下文中，[LowerBoundLocal.lean:1692–1704](<../proof/LowerBoundLocal.lean#L1692-L1704>) 的 `IsDedekindDomain.HeightOneSpectrum.classGroupMk (v : HeightOneSpectrum R) : ClassGroup R` 定义为 `ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩`；`classGroupMk_eq_mk_unitOfPrime` 将其桥接到分式理想单位的 `ClassGroup.mk K`。[LowerBoundLocal.lean:1584–1668](<../proof/LowerBoundLocal.lean#L1584-L1668>) 提供 `ClassGroup.mk_toPrincipalIdeal`、`FractionalIdeal.unitOfPrime`、`FractionalIdeal.toFinsupp`/`ofFinsupp` 和 `FractionalIdeal.factorization : (FractionalIdeal R⁰ K)ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ)`。
- [TauCeti 的分解模块:43–60](<../proof/TauCeti/RingTheory/DedekindDomain/Factorization.lean#L43-L60>) 提供全体 `HeightOneSpectrum` 的单位分解、按 `count` 外延和 `count_spanSingleton_div`。后一条可处理分母带来的负指数。要建立目标 `ordinaryPi`，仍缺 total 的有序列到该 `HeightOneSpectrum R` 的映射，不是缺某个抽象 `AddCommGroup`。
- 在源码中确实找到历史下界 `OMA.solution : 28 ≤ Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point`（[LowerBoundLocal.lean:7982–8005](<../proof/LowerBoundLocal.lean#L7982-L8005>)）和 `Elkies28.K28Final.dimW_eq_two : Module.finrank (ZMod 2) largeRamifiedW = 2`（[K28FinalDimTwo.lean:66–87](<../proof/K28FinalDimTwo.lean#L66-L87>)）。没有将这两项或其他分支的 scalar 行用作 non-scalar 关系，也未在本轮重编它们。

### 2.3 raw、scaled 和实际素理想：接口部分齐备，数据对应缺失

- 主生成元接口：[K28KummerWitness.lean:16–49](<../proof/K28KummerWitness.lean#L16-L49>) 定义 `Elkies28.K28KummerWitness.rawAlpha : K28Cubic.K`，为 `-(β + k) / c1`，`β := AdjoinRoot.root K28Cubic.hQ`；`relationFactor (a : ℚ) (n : ℕ) : K28Cubic.K` 是 `a + (n+1)α`，并有 `relationFactor_ne_zero`。此 `n` 是 `b-1`，不是历史四元组 `[a,b,n,d]` 中的第三字段。[K28Cubic.lean:46–68](<../proof/K28Cubic.lean#L46-L68>) 固定 `c1 = 64023127168000`、`k = 3436517841995946837496929249` 和两套立方多项式。分母 `c1 = 2^10 · 5^3 · 7^2 · 11 · 13^2 · 17^2 · 19`（阶段 0 整数复算）；没有把注释里的 PARI 指数断言当作 Lean 前提。
- [K28KummerWitnessData.lean:34–68](<../proof/K28KummerWitnessData.lean#L34-L68>) 定义 `Elkies28.K28KummerWitnessData.integralFactor (a : ℤ) (n : ℕ) : 𝓞 K28Cubic.K`，在 `K` 中为 `(a*c1 - b*k) - b*β`。`coe_integralFactor` 证明它是 `c1 * relationFactor (a : ℚ) n`，且二者非零。scaled 可用于整数环的整除和范数，raw 对应 `FractionalIdeal.spanSingleton R⁰ gRaw`；如原行以 raw 为准，完整向量必须用 `count((gScaled)) - count((c1))`，不能直接抄 scaled 或范数的绝对值。生成元的全局负号不改变它的主理想，却不能用来改变每个素理想指数的符号。
- [K28PrimeThree.lean:9–44](<../proof/K28PrimeThree.lean#L9-L44>) 给出 `theta : 𝓞 K28Cubic.K`、`minpoly_theta` 和由导数范数控制 Kummer–Dedekind 指数的定理。[K28EtaGenerator.lean:137–149](<../proof/K28EtaGenerator.lean#L137-L149>) 有另一实际代数整数 `eta` 和它的最小多项式。[K28PrimeFromLinearFactor.lean:23–84](<../proof/K28PrimeFromLinearFactor.lean#L23-L84>) 有 `Elkies28.ParityCertificate.primeOverGenerator` 和 `primeOverTheta`，用 `Fact p.Prime`、`¬ p ∣ RingOfIntegers.exponent θ` 和模 `p` 不可约 monic factor 证据构造实际 `HeightOneSpectrum (𝓞 K28Cubic.K)`，并证明 `asIdeal` 等于 `Ideal.span {p, aeval θ Q}`。同文件证明整元素在恰好第 `e` 次理想幂中的 `FractionalIdeal.count` 是 `e`。
- 有若干具名纤维和分解，比如 [3 的三个实际 primes](<../proof/K28ThreeFibreExhaustion.lean#L91-L122>)、[11 的线性和二次因子](<../proof/K28PrimeElevenThirteen.lean#L37-L89>) 与 [(11) 的实际理想等式](<../proof/K28SmallResidueEleven.lean#L153-L178>)、[特定重复因子情形下 `(p) = w²u`](<../proof/K28LargeRamifiedDecompositions.lean#L149-L193>)。可检查 pilot 是否用上这些，但它们不是源 factor base 的全集；不能只凭相同的 `(p, r)` 把不同模型中的 root 当成同一素理想。
- 已有精确算术引理：[K28LinearFactorNorm.lean:14–20](<../proof/K28LinearFactorNorm.lean#L14-L20>) 的 `linearNorm s b = s^3 + cubA*s*b^2 + cubC*b^3` 及 [主整理想绝对范数定理](<../proof/K28LinearFactorNorm.lean#L80-L85>)；[K28AbsNormCount.lean:60–99](<../proof/K28AbsNormCount.lean#L60-L99>) 在剩余次数一且确证只有一个素理想含 `x` 时读出该 `count`，并排除范数互素的有理纤维。二次、重复/分歧、不能用现有生成元约化等情形仍须逐类审核，没有为未知 pilot 纤维预判可过。

## 3. 解除停止条件所需的最小输入

1. 目标 `FullData.A`、`FullData.keep` 的**真实声明及依赖闭包或权威且可再生的原始数据**。至少要能重建同一份 149155×92638 signed sparse matrix，验证 `keep` 是从保留列到原始列的正确映射，并识别 non-scalar 的区间或标签。记录源提交/版本、SHA-256、重放命令、完整形状和 0-based 行列顺序。不能用新选的 20 行或 witness 拼成 `FullData.A`。
2. 同版本的原始行源（含试验区间全部行）及后处理规则：系数、分母、所有原始字段的意义，row ID、行排列、raw/scaled、任何取负/合并和删列规则。需要能够把源行与目标行逐行核对，不只提供 parity、报告或日志。
3. 同版本的**有序**列/factor-base 数据与域模型：每个列 ID 到实际素理想的可追溯描述、root 所属生成元及符号约定、`keep` 序列和删除条目；必要时还要提供用于特殊纤维的域基、因子或理想生成元。相同哈希只检查文件身份，不证明 root 与最大整环素理想相同。

若这些材料确实只存在于另一分支，`FullData` 数据/解码器、原始行源、列根映射及相关 Lean 模块均只列为**待授权单独迁移、待二次审计**的候选；其他分支定理或远程主理想校验不进入预设前提。拿到真实数据后才引入本分支的最小 Lean 列语义/分解桥。pilot 所需的大整数分解、缺失的 fiber/root 证书和后处理核对样本应在该数据入库审计后、生成分片前提供。

## 4. 20 行闭环设计（未启动）

预选 **0-based `[0,20)`**，首片 `[0,10)`、次片 `[10,20)`，然后聚合。区间标识须由上述输入确认；不能把已知的 witness 标签当成认证，也不能为了完成区间跳过没有证书的行。

1. **建立列语义。** 按实际 `keep` 定义保留列的 `v_j : HeightOneSpectrum R`（如源语义确为原始列映射，则 `v_j = fullPrime (keep j)`）。对全部列定义 `ordinaryPi x = ∑ j, x j • Additive.ofMul (v_j.classGroupMk)`；可用 `Fintype.linearCombination ℤ` 作全域规格，实现与证明则用 sparse support。列等式在 Lean 中证明：例如若源 root 是 `α` 且 `p ∤ c1`，转换到 `θ` 要用 `rθ = -c1*rα-k (mod p)` 并核验具体素理想；`p ∣ c1` 时不得作模逆，需要另外的整数生成元或实际理想证明。不是仅仅对 pilot 中出现的几个列任意赋类。
2. **生成而不信任。** 在私有目录使用确定性的精确整数算法。证书逐行记录原行 ID/目标行 ID、原始有符号系数、分母、正规化类别、对应的非零生成元、实际 primes（唯一 root/factor 或理想标识）、有符号指数、完整分解候选及 full→retained 坐标。记录源码/输入/输出 SHA-256、工具版本、种子（如用）和重放命令。独立校验器从原始行和列文件重读这 20 行，核对 `keep` 顺序、缺列、重号、符号、指数、0-based 匹配及不支持的非零项，并测试错序/翻符号/漏项时拒绝；外部校验仅作差错检测。
3. **核验完整分解。** 对行生成元 `g ≠ 0`，要证明 `toPrincipalIdeal R K (Units.mk0 g hg) = FractionalIdeal.ofFinsupp d`（`d : HeightOneSpectrum R →₀ ℤ`），也即其 `spanSingleton` 的完整素理想乘积。可先证 `(gScaled)` 和 `(c1)` 的完整分解再相除；对整主理想，可用互异实际素理想幂的整除证据和完整绝对范数等式排除剩余因子，或用已审核的纤维穷尽与 exact-count 引理。只枚举范数的有理素因子不能证明是哪一个素理想，也不能直接得到 raw 符号。未覆盖的纤维或未知后处理保留为对应行的 `NOT YET`。
4. **和实际矩阵接合。** 通过解码器的正确性证明把权威 `FullData.A.row i` 化到稀疏 `(j,e)` 列表；经认证的列映射推送到全体实际素理想的 `Finsupp`，证明其等于第 3 步的完整 `d`。对所有遗漏位置证明零；被删列须证明该行在那些原始位置为零，若原始源实际使用主理想正规化/组合消除了条目，则另证该转换，不能丢弃非零项。共享引理在分解等式上施加 `ClassGroup.mk K`，用 `ClassGroup.mk_toPrincipalIdeal`、`classGroupMk_eq_mk_unitOfPrime`、`map_zpow` 和积的映射公式，得到 sparse 类和为零，再与 `ordinaryPi` 的全列规格相等。避免每个证书重新展开全列 `Fin 92638 → ℤ` 或让调用方展开内部 proof list。
5. **分片出口与验收。** 拟议出口形如 `∀ i : Fin 149155, a ≤ i.val → i.val < b → ordinaryPi (FullData.A.row i) = 0`（最终 `Fin` 类型以真源的签名为准）。聚合两个子区间后只公布 `[0,20)` 出口；若有一行缺证，不发布整个区间通过。不存在根据 pilot 推出 ordinary generation、整数核精确性、scalar 已证或 `rank_elkies28` 的步骤。

### 新构建及资源记录计划

先在全新私有源/输出目录，按锁清单核对每个 checkout SHA，以 `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lake build K28KummerWitness` 作为实际域和 raw 语义的一个基线 smoke test；然后编译真实列/分解共享模块、每个分片和最终聚合。项目代码不从旧 root、其他工作树或其他分支导入 `.olean`。叶子和聚合运行 `#print sig`（必要时展开关键对象）、`#print axioms` 及 [main 自带的 `assert_axioms_only`](<../proof/K28Audit/AxiomCheck.lean#L13-L26>)。允许的公理是 `propext`、`Classical.choice`、`Quot.sound`，不允许外部校验充当数学假设或绕过内核。

每批记录命令、RC、wall time、峰值 RSS、源码/`.olean`/`.ilean`/native IR 的文件数与字节数、有效直接和去重传递 import 数，以及是否遇到太深的传递闭包。先比较 10 行片和 20 行聚合；只有现场数据支持后才讨论 50/100 行。禁用以增加 heartbeat/recDepth 作为救援；超时或缺证原样保留 `NOT PASSED`/`NOT YET`。日志和产物留在私有目录，不入 Git；不在任何 Lean/Lake 活跃时清理 `*.setup.json`。

**本轮实际状态：** 隔离分支中未安装依赖（无 `.lake`），未运行 `lean`/`lake` 编译；分片、生成器、证书、编译 RC、资源统计及新定理的 `#print` 都没有可报告的实测值。唯一产出是本审计和设计，不是通过或超时的 pilot。

## 5. 静态复查命令

在 Elkies28 仓库中从已核实的 SHA 检查（`git grep` 的退出码 `1` 在这里表示无匹配；`>1` 是错误）：

```bash
pin=3e046f2836bf459078f7ceb032f24d5a20fd1b50
git ls-remote --exit-code origin refs/heads/main  # 若远端今后前进，仍应按 pin 复查本审计
git ls-tree -r --name-only "$pin"
git grep -nE '\b(FullData|ordinaryPi)\b' "$pin" -- proof docs lakefile.toml
git grep -nE '\b(149155|92638|133640)\b' "$pin" -- proof docs lakefile.toml
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean --version
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lake --version
```
