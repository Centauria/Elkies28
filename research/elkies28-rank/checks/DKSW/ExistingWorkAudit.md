# 当前代理方向的既有论文 / Lean 复用核查

快照：2026-12-02T13:06Z。核查由 coordinator 自己进行，没有为此启动新 swarm，也没有停止正在运行的方向。`smx62h1pg/m3` 已在指定条件装配完成后停止，不列入“目前运行”。

## 核查范围

* 实际活跃：`smx61qqk0/m1`（接续旧 m7）以及 `smx62h1pg` 的第 4、5、6、7、8 步。
* 本地：`c578e9b1` 对应的 `erh-totally-real` 源快照、其 `lean/New`、固定 Mathlib `fc4f59e5`、系统的 `/opt/mathlib`、以及项目依赖 TauCeti 中的相关条目。
* 公开原始来源：上游 README；DKSW v1 原文/参考文献；arXiv:2111.01559；Mathlib PR 46022 的 API 状态、文件、fork CI 与 head 源。
* zbMATH 查询 `ti:"Group Ring Valued Hilbert Modular Forms"`（2026-12-02）：唯一条目 Zbl 1560.11080，J. Silliman, *Group ring valued Hilbert modular forms*, Res. Number Theory 10(2), paper 38 (2024), DOI `10.1007/s40993-024-00526-5`。

**没有检查出可直接闭合整个 DKSW 的现成 Lean 证明。**“没有检查出”是对这些来源和 query 的限定，不是对所有非公开 Lean 工作作全称否定。当前尚未提交验收的 agent 文件不当作完成成果。

## 上游到底是证明还是引用

固定 [`erh-totally-real` README](https://github.com/AxiomMath/erh-totally-real/tree/c578e9b1b80b7d649bde82eb8f0ff02d176ae301) 明言：
`External.dasguptaKakde` 和 `External.dkswDyadicUnits` 是文献公理，**repository does not prove the cited theorems**。因此它在程序中给出的 Selmer/Brumer–Stark 结论不是本任务所需的无外部算术输入的证明。下文不能把“fork 或 clone 里可以引用该命题”误写成“上游存在一个可复用的证明”。

## 逐方向

| 运行方向 | 文献中已经是什么 | 已有 Lean 能复用什么 | 当前真正缺口与建议 |
|---|---|---|---|
| 接续 m7：dyadic square → `IntegralRibetIndex` → ordinary Fitting | DKSW §3，尤其 Thm. 3.9、3.14；Wiles [25] 的 ordinary $\lambda$-adic representations；Silliman 的 group-ring Hilbert forms；Thm. 2.15–2.16 的 generalized Ribet | 本地 `LocalizedHilbertAttachment`、`AuxiliaryHilbertAttachment`、`LayerGroupRingIndex`、`RibetNablaFitting` 已有若干条件和比较接口，但全局族/普通表示仍由类型或参数提供；未见能直接构造全部 `StabilizedGlobalInput` 的 Lean 导出项 | 仍需实际 ordinary/cusp/representation 输入及同一张真实方阵的组装，不能把 Wiles/Silliman 文献定理题目当作 Lean 公理已证。继续当前路线而不是重新形式化两个完整理论。当前 `DyadicActualIndexApplications.lean:132` 仍有 `simp` heartbeat error，两个 consumer axiom report 含 `sorryAx`；只有 `ofSquare` 单独编译的信息，不足以验收完整消费者 |
| STEP 4：Lemma 4.21 的实际 CM 呈现 | 论文 §4.3–4.7 和 Jannsen 式 transpose；原始单位/ray-class Burns sequence 是该链的底层 | 本地 `BurnsSequence.lean` 已有 ray-class 对偶在 raw Selmer 中的叙述，明确标为 Dasgupta–Kakde Lemma 3.1（M6）。R45/R53 又有 transpose、derived Ext/torsion 的泛型机制 | m2 的 raw arithmetic 实例有用但**不等于** CM $\nabla^-$ 的 (85)。仍需实际 $(B^\theta)^-$、$V'$ 与群环/minus 对偶，不能用现成 raw sequence 冒充 full Lemma 4.21；继续实际模块字典/实例化 |
| STEP 5：fully marked → one-real/normalization | DKSW Lemma 2.5、2.14、4.19、4.20；Ritter–Weiss [23] | `RitterWeissArchJoinLayer.lean` 已给 fully marked/unmarked Fitting 关系，含因子 $2^r$；`ArchJoinMinus`、`RitterWeissStageScalarCaller` 有相应 receiver 接口。R41/R43/R54 亦有逐级删除与 residual equivalence | `ArchJoinMinus` 头部明确写 `KernelWordDivisibility` 与所需 Ribet inclusion **not proved here**。这是核心算术输入，不是再做一遍 roster/左右平移就能解决。同时，one-real residual equivalence 不能代替所有 finite/infinite orbit 的整理和同一积分代表归一化。继续，但防止把终点消去误称为 Ribet inclusion |
| STEP 6：R49 → raw Selmer → normalized/Away(2) | 主要靠 DK/DKSW 的 dual 与 Fitting/integral-scalar relations，不是一个可直接取名的“别的论文的相同桥” | R55 的 `selmer_normImage_eq_plusRange`、`selmerMinusEquiv` 与 generator theorem；R49 的 covariant Fitting producer。m4 最近真实构造的共同 $B=\mathbb Z_p[\mathrm{Cyc}]$ 满射和方向字典，继续分支文件中已经写出：若能给出 `Fitt_{\mathbb Z[G]}(Raw)` 中 `inv θ` 的成员，便可 base-change 到字面 Away(2) | 当前 $p$-adic 满射并不自动产生所需积分成员；`no_ringHom_awayTwo_to_padicInt_two` 也不证明正向/其他路线全不可能。应优先攻 `Fitt_{\mathbb Z[G]}(Raw)` 的真实生产及与 one-real 归一化的同代表关系，而不是再做一个只改系数的 adapter。相关继续文件是 agent 草稿，不在已验收结论里 |
| STEP 7：实际 Jacobi 平滑单位与全字符估值 | 经典 Gauss/Jacobi 分布关系、Stickelberger 经典纲领，本项目 R50/R51 及 R51 的全轨道平滑是有效已有对象 | 当前已核对过的 `smoothedJacobiLayerUnit`：确实在 literal layer field 内，且同一单位有各复嵌入 norm 1、off-$p$ 的单位赋值、degree-one 局部阶与 $q$ 上 congruence。全字符 residue 的字典与经典 Stickelberger 定理暂可部分参考公共 PR（见下行） | 这仍没有全 roster 的 inverse-orbit $\leftrightarrow$ Dirichlet 匹配，也没有一般非分裂深层的 DKSW 单位。degree-one splitting 并不等于任意 ramified 场。继续建立字符/轨道与精确值，而不是拿 Jacobi 公式当全局 Fitting 结论 |
| STEP 8：$F=\mathbb Q$、$n=1$ 的经典基底 | Washington §6.2 的经典 Stickelberger 定理。m6 还做出了实际分圆商/roster、pullback 角色及全奇字符估值和，不只是前端记号搬运 | **最有价值的外部线索：** [Mathlib PR 46022](https://github.com/leanprover-community/mathlib4/pull/46022)。它给出 `stickelberger_theorem`：对任意 `[IsCyclotomicExtension {m} ℚ k]` 和 `C : ClassGroup (𝓞 k)`，$\prod_{a\in(\mathbb Z/m\mathbb Z)^\times}(\sigma_a^{-1}\cdot C)^a=1$。源中先有各奇素数非分歧处的主理想关系，再用有限类群生成的一般理想类得全局 annihilation | PR head `bca4923…` 为 open、未 merge，作者称 not ready for review，有未闭合依赖和 merge conflicts；fork 的 Build/CI 在 head 上成功。固定 Mathlib `fc4f59e5` 与 `/opt/mathlib` 都无此声明。故可作为**移植/接口化**经典核心，不能声称本环境已有可用定理，更不能单独给出目标 $p,q,P$ 的局部单位、指定子域、平滑 $T$ 和同余。m6 已编译报告的实际 quotient/pullback/orbit sum 是后续重要组成，仍需正式验收与同代表汇合 |

PR 46022 head 已只读下载并检查最终语句，sha256 `1088f047…ec2`，位于 `.scratch/dk-sw-existing-work/pr46022/Stickelberger.lean`；本次未安装、运行或升级该分支。

## 对文献题目的校正

* DKSW [11] 是 Dasgupta–Kakde, *On the Brumer–Stark conjecture*, Ann. of Math. 197 (2023)，[作者公开文本](https://math.iisc.ac.in/~maheshkakde/brumerstark.pdf)。它提供很多 §3 构造的思想，但它本身也不是 Lean 形式化证明。
* DKSW [12] 的 residual indistinguishable generalized Ribet method 是输入背景，不等于当前 $N,\kappa$ 已经生产。
* [arXiv:2111.01559](https://arxiv.org/abs/2111.01559) 实际为 Ophir–Weiss, *On Ribet's Lemma for GL₂ modulo prime powers* 的 Ribet 型结果，并不是全文《Group ring valued Hilbert modular forms》的形式化。Silliman 一文按当前 zbMATH 记录是上述 Zbl 1560.11080、2024 年正式发表条目；版本/年份应以这个记录和 DOI 为准。DKSW v1 文献表有两项都印了这个 arXiv 链接，不能把该链接机械地当作二者的 Lean/全文对应。
* Ritter–Weiss [23] 是 *A Tate sequence for global units*, Compositio Math. 102 (1996), 147–178。已有 Tate/class-formulation 基础并不能代替 DKSW 的实际 Nabla/Fitting 生产。

## 后续验收时的复用规则

1. **继续 m7 与 STEP 4–7 的实质缺口**；不要求它们把已存在的 CFT、Fitting 基础、逐阶段删除、R55 对偶、R50/R51 Jacobi 对象重新证明一次。
2. **STEP 6 的硬输入**应明确定为同一积分词在 `Fitt_{Z[G]}(Raw)` 的生成，加上 one-real 的归一化关系。`Zp` 已有成员与这类积分成员不得互换名。
3. **STEP 8 可直接利用 PR 46022 的具体最终定理作为经典类群消去输入的候选**，但需单独记录其未合并/依赖状态，并对移植版本重编译与 `#print axioms`。目标剩余是子域/quotient/ray-class 字典、选定平滑因子与赋值以及 $T$-同余；不是再完整重做已经公开的 Gauss-sum 论证。
4. **未经 coordinator 验收的 agent `partial` 和开发日志都只是进度信号，不是终态。**
5. 目前尚未对 PR 46022 的所有依赖在本环境做一次性适配重编译，也未对所有非 Mathlib 公开 Lean 项目做穷尽 semantic-code search；上述结论不夸大“无任何其他等价形式化”的覆盖面。
