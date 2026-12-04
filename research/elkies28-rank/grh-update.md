# 2026-11-30：GRH/ERH 新结果与 Elkies28 的适用性核查

**Status: a substantial new lead, not a completed Lean solution.** 本记录核查于
2026-11-30。新文献可能使 KSW 的 GRH 条件成为可接受的数学定理，但目前没有
`rank_elkies28` 的完整 Lean proof、replacement adapter 或 axiom-free submission。

## 1. Alpöge 原证明和 lsernau 精简版：已核实其范围

Lean FRO 与 Mathlib Initiative 于 2026-11-21 宣布确认 Alpöge 的 RH 证明：
<https://leanprover-community.github.io/blog/posts/riemann-hypothesis/>。
Andrew Sutherland 的页面记录原始版本与精简版本的五种不同类型的内核核验：
<https://math.mit.edu/~drew/grh/> 与 <https://math.mit.edu/~drew/shortgrh/>。

原证明的四个零点主题的 Dirichlet 函数与 Mathlib 定义直接相关；精简版
<https://github.com/lsernau/grh-lean> 在本地读取的 commit 为
`72fead102f663d5c7a407964a13dc0cf9d977207`，`grh-compact/src/Main.lean` 包括：

- `riemannHypothesis : RiemannHypothesis`；
- `riemannZeta_eq_zero_re : RiemannZetaZerosOnLine`；
- `LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf`；
- `LFunction_eq_zero_re : DirichletLZerosOnLine`；
- `LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine`。

其中 `DirichletLZerosOnLine` 的量词只涉及 `N : ℕ` 和
`χ : DirichletCharacter ℂ N`。MIT 页面明确限制：一般的 Dedekind zeta、Hecke、
automorphic L-functions **不在**被检查的五个 theorem 中。附带的 4-page
`https://alpo.ge/remark.pdf` 只把 Extended RH 列为预期后续工作。它的 Lean 语句不是
KSW Remark 4.1 所需的 unramified Abelian extension Dedekind zeta 的版本。

精简版 commit 固定 Lean 4.35.0；本机是 4.33.1。没有本地重放 compact 构建或 comparator，
也没有把第三方 clone 当作自己的 proof。源代码、pin 和 statement 是直接读取的；
独立 kernel 结果来自上述公开核验记录。

## 2. Axiom Math 的全实数域报告：数学范围高度相关，但不是 compact 的替代品

Axiom Math 于 2026-11-29 发布 *The Extended Riemann Hypothesis for Dedekind zeta
functions of totally real fields*，hexagon:2611.01389v1：
<https://hexagonmath.org/2611.01389v1>。73 页的摘要和 §1 明确声称

- totally real norm-twists 在 `Re s > 1/2` 无非平凡零点；
- totally real Dedekind zeta 的 pole-removed 版本同样非零；
- uniform-sign ray-class characters 也有相应结论。

其本地读取 commit 为 `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`，在
<https://github.com/AxiomMath/erh-totally-real> 的 `main.lean` 可见七个完全写出的主结论，
包括 `totallyReal_normTwist`、`totallyReal_poleRemovedZeta` 和
`totallyReal_uniformSign`。其 `external.lean` 明确声明三个外部文献公理：
`averagedColmez`、`dasguptaKakde`、`dkswDyadicUnits`。README 和论文 Appendix A 都说明：
七个结论依赖三个标准公理和这三个 literature-input axioms，没有 `sorry`。

这三项是**没有被那项 Lean 项目重新证明的文献结果，不是新假设一个 GRH**：

- Yuan–Zhang averaged Colmez：Annals 187 (2018)，
  <https://annals.math.princeton.edu/2018/187-2/p04>；
- Dasgupta–Kakde strong Brumer–Stark：Annals 197 (2023)，
  <https://annals.math.princeton.edu/2023/197-1/p05>；
- Dasgupta–Kakde–Silliman–Wang *The Brumer–Stark Conjecture over Z*，当前引用的
  arXiv:2310.16399v1：<https://arxiv.org/abs/2310.16399v1>。

因此，在**数学论文**层面，如果接受这项很新的报告及其使用这些文献的精确特化，
KSW 的路线有重大新机会；但在**本项目的 Lean 目标**层面，不能导入这三个公理而无视
no-extra-axiom 要求。Axiom repo 固定 Lean 4.36.0，已独立对照源码/声明与论文附录，但尚未
找到与 Alpöge 项目同等级的独立 comparator/kernel 报告；本机没有重放其构建。

## 3. 为什么全实版本与 KSW 相符，而 Dirichlet 版本不够

KSW (arXiv:1606.07178) Remark 4.1 的原文要求 Bach/Belabas bounds 使用
“the zeta functions of all unramified abelian extensions of K”；只看 `Cl(K)[2]` 时可降为
all unramified **quadratic** extensions。这不是普通 Dirichlet GRH。

K28 的 field discriminant 为正（项目已经精确核验的 138 位数），因此实三次域有三个不同
实根，是 totally real。**这里不能误写成任意二次扩张都保持 totally real**；而是要审查
KSW 类群框架所允许的 unramified abelian extensions 及其无穷位/ray-class character 条件。
Axiom 报告 §1 的 totally real zeta 与 uniform-sign character 版本正是这一适用范围核查应
使用的内容，而不是把 Dirichlet 的量词强行代入 Dedekind 项。

下一步仍需独立写成：KSW 所需各个 extension L 落在该报告适用的 class-field/character
类型中，并逐个核对两个 Bach/Belabas 定理的精确假设。即使这一步成立，也只消除 KSW
假设，不会凭空完成 KSW 的 relation-matrix 计算和 Brumer–Kramer 连接。

## 4. KSW 的可重算部分确实存在

KSW 原文 §1.1 链接 <https://github.com/zevklagsbrun/ElkiesCurve>。本地读取 commit
`1139b569c35e72e37b0e8d6707bd0f829f9aeb7b`。`Rels28.mag` 与 `ExtraRels28.mag`
给出大批实际关系，`VerifyRank28.mag` 则构造 degree-one prime factor base、重验关系理想、
将矩阵模 2 化、删除没有关系的列，然后要求右零空间维数为 20。

这把后续任务分成了真正独立的两块：

1. 新的 totally-real-ERH 结果是否覆盖 Bach/Belabas 放宽后的生成性证明；
2. 现有 KSW 大规模关系能否 handed-off compute 重验并给出 `dim_F2 Cl(K28)[2] = 20`，
   以及如何把 Brumer–Kramer 的 `rank ≤ Sel₂ ≤ g+8 = 28` 接入项目。

本地已经下载并阅读上述 Magma 脚本与关系文件，**尚未运行或独立复算整个矩阵/理想检查**；
不能称已经替 KSW 独立核完这一步。KSW 称原筛法约 14.5 core-days，Magma 模 2 零空间计算
约 15 minutes 且用 <16 GB，是否能在当前环境用另一实现重放仍需评估。

## 5. 另一个候选：Masullo 目前不能作为完成证明使用

Ravi Vakil 的 22 Nov 更新指出 Masullo 的 proposed Hecke GRH 已有人报告问题：
<https://math216.wordpress.com/2026/11/20/hurried-announcement-alessandro-masullo-grh/>。
配套 <https://github.com/mccorvie/riemann-masullo> 的 README 明说更大 Generalized Hecke GRH
未完成，核心 `traceFormula_exteriorZeros` 使七个目标保留 `sorryAx`，Comparator 会拒绝。
故未采用它绕过上述 total-real 版本的独立审查。

## 6. 使用结论

- **不能只用 `lsernau/grh-lean` 的 Dirichlet GRH 直接结束本题。**
- **Axiom 的 totally-real 版本是最相关的新路线**：需要优先独立审核其适用性与整个新证明的
  状态，不是因其三个 literature axioms 简单否定，也不能把它们无提示地塞入 target。
- KSW 的关系仓库使数学/计算复用比走全新 class-number 路线现实得多；目前的 Lean 目标仍
  未完成，还是 `28 ≤ rank` 已核验、LEAN 中的 `rank ≤ 28` 尚待建立。
- 在接受新报告后，实际工作应聚焦 Bach/Belabas 特化、KSW matrix certificate、Brumer–Kramer
  和现有 lower-bound proof 的组装，而不是继续无目的增加经典接口。

## 7. 对原始大型版本的后补源码核查

因刻意区分原始 archive，另读取 `leanprover-community/riemann-hypothesis` 的
`original` 分支，pin 为 `40e56bab026552e089d7afcfeff08d2defb9c005`（2026-11-20，
“Mirror the submission exactly as published”）。其 git tree 含 175,190 个跟踪文件；并非
Deicyde 当前 `main` 的社区精简版。其 `src/Main.lean` 与 `src/Statements.lean` 和前述
Dirichlet 类型相符。`src/Supplements/Kernels/MainTheorems.lean` 中
`rhOfAll := Formalism.VW.rh_of_every allChi`，而 `allChi` 连到
`UpperTheory.EveryCharacter` 对所有 $N:\mathbb N$ 和
`χ : DirichletCharacter ℂ N` 的 Dirichlet-L 零点量化；`critAll` 取 primitive case。

没有通过 giant header 任意扩展其意义到数域 Dedekind GRH。`40e56bab` 的 lean-toolchain
与本机一样为 Lean 4.33.1，且原始包的 Mathlib rev 为
`0df444a360eaa60ab8c11dca51a86af692955474`。我把 `40e56bab:src/Statements.lean`
原样 Git-object 导出，在已安装环境直接 `lean` 编译，exit 0、无诊断；这是**命题定义**
的本地编译，不等同于重建巨大证明。没有用这一点假装完成 `Main` 的全量 checker。

完整原始 mirror 的保存与缓存说明另核自
<https://github.com/homeowmorphism/riemann-hypothesis-original>。它还提供构建后文件下载，
但约105 GB可用磁盘需求；源码构建还可能产生约1 TB临时文件。故没有在本 VM 启动全量
original build/compare，而是独立核对原始 statements、聚合定理类型、固定 pin、Lean FRO
与 MIT 的独立核验记录。**原版通过的确实是 RH 和 Dirichlet GRH；这一点并不直接覆盖
KSW 的 unramified quadratic extensions 的 Dedekind zeta。** totally-real ERH 的后续新
工作（上文 §2–4）才是目前疑似与本题正确类型匹配的方向。

## 8. 全实 ERH 能否直接推出 KSW 所需版本：适用范围核查的结论

**结论：如果接受 Axiom Math 报告的 Theorem 1.1，就可以推出 KSW Remark 4.1 所需的
Dedekind zeta GRH。** 这不是仅由 Alpöge 原版或精简版的 Dirichlet GRH 得到，而是利用该
新增 totally-real 报告对**所有全实数域**的适用范围。

推导如下。

1. `verify_model.gp` 的本地重放已核验 $K_{28}$ 的签名为 `(3,0)`，即三个嵌入均为实嵌入，
   所以 $K_{28}$ 是 totally real。
2. Milne, *Class Field Theory* (v4.03)，导论 “Unramified abelian extensions” 明说：
   素点包括实嵌入；实素点在扩张中保持为实才是无分歧。通常 Hilbert class field 的定义
   也包含所有无穷素点。其原文数据源为 <https://www.jmilne.org/math/CourseNotes/CFT.pdf>。
   所以不能仅检查有限素理想是否无分歧。
3. 取 KSW 所述任一 unramified quadratic extension $L/K_{28}$。对 $K_{28}$ 的任一实嵌入，
   $L$ 中在其上的 prime 仍必须是实嵌入；否则此实位就 ramified，不符合定义。因此每个
   $L$ 的嵌入也全是实嵌入，$L$ 为 totally real。
4. Axiom Math 的 Theorem 1.1 适用于任意 totally real field 与任意 Dirichlet character。
   在这个 $L$ 上取平凡 Dirichlet character $\chi=1$，命题便给出
   $(s-1)\zeta_L(s)\ne0$ 对所有 $\Re(s)>1/2$ 成立。
5. 这是 Bach/Belabas 需要的半平面非零性。再由该报告 §1 的标准 completed-zeta 函数方程
   $\xi_L(s)=\xi_L(1-s)$，得到临界带内的 GRH（$0<\Re s<1$）。报告的 Appendix A.4
   特意说反射这一步没有包含在七个 Lean 主定理中，因此应在接线时明确使用这一标准工具，
   而不是把 Lean theorem 的名称解释为已自动覆盖整条 critical strip。

这把  previously identified GRH input 转化成了一个**以新报告正确性为条件的可用输入**。
不再需要用普通 Dirichlet GRH 去误替 field zeta functions。

剩下的不是同一 GRH 接口问题，而是：

- 新报告的实际证明与文献特化是否足够可靠和完整；
- KSW 的有限 relation matrix 及其mod-2 nullity 20 的计算/重放；
- Brumer–Kramer: $\dim \operatorname{Sel}_2 \le g+8$ 与实际曲线数据的；
- 已有 $28\le \operatorname{rank}$ 和这些上界在 Lean 中的形式化。

报告证明本身尚未由我独立审完（73页论文及约1.33M lines的形式化）。它没有当前已核实的
独立 Lean-community/MIT 多重 kernel 核验公告。**因此这是 conditional mathematical use
of a new report，不是完成 `rank_elkies28` 的 Lean 答案。** 七个主 Lean theorem 的六个
公理（标准三项加上 `External.averagedColmez`、`External.dasguptaKakde`、
`External.dkswDyadicUnits`）也不符合我们当前的 no-extra-axiom adapter 要求；不能靠
import 它们假装已经 discharge 了完整证明链。

源：KSW Remark 4.1，Axiom Math §1.1/1.3、§6.2 和 Appendix A.4；Milne 导论与 ray-class
modulus-1 discussion，分别见 <https://arxiv.org/abs/1606.07178>，
<https://arxiv.org/abs/1606.07178> 与上述 Milne PDF。Axiom 报告链接应为
<https://hexagonmath.org/2611.01389v1>。
