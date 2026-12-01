# Totally-real Dedekind ERH → BDF → Elkies28：接口与数值审计

**审计状态：限定范围完成；不是全数域 ERH 的证明。**  
固定快照：2026-12-01 08:05–08:30 UTC。原始工作区没有任务提到的 `research/elkies28-rank` receipts；本报告直接按公开原始材料重建证据链。

## 0. 最终结论

1. Axiom Lean 仓库当前 `main` 仍是 `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`。其七条公开端点是**以三个外部文献公理为条件**的右半平面非零结论，不是无条件证明，也不是完整临界带的 Lean 定理。
2. 平凡 character 的展开、函数方程反射、averaged Colmez、两项 Brumer–Stark 特化，在本次逐项检查中**没有定位到具体的数学接口错配**。这是带边界的语义/接口审计，不是对百万行开发及三篇长文献的独立完整重证。
3. 由主报告及开临界带反射，可得到 Axiom 报告所用 totally-real 域的 Dedekind GRH。按 Milne 的 all-place 约定，K28 的非分歧二次扩张仍 totally real，故正是 KSW 所需的实例。
4. **$2(\log|D|)^2$ 不是 BDF 的普适生成定理。** 本审计直接计算 BDF 的完整有限和并做区间包络，得到
   $$S(200440)-D(K_{28})>0.1043537788500273>0.$$
   因此，在 Axiom 报告及其文献输入成立的前提下，范数 $\le200440$ 的素理想类生成 $\mathrm{Cl}(K_{28})/\mathrm{Cl}(K_{28})^2$。这是 BDF 判据的真正应用，不是旧 KSW 条件句的改写，也不是 Minkowski/预测界。
5. KSW 的 $200439$ 与本报告的 $200440$ 给出同一个实际素理想范围，因为二者都不是素数幂。这里不主张任一者是 BDF 定义中的最小阈值。
6. **尚未独立重放 Elkies28 的完整计算链。** 公开脚本含有主理想关系和 $\mathbb F_2$ nullity 断言，却没有自动断言删列后的 factor base 仍覆盖充分生成范围。Nullspace 本身不证明生成性。解析秩另需 Hasse–Weil $L(E_{28},s)$ 的 GRH，不由 Dedekind ERH 提供。
7. LeftToSolve 的精确全数域目标在快照中仍为 `open`、`solution:null`。Totally-real 结果不覆盖一般非 totally-real/非 abelian 情形。本项目没有写 `OMA.solution`，也没有运行 Lean、Magma、`bnfinit`/`bnfcertify`、HNF 或完整 relation/nullspace 搜索。

## 1. 固定材料与独立验证层级

| 材料 | 本报告固定版本 | 关键定位 |
|---|---|---|
| Axiom 主报告 | Hexagon `2611.01389v1`，PDF SHA-256 `1131b33adcf001ba743169b79ae32094744744916fa2e34c58ea91385fcc6797` | Thm 1.1/ Cor 1.2 p.3；§1.3 p.4；§5 pp.54–66；§6.2 p.67；App. A pp.69–71 |
| Axiom Lean | `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`，Lean 4.36.0 | `main.lean`、`external.lean`、`HeckeHalfPlane.lean`；没有更新的主分支提交 |
| 第三方构建证据 | [Axiom issue #2](https://github.com/AxiomMath/erh-totally-real/issues/2)，artifact `MJIFmc/erh-totally-real-verification@f61bc6866598eb5cda3e380966d1b6903f890b43` | 第三方自报完整 build；七端点依赖三个标准公理和三个外部公理；不是本团队重跑或独立 comparator |
| Yuan–Zhang | Annals 187 (2018), Thm 1.1 printed p.535；2023 erratum/2022-12-18 作者修订版 | 另有 AGHMP Annals 187 (2018), Thm A p.392 独立平均公式 |
| Dasgupta–Kakde | Annals 197 (2023)，作者版/ arXiv v3，Thm 1.3/(6) printed p.6 | full dual、$\Theta^\#$、minus ring、第零 Fitting 理想 |
| DKSW | arXiv:2310.16399v1，Thm 1.1 printed pp.3–4 | **预印本**，不要与两项 Annals 结果统称为 “three published theorems” |
| Bach | Math. Comp. 55 (1990)，§3 p.360、Thm 4 p.375、应用 p.376 | Hecke $L$；得到 $12(\log|\Delta|)^2$，不是 BDF 的数值 |
| BDF | 作者稿 `OnBach.pdf`（2005-12-05），SHA-256 `e619d0f0c52bfddd0316e354d72c1b3b7946d85a1cdcbad05aac990cf911fc78` | Thm 1.1/Def 1.2 p.3；Thm 2.1 p.5；Cor 2.2 pp.6–7；式 (13)(14) p.8 |
| KSW | arXiv:1606.07178v1，SHA-256 `d135c6932be92cc8dcfb1677440a095d994ea9f4b5b102ca53d600df8b54362c` | §4.1–4.2 p.6；Remark 4.1 p.7；K28 polynomial p.8；计算 pp.9–10 |
| KSW 数据 | `zevklagsbrun/ElkiesCurve@1139b569c35e72e37b0e8d6707bd0f829f9aeb7b` | `VerifyRank28.mag` SHA-256 `9afa128e406766f037b8ad83571a8f2c36acf4fcec87af9550ee2251d170105a` |
| Milne CFT v4.03 | SHA-256 `50d79af78250a9f1117ad9d337e0b231704a533fc707966ed1bfa52e13d498f5` | all-place unramified printed p.4（PDF p.13）；Hilbert class field p.159（PDF p.168） |
| Cureton–Thorner | Hexagon `2610.00200v2` | Thm 1.1 p.3：$\Re s>31/32,s\ne1$；p.8 明确不含边界；不能替代完整 Dedekind GRH |
| Alpöge/MIT | Lean community blog；`math.mit.edu/~drew/shortgrh/` | 强机器验证只覆盖 RH 和 Dirichlet $L$ 的五条命题，非一般 Dedekind/Hecke/automorphic L |

旧 LeftToSolve note 478436 的“尚无独立 build”应更新为：**已有一份外部第三方自报的完整 build/axiom audit**。我下载了固定 artifact 并对 9 个文件重跑 `sha256sum -c`，对 build log 跑 `gzip -t`，全部通过。这只验证公开文件的内部一致性，**不验证执行过程真实性，也不是本团队的 kernel replay**。该项目没有发现 Alpöge/MIT 那种多 checker 独立复核。

### 固定版本原始链接

- Axiom：[报告记录页](https://hexagonmath.org/2611.01389v1)、[v1 PDF](https://hexagonmath.org/pdf/2611.01389v1)、[`main.lean`](https://raw.githubusercontent.com/AxiomMath/erh-totally-real/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/main.lean)、[`external.lean`](https://raw.githubusercontent.com/AxiomMath/erh-totally-real/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/external.lean)。
- Averaged Colmez：[YZ 正式页面](https://annals.math.princeton.edu/2018/187-2/p04)、[2023 erratum 正式页面](https://annals.math.princeton.edu/2023/198-2/p08)、[erratum 作者修订版](https://web.math.princeton.edu/~shouwu/publications/Erratum5.pdf)。
- Brumer–Stark：[DK 正式页面](https://annals.math.princeton.edu/2023/197-1/p05)、[DKSW v1](https://arxiv.org/abs/2310.16399v1)。
- Bach/BDF/KSW/Milne：[BDF 作者稿](https://www.math.u-bordeaux.fr/~kbelabas/research/OnBach.pdf)、[KSW arXiv v1](https://arxiv.org/pdf/1606.07178v1)、[KSW 固定计算脚本](https://raw.githubusercontent.com/zevklagsbrun/ElkiesCurve/1139b569c35e72e37b0e8d6707bd0f829f9aeb7b/VerifyRank28.mag)、[Milne CFT v4.03](https://www.jmilne.org/math/CourseNotes/CFT.pdf)。
- 对照与现状：[Cureton–Thorner v2](https://hexagonmath.org/2610.00200v2)、[Lean community RH blog](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)、[MIT shortgrh](https://math.mit.edu/~drew/shortgrh/)、[LeftToSolve 目标](https://lefttosolve.com/p/ERH.extended_riemann_hypothesis)。

## 2. 真正的依赖图及每一步的边界

```text
Yuan–Zhang Thm 1.1 (published) + 2023 erratum
AGHMP Thm A (independent published averaged formula)
       │  语义特化（本审计逐项核对，非 Lean 重证）
       ▼
External.averagedColmez（仍是 axiom）
       │
       ├─ YZ Thm 2.2 / Cor 2.6，p.544–549
       ├─ normal-closure 在 (Φ,τ) 上传递 + 高度共轭不变
       │  （平均 → 单个 marked height；不是 YZ 平均公式自动包含）
       ▼
Lemma 4.3, pp.18–20：individual archimedean period/height
       │                                      ┌─ DK Thm 1.3 (published, odd ℓ)
       │                                      │   → full dual minus Fitting
       │                                      └─ DKSW v1 Thm 1.1 (preprint, p=2)
       │                                          → unit divisor（Lean 不用其 Thm 1.2）
       │                                                     ▼
       │                                      Prop 4.9 p.35：odd cocycle/Selmer bound
       ▼                                                     │
theta sections / Galois conjugates / lower witness            │
       │                                                     │
       └──────────── theta determinant 的上、下界 ────────────┘
                         Prop 5.4 pp.59–63：mΔ_D ≤ f a L^5
                         Prop 5.5 pp.63–64：
                         R_Q(y) ≤ y^(−1/2+ε)
                         (5.15) Laplace transform；(5.16) residue
                         Lemma 5.6 + Cureton–Thorner 31/32（仅辅助 tails/splitting）
                                   ▼
                         Landau argument，Thm 5.7 pp.65–66
                         entireRayHeckeL(norm twist) ≠ 0, Re(s)>1/2
                                   ▼ q=1, χ=1
                         (s−1)ζ_k(s) ≠ 0（s=1 为非零留数）
                                   ▼ separate completed Dedekind FE
                         开临界带零点全部位于 Re(s)=1/2
             （普通数学反射；App. A.4 明说不在七条 kernel theorem 内）
                                   ▼
             K28 + 所有 all-place unramified quadratic L/K28
             仍 totally real；ζ_L=ζ_K·L(χ) 给二次理想类特征所需 RH
                                   ▼
             BDF Weil criterion：S(200440)>D(K28)
             （本次精确分裂 + 区间算术；不是 2(logD)^2 普适公式）
                                   ▼
             N𝔭≤200440 的 [𝔭] 生成 Cl(K28)/Cl(K28)^2
             （一次素理想足够；全 Cl 生成须保留全部普通类特征条件）
                                   ▼
             ★ 必须证明最终 factor base 仍覆盖该生成集合 ★
             VerifyRank28.mag：计算 GB，但未 assert 被删空列 m≥GB
                                   ▼
             验证每个 β=a+bα 的主理想关系（公开脚本有 assert）
             + 重建最终矩阵及 F₂ nullity=20（本次未运行）
                                   ▼
                         dim Cl(K28)[2]≤20
                                   ▼
             Brumer–Kramer（u=2,n=6）+ Elkies 下界/无扭证书
                                   ▼
                条件化 rank E28(Q)=28，反推类群 2-rank=20

旁路：analytic rank ≤28 需 Hasse–Weil L(E28,s) 的 GRH；不在此链上。
```

**图中不能压缩掉的点：**

- Prop 5.4–5.7 是原证明的实际 theta-lift/显式公式接口，不是三项文献直接“推出 ERH”。本审计核对了命题、页码、调用与 kernel 边界，没有逐行独立复审其百万行几何开发。
- 三个 external axioms 的证明没有被 Lean 接受；被第三方 build 支持的是从这些公理到七条端点的 deduction。
- 反射、BDF、K28 计算和公开 Magma relations 各自属于不同证据层，不能因前一层通过就自动提升后一层。

## 3. 重点接口一：平凡 character 与 `entireRayHeckeL`

### 3.1 展开定义

固定源码 `HeckeHalfPlane.lean:223–316`：

- `normRayClassChar k χ` 的模是 $q\mathcal O_k$；
- 对理想 $I$，其值为 $0$（若 $I=\bot$），否则为 $\chi(NI)$；
- `IsEntireRayHeckeL` 要求函数 entire，并在 $\Re s>1$ 上等于
  $$(\text{principal 时 }s-1\text{，否则 }1)
    \sum_I\chi(I)(NI)^{-s}.$$

对象不含 $\Gamma_{\mathbb R}$、$\Gamma_{\mathbb C}$ 或判别式幂。`entireRayHeckeL` 取这个唯一 entire 延拓；定义有无 witness 时取零的 fallback，但 `exists_entire_rayHeckeL_ne_zero_of_re_gt` 在非零模数实例中提供真实 witness，并非利用 fallback 证明非零。

### 3.2 为什么 $q=1$ 恰好是 Dedekind zeta

取 $(1:\mathrm{DirichletCharacter}\ \mathbb C\ 1)$ 时：

1. 模为 $\operatorname{span}(1)=\top$；`ZMod 1` 为 subsingleton，$\mathbf1_1(NI)=1$；
2. 所以每个非零理想的 character 值都是 $1$，principal multiplier 是 $s-1$；
3. 级数就是 $\sum_{I\ne0}(NI)^{-s}=\zeta_k(s)$；
4. 在 $s\ne1$ 处经解析延拓仍识别为 $(s-1)\zeta_k(s)$；在 $s=1$ 处源码给出
   $$\mathcal Z_k(1)=\operatorname{Res}_{s=1}\zeta_k(s)
     =\texttt{dedekindZeta\_residue}\ k\ne0.$$

若 $q>1$，即使 Dirichlet character 平凡，也得到
$$(s-1)\zeta_k(s)\prod_{\mathfrak p\mid q\mathcal O_k}(1-N\mathfrak p^{-s}),$$
不能无说明地替换为完整 $(s-1)\zeta_k(s)$。

`UniformSign.lean` 的 $\chi_4$ 也不是名义调用：源码证明当 $\alpha\equiv1\pmod4$ 时，范数正/负分别给 `natAbs mod 4 = 1/3`，所以 character 恰取 $\operatorname{sign}N_{k/\mathbb Q}(\alpha)$。

## 4. 重点接口二：函数方程反射的完整范围

论文 p.2 式 (1.2)(1.3) 定义
$$\xi_K(s)=s(1-s)D_K^{s/2}\Gamma_{\mathbb R}(s)^{r_1}
 \Gamma_{\mathbb C}(s)^{r_2}\zeta_K(s),\qquad
 \xi_K(s)=\xi_K(1-s).$$

在开临界带 $0<\Re s<1$ 中，$s(1-s)$、$D_K^{s/2}$ 及 gamma 因子均有限非零。因此
$$\zeta_K(\rho)=0\iff\zeta_K(1-\rho)=0.$$

若 $0<\Re\rho<1/2$，令 $w=1-\rho$，则 $1/2<\Re w<1$ 且 $w\ne1$。$q=1$ 特化给出 $(w-1)\zeta_k(w)\ne0$，所以 $\zeta_k(\rho)\ne0$。右半平面已有非零性，临界线上允许有零点，故开带 GRH 成立。

范围必须保留：

- $s=1$ 是单极点；去极点值是非零留数，不是 $\zeta_k(1)$ 的非零值。
- totally real 次数 $n>1$ 时 $\operatorname{ord}_{s=0}\zeta_k=n-1$，所以不能误纳 $s=0$；$\mathbb Q(\sqrt2)$ 是闭带误读的具体反例。
- $\Re s=1/2$ 不是“无零点”区域。
- 仓库另有 `exists_completedDedekindZeta_fe`（任意数域），但公开七定理没把半平面非零与它组合成最终临界带 theorem。
- App. A.4 p.71 明列：三文献证明、三公理相对原文的 fidelity、函数方程反射和 prime-ideal 误差项都不在相应 Lean certificate 内。

## 5. 重点接口三：外部文献的实际特化

### 5.1 DKSW Thm 1.1（完整核查）

| 原文条件/结论 | `External.dkswDyadicUnits` 对应 |
|---|---|
| $F$ totally real，$H/F$ 有限 abelian CM | $F=E^+$，$H=E(\mu_{2^b})$；有 CM/abelian 字典 |
| $S\supset S_\infty\cup S_{\rm ram}$ | 取 dyadic places 与无穷 places；`HasUnitSubStar` 推出有限非分歧条件，离开 2 的 layer ramification 另有证明 |
| $S,T$ 不交；$T$ smoothing | $T=\{q\},q\nmid2$；所有 $r\in q$ 满足 $[F:\mathbb Q]+1<r$ |
| $\mathfrak p\notin S\cup T$ 完全分裂；$P\mid\mathfrak p$ | $p\nmid2,p\ne q$；`P.below F=p`；稳定子平凡，实际 adapter 中另证 `hsplit` |
| $w\nmid p$ 时 $|u|_w=1$，含复 place | 所有不在 $p$ 上的有限 place valuation 为 1；所有 $H\to\mathbb C$ 嵌入绝对值为 1 |
| $\sum_{\sigma\in G}\chi(\sigma)\operatorname{ord}_{\sigma^{-1}P}(u)=L_{S,T}(\chi,0)$ | 同一逆平移；`ordAt = −WithZero.log(valuation)`；右端含完整 depletion/smoothing，用的不是 $\chi^{-1}$ |
| $u\equiv1\pmod{q\mathcal O_H}$ | 每个 $w\mid q$ 上 `valuation(u−1)<1` |

平凡 character 没有遗漏：dyadic depletion 含 $1-1=0$，`DyadicEvenVanishing.sum_theta_eq_zero` 给 LHS 相应零值。后续只使用单位 divisor 是丢弃不需要的结论，而不是削弱外部公理。正文用 DKSW Thm 1.2、Lean 改走 Thm 1.1 单位 divisor，这是路线差异，不是自动判定的缺环。

### 5.2 DK Thm 1.3

`DasguptaKakdeLiteral.lean` 的声明保留：

- 全 $\mathbb Q/\mathbb Z$-Pontryagin 对偶而非原类群；
- contragredient 作用 $f\mapsto f\circ(g^{-1}\cdot-)$；
- $\mathbb Z[1/2][G]/(1+c)$；
- Stickelberger 字的 involution $\Theta^\#$；
- 真正的第零 Fitting 理想。

再经已写出的 full-dual $\to$ cyclic presentation adapter 接到主线。没有发现 $S,T$、对偶、符号或单位条件错配；但未独立复核其 99 页证明或正式排版 PDF 的逐字差异。

### 5.3 Averaged Colmez

YZ Thm 1.1 printed p.535：
$$\frac1{2^g}\sum_\Phi h(\Phi)
=-\frac12\frac{L_f'(0,\eta)}{L_f(0,\eta)}
 -\frac14\log(d_{E/F}d_F).$$

Lean 对任何 `BottomCMModelFamily` 量化。该结构包含实际 abelian scheme、光滑维数、最大阶作用、CM Lie 特征多项式和真实 Faltings height，不是任意 $\Phi\mapsto\mathbb R$ 函数。$|disc(P.F)|/|disc(k)|$ 由判别式塔公式对应 $d_{E/F}d_F$。

AGHMP p.392 多出的 $-\frac d2\log(2\pi)$ 是度规差；换回 YZ/Axiom 度规后相同。Lean 的 period datum 使用 $\kappa^g=\pi^g/\operatorname{covol}\Lambda$，dual Lie 度规与 YZ 的 $(2\pi)^{-g}\int|\alpha\wedge\bar\alpha|$ 相符；$-\deg Lie$ 经 $\det Lie\simeq\omega^{-1}$ 给正确高度符号。

2023 erratum 修复原 Thm 2.7 对 Néron 模型正合性的误用，增加 different-kernel 图条件并恢复 main results 所需实例；平均公式陈述没有被撤回。Axiom 另用 Thm 2.2/Cor 2.6，位于出错定理之前，不调用其证明。平均到单值仍另需 Galois 传递与高度共轭不变，不能把 canonical model 的这些后续证明标作 YZ 文献本身。

## 6. BDF 阈值 $200440$：严格解决了什么

### 6.1 原判据

BDF 作者稿 p.3 的 Thm 1.1 对普通理想类群非平凡特征的 Hecke $L$-函数假设 RH。若
$$\sum_{N\mathfrak p^m<T}\frac{\log N\mathfrak p}{N\mathfrak p^{m/2}}
 \left(1-\frac{\log(N\mathfrak p^m)}{\log T}\right)
>\frac12\log\Delta_K-1.9n-0.785r_1+
 \frac{2.468n+1.832r_1}{\log T},$$
则 $N\mathfrak p<T$ 的全部素理想类生成 $\mathrm{Cl}(K)$。

这里的和包括所有素理想幂；全体普通类特征与 KSW 只需二次特征的假设不能混写。作者稿同页明确没有通用 $12(\log\Delta)^2$ 改进，Thm 4.3 甚至给固定次数时 $T(K)/(\log\Delta)^2\to\infty$。因此 $2(\log D)^2$ 不能被当作生成定理。

作者稿 p.8 的计算形式是
$$D(K)=\log\Delta_K-n(\gamma+\log(8\pi))-\frac{r_1\pi}{2},$$
$$S(T)=-\frac{nc_1+r_1c_2}{\log T}
 +2\sum_{N\mathfrak p^m<T}\frac{\log N\mathfrak p}{N\mathfrak p^{m/2}}
 \left(1-\frac{\log(N\mathfrak p^m)}{\log T}\right),$$
其中 $c_1=\pi^2/2,c_2=4C$，$C$ 是 Catalan 常数。K28 有 $n=r_1=3$。

### 6.2 判别式及求值

KSW v1 p.8 固定 polynomial，并陈述其 discriminant 等于 maximal-order discriminant。本地精确整数重算给出 138 位值及
$$\log D=316.575371628439764139781229973615\ldots,$$
$$2(\log D)^2=200439.931843369488724688029255\ldots,$$
$$12(\log D)^2=1202639.591060216932348128\ldots.$$

后者解释 KSW 的 $1,202,639$，不是 BDF 数值。本轮直接按模素数分裂枚举素理想范数，四个分歧点 $2,17,19,48463$ 单独处理，其余未处理分歧触发 error。$5,7,11,13$ 的首系数消失用齐次化的无穷远因子处理。

复跑结果：

- 33,053 个有理素数 $p\le200440$ 上方的素理想记录（包括范数大于阈值者）；
- 18,106 个范数不超过 $200440$ 的素理想；
- 18,300 个 BDF 求和项；
- 70 位 `mpmath.iv` 路径的完整区间下端点为
  $$0.1043537788500273131331202241630929999948923537264\ldots>0,$$
  上端点为 $0.1043537788500273131331202241630929999948923537265\ldots$；
- 另一条 200-bit 自包含路径下界为
  $$0.1043537788500273131331202241630929966\ldots>0.$$

所以，**BDF 数值障碍已经由原来的文献报告升级为可重放的区间算术收据**。它仍不是 Lean kernel theorem，也依赖所写的整数分裂字典与区间实现；本次未运行 `nfinit`/`bnfinit` 作为证明。某成员尝试过一条不用的 `nfinit` 路径，120 秒超时无输出，没有使用其任何结果。

### 6.3 $200439$、$200440$ 与生成商

$$200439=3^2\cdot22271,\qquad200440=2^3\cdot5\cdot5011.$$

素理想范数必为素数幂，这两个数都不是素数幂，故逐集合有
$$\{N\mathfrak p<200439\}=\{N\mathfrak p<200440\}
 =\{N\mathfrak p\le200440\}.$$

若 $\chi$ 是破坏商生成的二次理想类特征，类域论给出 all-place unramified quadratic $L/K$，且 $\zeta_L=\zeta_KL(s,\chi)$。由 K28 与这些 $L$ 的 Dedekind GRH，得到所需 $L(s,\chi)$ RH；BDF/Weil 其余证明不变。故数值判据给出所需 $\mathrm{Cl}/\mathrm{Cl}^2$ generation。三次域还可只保留一次素理想：三次素理想自动主，二次素理想与同一有理素数下的一次素理想类互为逆。

**准确结论：** Axiom 可实质替换 KSW 原来的 totally-real Dedekind GRH 假设，$200440$ 的完整 BDF 数值判据也已独立区间核验。但“仅二次扩张”的条件只给 $\mathrm{Cl}/\mathrm{Cl}^2$；全 $\mathrm{Cl}$ 需保留全部普通类特征版本。

## 7. Elkies28：公开脚本和仍未重放的部分

固定 `VerifyRank28.mag`：

- l.19 计算 `GB:=GRHBound(OK)`；
- l.75–81 对每个 $\beta=a+b\alpha$ 断言实际主理想等式；
- l.88–99 找零列，取最小范数 `m`，打印后删除零列；
- l.101–104 计算并断言 nullity 为 20。

l.19 之后 `GB` 再未出现；没有 `assert m >= GB`，仓库也没有保留该 `m` 的运行日志。论文 pp.9–10 说所有被删素理想都高于 Belabas bound，这是文献收据，**但不是脚本自包含的自动通过/失败证书**。

若最终 factor base $\mathcal P$ 真生成，主理想关系集 $R$ 给出满射
$$\mathbb Z^{\mathcal P}/R\twoheadrightarrow\mathrm{Cl}(K),$$
才有
$$\dim_{\mathbb F_2}\mathrm{Cl}(K)[2]\le
 \operatorname{nullity}_{\mathbb F_2}M.$$

否则零空间只约束由现存列生成的子群。由此：

- generation + 真实主理想关系 + nullity 20 $\Rightarrow\dim\mathrm{Cl}(K_{28})[2]\le20$；
- 再配 Brumer–Kramer $u=2,n=6$、Elkies 的 28 个独立点及无扭结论，才是条件化 Mordell–Weil rank=28；
- 这些对象本次没有全部重放，因此不声称独立获得 K28 2-rank=20 或 Elkies28；
- 解析秩 $\le28$ 另需 Hasse–Weil $L(E_{28},s)$ 的 GRH，不能接到 Dedekind 结果上。

## 8. Proof-status 总表

| 对象 | 原始数学/声明状态 | Lean/计算状态 | 本次实际检查 | 仍不能声称 |
|---|---|---|---|---|
| YZ averaged Colmez | published + 2023 erratum；AGHMP 另有独立 published 证明 | 在 Axiom 中是 external axiom | 精确公式、几何模型、selector、高度归一化、erratum 接口逐项核对 | Lean 已证明 YZ；单个 Colmez 公式 |
| DK Thm 1.3 | published | external axiom | full dual、$\Theta^\#$、minus ring、Fitt 与适配器 | 独立重证其长证明；本机 kernel acceptance |
| DKSW v1 Thm 1.1 | **preprint theorem** | external axiom | 完整假设/单位/character/congruence 对照 | 已期刊审阅；定理已 Lean 化 |
| Axiom 主体 | reported new result；Hexagon preprint v1；内部部分审阅 | 第三方自报完整 build + #print axioms；每端点六公理（三标准+三外部） | 版本、命题、调用图、artifact 完整性、8120 模块静态扫描；未编译 | 外部完整数学 review；standard-axioms-only 无条件证明 |
| `q=1` L-字典 | 经典 Hecke/Dedekind 识别 | 固定项目源码 definitions/proof fragments | 展开 character、principal multiplier、zeta 与 residue 对接 | 任意模数的 norm twist 都是 zeta |
| 开临界带 GRH | Cor 1.2/Thm 5.7 的普通数学推论 | App. A.4 明确不在七条端点内 | 逐因子反射及端点检查 | Kernel 已验收完整开带 GRH |
| Cureton–Thorner | reported quasi-RH | 第三方 #print axioms 对两个库端点只列三标准公理 | p.3/p.8 检查 | $\Re s>1/2$、边界或临界带 GRH |
| Alpöge RH/Dirichlet GRH | Lean FRO/Mathlib 与 MIT 的多 checker 证据 | 强，非本项目重跑 | 核对五条命题及 Scope | 一般 Dedekind/Hecke/非 abelian ERH |
| BDF finite inequality at $T=200440$ | published theorem 的数值实例 | **本次实际 GP/Python + 两路区间算术** | 精确 discriminant、模分裂、18,300 项及下界均为正 | 通用 $2(\log D)^2$；Lean 数值证书；最小阈值 |
| $N\mathfrak p\le200440$ 生成 $\mathrm{Cl}/\mathrm{Cl}^2$ | BDF/KSW 条件化数学推论 | 本次接口结论，无 Lean theorem | 扩张 totally-real、Dedekind/Hecke 因子和判据均对接 | 无证假设下全 $\mathrm{Cl}$ 或无条件生成 |
| KSW relations/nullity | published/reported computation；公开脚本和数据 | 本次未运行 Magma、HNF/nullspace | 固定 commit 静态逐行审计；指出缺 `m>=GB` 自动断言 | 本次独立 2-rank=20、rank=28 完成证书 |
| 全数域 LeftToSolve 目标 | `open`、`solution:null` | 没有提交 `OMA.solution` | live API 与现有 PR 状态 | 从 totally-real 推导所有域 ERH |
| analytic rank | KSW 另引 Hasse–Weil GRH | 不在本审计覆盖内 | 标明旁路 | Dedekind ERH 自动给 Hasse–Weil GRH |

## 9. 可重放文件与未做事项

本目录 `evidence/` 提供：

- `discriminant_and_constants.py` / `.out`；
- `bdf_k28_check.gp` / `.out`；
- `bdf_k28_interval.py` / `.out`（70 位）；
- `bdf-200440-certificate.py` / `.out`（200 bit 的另一实现）。

从本报告目录运行：

```bash
python3 evidence/discriminant_and_constants.py
gp -q evidence/bdf_k28_check.gp
python3 evidence/bdf_k28_interval.py
python3 evidence/bdf-200440-certificate.py
```

这些命令只进行精确三次式判别式、模多项式分裂和有限求和。主协调者实际重跑，输出与成员收据逐字节一致。`evidence/HASHES.txt` 覆盖原 H 方向的代码、输出及 README；可在本目录执行 `sha256sum -c evidence/HASHES.txt`。

各专门报告留存在：

- `.ultramath/smx4es5fw/m4/A-report.md`：主报告/函数方程；
- `.ultramath/smx4es5fw/m2/B-report.md`：L-对象；
- `.ultramath/smx4es5fw/m3/C-Brumer-Stark-audit.md`：Brumer–Stark；
- `.ultramath/smx4es5fw/m8/report.md`：averaged Colmez；
- `.ultramath/smx4es5fw/m5/E-BDF-KSW-Elkies28-audit.md`：BDF/KSW；
- `.ultramath/smx4es5fw/m7/report.md`：下游数值与代码；
- `.ultramath/smx4es5fw/m6/report.md`：独立状态；
- `.ultramath/smx4es5fw/m1/adversarial-interface-audit.md`：对手接口。

**没有做：**本地 Lean 编译或 `#print axioms`；安装/升级工具链；百万行逐行复审；三篇文献完整证明重证；Magma、完整 maximal-order/class-group 搜索、全部主理想 relation 验证、HNF/nullspace；任何 `OMA.solution` 或无条件全数域/rank=28 声明。

## 10. 最小允许结论与下一步

> 在接受 Axiom v1 的 totally-real 报告及其外部文献输入、并完成所指出的语义特化的条件下，主报告与经典函数方程给出 K28 及 Milne all-place 非分歧二次扩张的 Dedekind GRH。结合本次区间核验的 BDF 不等式 $S(200440)>D(K_{28})$，可推出范数 $\le200440$ 的素理想类生成 $\mathrm{Cl}(K_{28})/\mathrm{Cl}(K_{28})^2$，并可缩减为一次素理想。尚须独立的最终 factor-base 完备性收据及 relation/nullity 重放，才能把这一步扩展为独立的 K28 2-rank/Elkies28 计算证明。

若下一步目标是 Elkies28 的完整条件化证明，应优先补**最终 factor-base 覆盖断言 + 同一最终列集合上的 relations/nullity 收据**，而不是开始另一个大型 Lean ERH 项目。若目标是 LeftToSolve 的一般 `ERH.extended_riemann_hypothesis`， totally-real 链条没有覆盖一般非 abelian/非 totally-real 情形，不能用于该精确根目标。
