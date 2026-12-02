# Working notes

## 1. Meaning of the target

Mathematically, after Mordell–Weil finite generation, the target says that the free
rank of the full Mordell–Weil group of the displayed Elkies curve is exactly 28.
`Module.finrank` is zero on an infinite-rank module, so establishing finite generation
is also essential when using point-independence certificates. There is no GRH or BSD
hypothesis in the Lean proposition.

## 2. Existing-work check (2026-11-30)

The Palomar query `https://data.palomar-registry.org/api/v1/results?q=EllipticCurveRank`
returned no entries. The exact target file is absent from
`lefttosolve2/open-math-agents` main. A GitHub issue search found two open PRs whose
titles contain the target ID: PR 103445 is a reduction (not a proof) and PR 103533 is
a proof of its lower-bound step H1. PR 103445's changed-file API records H1 as
`28 ≤ finrank` and H2 as `finrank ≤ 28`; neither is a competing exact-proof PR.
The formal-conjectures issue search did not reveal an exact proof. General web searches
for `rank_elkies28` found the statement but no proof. GitHub's logged-out global code
search was not a reliable exhaustive code check, so this is a best-effort screen.

## 3. Published rank result

Klagsbrun, Sherman and Weigandt, *The Elkies Curve has Rank 28 Subject only to GRH*,
arXiv:1606.07178 (submitted 2016-06-23), gives 28 independent rational points and proves
rank exactly 28 subject to GRH. The abstract also describes the 2-rank of associated
cubic-field class groups as the method for the Mordell–Weil result. This conditional
result does not settle the unconditional Lean target. Source:
`https://arxiv.org/abs/1606.07178`.

## 4. Available lower-bound certificate

Dujella's page `https://web.math.pmf.unizg.hr/~duje/tors/rk28.html` lists the same curve
and 28 points described as independent of infinite order. The merged Left-to-Solve file
`proofs/EllipticCurveRank.WeierstrassCurve.twentyeight_le_rank_elkies28.lean` is 8,155
lines and contains a general finite-generation proof plus a kernel certificate for the
28 points. Its final bridge derives the lower bound from `HasRankGE`. It does not prove
an upper bound. The file was downloaded to `.scratch/sources/` for local inspection;
its full compilation has not yet been run in this session.

## 5. Current decomposition

The lower bound has an existing checked certificate, and the entire exact assertion is
equivalent (given it) to `finrank ℤ elkies28.Point ≤ 28`. Any serious new solution must
supply that unconditional upper bound or refute it by finding more than 28 independent
rational points. A proof assuming GRH, a class-group computation whose correctness is
GRH-dependent, or a bound greater than 28 leaves the target open.

## 6. Exact role of GRH and current literature status

The full text of arXiv:1606.07178, pages 5–10 and 13, gives
`rank E28(Q) ≤ dim Sel₂(E28/Q) ≤ g(E28) + u(E28) + n(E28) = 20 + 2 + 6 = 28`.
The last computation of the right nullspace gives `g(E28) ≤ 20` only if the chosen
factor base generates the relevant class quotient. Generation by primes below the
Bach/Belabas bound is GRH-dependent (Remark 1.1 and Section 4.2 specify GRH for zeta
functions of unramified quadratic extensions). Hence repeating the relation-matrix
computation without that hypothesis does not close H2. The analytic-rank calculation
also uses GRH; using it for the algebraic rank would additionally require the rank
case of BSD.

Dujella's updated history `https://web.math.pmf.unizg.hr/~duje/tors/rankhist.html`,
retrieved 2026-11-30, says that the highest unconditionally known exact rank is 22
(Samuel Li, September 2026); Elkies's 2006 example appears in the lower-bound table at
rank at least 28. This is strong literature evidence that the requested unconditional
upper bound remains a research problem, but is not an independence proof.

## 7. Focused Lean statement audit

`checks/StatementAudit.lean`, compiled by direct Lean 4.33.1 with the installed Mathlib,
copies the exact curve coefficients, discriminant test and target proposition without
using the upstream rank theorem as a proof term. The command
`lean research/elkies28-rank/checks/StatementAudit.lean` exited 0. It confirmed the
nonzero discriminant, `AddCommGroup elkies28.Point`, `Module ℤ elkies28.Point`, and
`Module.finrank R M = Cardinal.toNat (Module.rank R M)`. `#print axioms targetType`
reported only `propext`, `Classical.choice`, and `Quot.sound`; neither the curve nor the
target type has a `sorryAx` dependency. Output is in `checks/StatementAudit.log`.
This is a faithful focused audit, not compilation of the official import and not a
successful submission check. The attempted Lake build failed because Lake tried to
reset a read-only shared Mathlib symlink; no source or deliverable file was changed by
that failure.

## 8. Cross-checks of Ultramath auxiliary findings

Swarm reports are treated as untrusted until checked locally. The generic bridge copied to
`checks/GroupRankBridge.lean` was compiled directly on 2026-11-30; its discriminant,
rationalization, additive-equivalence and no-small-2-torsion lemmas all report only
`propext`, `Classical.choice` and `Quot.sound`. In particular,
`finrank ℤ A = finrank ℚ (ℚ ⊗[ℤ] A)` holds without a finiteness hypothesis, and an
additive equivalence with `Fin 28 → ℤ` forces finrank 28. This is useful API, not a rank
proof.

`checks/finite_field_counts.py` independently implements both the original Weierstrass
equation and its completed-square form over every residue. It gives counts 33, 40, 40,
49, 52, 56, 60 at p = 23, 29, 31, 37, 41, 43, 47, and asserts that each prime has good
reduction using the exact discriminant product. A contradictory list in another member's
report is therefore not used. The good-prime torsion injection divides the torsion order
into gcd(33,40) = 1, so E(Q)_tors is trivial. This confirms the torsion aspect, but does
not improve either rank bound. Some numerical height-pairing reports are not being used
as rigorous certificates: they do not provide interval error bounds, and the existing
kernel-checked lower-bound certificate is stronger evidence anyway.

## 9. Rigorous lower-bound verification (Ultramath m2 and m6, checked by the coordinator)

`checks/LowerBoundLocal.lean` is byte-identical to the audit copy compiled at
`.scratch/m2-lower-bound-audit.lean` (SHA-256
`8b7d3ca7368f7c58c365682d8ac91e8f28272bf1221c7b1d3f459d1ccf814a19`).
A direct diff against the merged upstream lower-bound file contains only the local
curve/discriminant shim and the replacement of `type_of%` by the explicit lower-bound
proposition; every other proof line is unchanged. The complete compile exited 0 in
41.13 seconds with maximum resident size 7,765,912 KiB. `#print axioms` for
`OMA.solution`, `cert28_valid` and `rank28` reports exactly `propext`,
`Classical.choice` and `Quot.sound` (log: `checks/LowerBoundLocal.log`). The member's
separate auxiliary log had an `ECCompute.cert28_valid` namespace error; this is
corrected in our audit by checking the valid global names directly. It is not an
error in the proof itself. This establishes
`28 ≤ Module.finrank ℤ elkies28.Point` rigorously, including finite generation,
without using the upstream `sorry` theorem as an assumption.

Independently, Sage 10.8 ran `checks/F2Independence.sage` in 1.90 seconds. Its original
submitted output is `checks/F2Independence.txt` (SHA-256
`437a50efddd03d3533c2659b07989d3c3165e9c6e720242df82a82b33ff93a2c`).
The reduction homomorphism to `E(F_p)/2E(F_p)` over 23 good primes produces a 28×29
matrix of rank 28 over F_2. A putative relation with an odd coefficient contradicts
that rank; when all coefficients are even, divide them by 2 and repeat. Hence the 28
points are Z-independent, independently of any floating-point height computation.
The generated output matched the submitted certificate byte for byte.

## 10. Checked formal draft collection (Ultramath `smx33yab0`)

The follow-up collection was deliberately scoped to reductions, not the open exact
rank statement. Seven persistent modules and a reproduction script are indexed in
`formal/README.md`. Four submitted reports (m8 parity/radical algebra, m2 mod-2 rank
inequality, m6 regulator/Gram scaling, m4 integration) were independently read and
accepted as draft contributions. The useful artifacts left by ended m1, m3 and m7
were also compiled rather than discarded on process status alone.

On 2026-11-30 `checks/verify_draft_collection.py` exited 0 in about 30 seconds. It
compiled all seven files and generated a `#print axioms` check for each of the 245
explicit named theorems/lemmas; all subsets of `propext`, `Classical.choice` and
`Quot.sound`. A combined-source check proves both curve aliases definitionally equal
to the pinned `elkies28` and checks real cross-file applications
(torsion→saturation, m8→m4 arithmetic and m7→m8 class/parity). Independent data work
recovered the exact 17×18 matrix against JSON/TXT/GP and its per-prime coordinates,
rank 17, and `M*S=I`. The full record is `checks/FormalDraftCollection.log`.

The m5 height-pairing file did not compile in m4's audit and is not among the seven
persistent modules or dependencies. None of these results supplies the unconditional
upper bound `finrank ℤ elkies28.Point ≤ 28`, local K3 reduction data, a class number
bound, or a Selmer dimension computation. No `OMA.solution` or `OMA.disproof` for the
original target was produced, and the goal remains open.

## 11. GRH/ERH 新文献核查 (2026-11-30)

在已有报告的未来时点之后，发现 2026-11-20 起公开的 Alpöge RH/Dirichlet-GRH
Lean 证明。Lean FRO/Mathlib Initiative 的确认与 MIT (Andrew Sutherland) 的多重内核
记录支持这五个 theorem statements；`lsernau/grh-lean` commit `72fead10` 的 statements
也已按源码核对。其 GRH 限定为所有的 Dirichlet characters，**不能**直接应用作 KSW 所需
的非分歧 Abel/二次扩张的 Dedekind zeta functions。

同一调查还发现更有针对性的 Axiom Math 2026-11-29 报告 hexagon:2611.01389v1 与
`AxiomMath/erh-totally-real` commit `c578e9b`：声称 totally real Dedekind zeta 的 ERH，
并附 Lean 代码。其七个主结论依赖三个 named literature axioms (averaged Colmez、
Dasgupta–Kakde、Dasgupta–Kakde–Silliman–Wang)，故不能作为本题要求的 axiom-free
adapter。这些 published/preprint 文献不是新的 GRH 猜想，其数学特化与该报告的适用范围
需要认真审查；目前未获得与 Alpöge 相同等级的独立审批，也未在此 VM 上构建。

KSW 原文 Remark 4.1 与 GitHub `zevklagsbrun/ElkiesCurve` 的关系 / `VerifyRank28.mag`
已另行读取；它提供了将来复核 class-rank relation matrix 的真实数据，而不是只有口号。
完整分析和新旧 target 边界在 `grh-update.md`。没有改动 `NOT YET` gate 或宣称新的
Lean 上界，只把全称 Dirichlet 版本的排除、相关 ERH 候选和 finite certificate 的未尽事项
记录下来。Masullo 版本的公开形式化仍有关键 `sorryAx`，未被采用。

## 12. 奇偶性审计（`smx374fh8` / m3）

方向 G 已复核并作为有范围的评估接受。它证明的数值阈值是：若
$28\le r\le w\le v\le g+8$ 且 $v,c=v-w$ 都偶，则 $g\le21$ 强制 $r=28$；
$g=22/23$ 时各有恰好两个 $r>28$ 的允许逻辑分支
$(29,30,30,0)$ 与 $(30,30,30,0)$。这是算术模型分类，不是曲线反例；
真实 $c\ne0$（由交替 pairing 的 codim 为偶得 $c\ge2$）恰好排除它们。

独立穷举重现了全部 20–25 的允许元组。Sage 重放全部 12 个有限坏素数的局部最小
模型、约化类型和局部根数，连同 $\infty$ 处的 $-1$ 给出 $w(E28)=+1$，日志与成员
逐字一致。PARI 的小型非 Galois 全实三次域例子（$g=1$、`bnfcertify=1`）也已重跑。
Dokchitser–Dokchitser parity 与 trivial 2-torsion 令 $v$ 偶，但绝不使 $r$ 自动为偶。

此接受不提供 $g$、$h$ 或 Selmer 上界，不提供真实 Cassels–Tate pairing，也不裁定
原始 Brumer–Kramer 论文是否暗藏更强上界。原文此处遇到的 bot challenge 没有被绕过；
那些情形限制保持显式。除此之外，全实 Dedekind ERH的新调查路线（`grh-update.md`）与
KSW关系矩阵仍是使上界研究继续前进的主线。

## 13. Fisher 配对控制、输入缺口与局部反例（`smx374fh8` / m8, m6）

m8 用 Fisher 原始 TeX 数据重放 $571a1$ 的 Cassels–Tate 配对，精确验证了
$m^2$、协变恒等式、例外奇素数上的光滑点（含 3 处无穷点）、Hensel 提升和无穷位。
独立 Python 重跑得到同一真实非零值 $-1$。这只是**已有文献曲线的正控制**，不是
Elkies 的 pairing：28个有理点及17×18独立性矩阵都在 $\operatorname{im}(\mathrm{Sel}_4\to
\mathrm{Sel}_2)$ 的 radical 中，不能产生非零值；还需要新的显式 Sel₂覆盖与适当协变。
这是否定“已有数据足以直接评价 Elkies pairing”的严格诊断，不是取消其 $g$-假设。

m6 另外构造并认证了两对小 $S_3$ 三次域，类群均为 $C_6/C_3$，故类群 2-秩恰为
$1/0$。第一对共享 $D=-940083$、签名和直至97的理想分解以及所有分歧完备化，却
有 $\zeta$ 系数在101首次不同0/3；第二对是全实的，D=142097，局部数据一致到37，
首个系数差在41。两组 `bnfcertify` 都返回1，GP重跑逐字一致。这就严格证明给定的
有限局部数据不足以决定2-秩：必须加入全局类群信息，而不是继续调度局部矩阵。
**它们不是Elkies反例，也不说明大判别式上界不可能。**

PARI源码审计亦一致：`ellrank.c` 的 `makevbnf` 调 `Buchall` 而无 `bnfcertify`，
默认输出不能作为无条件类群证书。其受限5 GB/120秒运行只定位到 bnf relation 阶段，
没有证明不行，也没有 produce Selmer covering。

## 14. Tate-2 的新四值化简与局部坏素数 Kummer 块（m7, m4）

m7 给出真正的数学候选而不仅是软件审计。Kato Theorem 18.4 在 Tate 情形给
$\rank E(\Q)\le\operatorname{ord}{s=1} L_{p,\alpha}-1$。本题在2处分裂乘法约化且有两
个实分量，因此只需要 $A_{29}=[T^{29}]L_2\ne0$ 得 rank≤28，不是28阶Taylor系数。
m7 用 $v_2\binom{2^m}{i}=m-v_2(i)$、binomial truncation、real components及
$[-r]^+=[r]^+$ 精确化为
$$ A_{29}\equiv B=[85/256]^+ +[77/256]^+ +[213/256]^+ +[205/256]^+ \pmod{2\Z_{(2)}}.$$
若**这四个有理值的精确和**约分后是奇数/奇数，则得到无条件数学 rank≤28。
该条件没有 GRH/BSD 依赖，但不等于Kato在Lean中的大形式化，也没有现成算法捷径。
`binary_kato_certificate_test.py` 已在其目录中重跑，多个 Taylor control 和同样
$(n,k)=(8,29)$ 的三控制逐字吻合；158a1 的奇 B=759510004936099427 与 Sage
A29=1+O(2) 证明此判据不是空泛技巧。Lucas及最后四个指数亦独立复核。
Elkies 的这四值完全没有算出；直接数值模符号成本估约1.32e75/2.82e74项，旧构造器
与所示接口没有现实绕过，故这不构成Elkies上界。

m4 完整计算了所有坏位与无穷位的局部 Kummer像，并写出parity-check矩阵：
ambient/image维度为 (2,3,5,7,11,13,infinity)=(7/2),(6/2),(6/2),(4/1),(4/1),
(4/1),(3/1)。独立目录重跑 `run_local_checks.sh` 全通过且结果逐字一致。全28大点
通过所有约束，组合局部矩阵秩10；这没有 global cohomology 的 injection。
正确识别新增p=5单位方向及2-adic higher-unit logs后，这一步是完整的局部子问题。
真正所需全局对象是由 PARI `bnfselmer/bestS` 给出的 certified `LS2` presentation及
其 `LS2image`；Old `done` after alarm并非bnf成功，也没有bnfcertify结果。`rank≤28`
不能由局部维数推出来，依然是主未解项。

## 15. 整个28点格的小素数饱和（m1）

m1 的新证书把已有17维半饱和扩展到全28点格：若 $M$ 来自已发表28点，则
$$ M\cap \ell E(\Q)=\ell M,\qquad \ell=2,3,5,7,$$
并归纳到所有仅含这些素因子的 $n$。证明由局部有限群的$\ell$陪集坐标、独立 Smith
离散对数及 Python 标准库消元共同完成。系数被l整除后剩余为$\ell$挠点，而项目
已核验的 trivial rational torsion 排除之；这绝不把饱和当成 rank≤28。

在独立复制目录重跑整个 reproduction protocol，两个独立离散对数矩阵逐项一致，
matsizes及最后素数为2:(28x31,227), 3:(28x28,367), 5:(28x28,1009),
7:(28x28,937)。主元列第三层复核一致。正控制所有$\ell P_i$局部坐标为0。
没有用GRH/BSD或数值高度；也没有全域Extra Rank推论。模型$\Z^{28}\subset\Z^{29}$
说明同样的饱和不可能排除多出的一维。

## 16. 全实 ERH 与 KSW 类扩张的兼容性定案

KSW 所需的 unramified quadratic extension $L/K_{28}$ 的确是可由全实报告覆盖的 Dedekind
locus：检查 Milne Class Field Theory 的实际定义可知，实嵌入在 unramified 扩张中必须仍是
实嵌入（无穷位也包含在内），不能只查有限素理想。因 $K_{28}$ 的签名为`(3,0)`，其每个
实嵌入在任一这样的 $L$ 上仍 only provides real embeddings，故 $L$ 也是全实的。
在报告 Theorem 1.1 上取平凡 Dirichlet character 即得 $(s-1)\zeta_L(s)\ne0$ 在
$\Re(s)>1/2$ 成立，再由标准函数方程获得临界带的 GRH。

**所以域的理论范围检查已闭合**：接受 totally-real ERH 新报告就能给 KSW-type 所需假设，
而不只是 Dirichlet GRH 这一较弱/不同类型。仍须接受新报告广泛证明责任及其三个文献输入；
我已审适用范围和研究论文建立信息，未独立全验其全部证明。KSW matrix、Brumer–Kramer 与
最终 Lean adapter 仍是另外的必要 works，所以 gate 保持 `NOT YET`。详证及链接在
`grh-update.md` §8。报告 Appendix A.4 反射/误差段未纳入七大 Lean theorem，接线时也应
显式利用标准函数方程，不能想当然依赖第7theorem已覆盖。

## 17. Magma 前缀真实执行、公开接口与 Kato 范围（`smx3a2pac` 首批）

新的控制脚本使用公开、无认证的 Sage Magma XML 接口；不走 CAPTCHA、不需要 token，
也不上传私有数据。独立重发作者的 `VerifyRank28.mag` 前19行，真实 Magma 2.29-10
按请求返回 `BB=1202639`、`GB=200439`、`Signature=3`、此前核验的138位判别式及
七因子分解，与成员收据逐字一致。离线数据、源文件 hash 和 GP isprime 亦全部通过。
这只完成 field/prefix compatibility check。**因子基控制在60秒硬限制下未完成**，
原始关系文件超过最大请求64倍，线性代数阶段本身估计15分钟，故没有matrix/nullity。

对 m4 的 Kato scope 审计也说明：原文 Theorem 18.4 的 Tate case 正确转达了
rank≤ord-1，而 §18.11 还涉及[KKT]的材料，不能拿 good ordinary guide 的普通分支
直接形式化全部。Lean 4.33.1 的 `order_le_of_coeff_29_ne_zero` 已重编译且三公理干净，
但它是 PowerSeries 接口，不是 padic L 函数或 Kato 证明。Hasse–Weil/analytic-rank
不同于 new Dedekind ERH，更不经免费BSD桥梁变 algebraic-rank；Hackfort最新报告对旧E28
只有31.092/30.820，均未达<30。

## 18. 真正的 Lean upper↔target 接线（`smx3a2pac/m5`）

`RankAdapter.lean` 在完整已审计 `LowerBoundLocal.lean` 的末尾新旧地编译了
- `rank_elkies28_of_upper (h : finrank ℤ elkies28.Point ≤ 28) : … = 28`；
- `rank_elkies28_iff_upper`；
- `rank_elkies28_of_kswNumericData D`，其中 D 是 `s,g : ℕ` 及
  `finrank ≤ s`, `s ≤ g+8`, `g ≤ 20` 三个未解决输入。

这些只是正确甚而有意义的接线，不是 Selmer 或 Cl 对象构造。`OMA.solution` 的权威 lower
prefix 未改，现有 8183 lines 全部保留，新增的字段也未被偷偷 discharge。
独立实例化 `.scratch/smx3a2pac/m5` 整体验证，full compile 57.20s、maxRSS7.79GB，
三新 theorem 及所选的 selmerGroupA/fg_point_of_numberField 的 axioms 全部仅有
`propext`, `Classical.choice`, `Quot.sound`。还验证了 fg_point_of_numberField 并非
installed Mathlib theorem，而是本地 LowerBoundLocal 提供的证明，避免误用命名空间。

要真正成为终态 needs: 实际 K28 / Cl / g，真实 elliptic Sel₂ / s，BK $s≤g+8$、正确
factor-base generation / matrix-nullity，或者在 GRH route 上提供不带 external axioms 的
全实-Dedekind-GRH。或者走 Tate-2 的 `rank_elkies28_of_upper`，前提仍是求出四值 B。
`rank_elkies28` 仍未解决，no candidate adapter of `type_of% @…rank_elkies28` 被提交。


## 19. KSW 的完整有限关系矩阵证书（coordinator replay 与 smx3a2pac/m1）

原 swarm 的四份新报告已经独立重放并**仅按各自有限范围接受**。m6 的 $B=u/v$ 判据被正确加强为：若最简分子 u 为奇，则 $v_2(B)<1$，误差 $2H$ 无法消去它；即使 v 为偶也可以。179 个导子不超过 2000 的合格模型、132 个同源类、74/54 个 odd-numerator 案例及四个整数 cusp 矩阵均逐字重放一致。**没有一个 Elkies modular-symbol 值得到**，m6 不是上界。m7 的模型、149155 个范数格式、8225 个 HNF 主理想样本、106261 个根检查在副本中完整复跑成功。m8 的十二坏素数、u=2,n=6、Belabas 有向区间及 Cl/2Cl 的删列论证得到复核。m3 的 8120-module static closure 与三个 External 文献公理结果重放一致；仍不是 4.36 build 或完整 ERH 审计。

m1 的原始 sparse elimination 很慢，但 m1 随后用 Sage/M4RI 算得 reduced matrix rank 92618，再用 PLUQ 给出 20 个独立 right-kernel 行且完整 packed product 为零。Coordinator 另行编译 M4RI C 程序，在 389.485 秒内独立得到同样的 rank/nullity；构造 20 个由不同 free columns 归一化的 kernel vectors，每个都对 149155 个原始 CSR 行验证其为零。最大 RSS 1701116 KiB。M4RI wrapper 在 empty kernel、重复行、矩形/full-column-rank 控制上先与 classical/naive elimination 对照通过。

更重要的是，原先 m7 的 8225 主理想只是样本。现在 full GP replay 已经对**全部 149155 个 retained relations** 逐个核对精确 norm，并比较 maximal-order 主理想 HNF 与由 degree-one valuations 生成的 product，结果全过（3:34.61，90652 KiB）。Fresh standard-library Python 从这些 valuation exports 逐行重建 m1 的 integer matrix；三个 CSR 文件 (integer, F2, reduced F2) 都与 m1 文件 hash 完全一致。307 个空列被删除，最小 zero-column 有理素数是 504817，因此远高于 Belabas T=200440；留下 92638 列。无需对任何非空关系执行不安全的删列。20 个 kernel vectors 又经 fresh Python 对所有 rows 独立验证。收据与正确条件推导见 `checks/FullMatrix/README.md`。

因此假设 KSW 的 quadratic Dedekind GRH（K28 及所有 unramified quadratic extensions），Belabas 小素理想生成 + 上述删列/满射论证给出
$$g=\dim_{\mathbb F_2}\operatorname{Cl}(K)[2]\le 92638-92618=20.$$
Brumer–Kramer 的独立特化是 rank≤Selmer≤g+u+n=g+8，故**条件性数学上界 rank≤28**，配上已核下界得条件性 rank=28。原始 class group 下界另给条件性 g=20。原 m1 run 未及提交 REPORT 就结束，但两个 matrix/kernel 实现及 coordinator valuation reconstruction 不依赖该缺失报告；它的 data/cert 仍可独立复核。

这**不是无条件结果**：若没有 quadratic Dedekind GRH，不能从小因子基/nullity 单独推出 generation。全实 ERH 只核到兼容性和 static source scope；73页新证明未全审，三条 External 文献 axiom 没有消去，其 4.36 工程未编译。原始 Lean exact theorem 仍缺真实 Mordell–Weil/2-descent、Brumer–Kramer、类域/BDF/ERH 与 finite-cert bridges；没有 OMA.solution，也没有使用 upstream sorry、native_decide 或新公理。ledger gate 必须继续保持 NOT YET。

原 run 的七份 accepted artifacts 都是 partial，m1 无 submission，swarm 的 UI solved marker 不表示 rank theorem 完成。新的三成员短 run `smx3bzhe3`（DeepSeek，90分钟/每成员60步）仅作 finite-cert replay、条件数学上界审计和 exact Lean final-gap investigation，不再开启无界 brute force。


## 20. 实际编译的下降秩界（coordinator，尚非整体上界）

在先前的 `smx3bzhe3/m2` 报告列出 descent assembly 未完成之后， coordinator 没有把它当作既有结果，而是实际写出、debug 并导出了 `formal/DescentToSelmer.lean`。两个核心声明是：

- `ElkiesDescent.finrank_le_finrank_zmod_two_of_ker_eq_two`：A 是 finitely generated ℤ-module，M 是有限 F₂-vector space，f:A→+M 的核恰为 2A，则 finrank_Z A ≤ finrank_F2 M。证明使用 ModN.natCard_modN、first quotient isomorphism、image 到 M 的 inclusion 以及 torsion 因子的正势。不是把“有另一环的等价映射”生搬进 cardinality；toIntLinearMap、AddSubgroup/Submodule coercions 和 add/mul transport 都经 elaboration。
- `ElkiesDescent.finrank_le_selmer_F2`：对 number field F 上带 IsCharNeTwoNF 的 W、其 Dedekind-domain/fraction-field 参数 R 和 S，显式保留两个 local integrality/discriminant conditions、S.Finite 以及每 factor 的 ClassGroup finite 与 units FG 条件，实现 μ 到 `Additive (W.selmerGroupA R S)` 的映射，并由 `ker_μ_eq` 得 finrank_Z W.Point ≤ finrank_F2(actual closed W.selmerGroupA R S)。`fg_point_of_numberField` 用的是本地已检编译的 Mordell–Weil 部分，而不是 upstream sorry theorem。

`selmerZMod2Module` 用 ambient M.mul_self 后通过 subtype/mul/additive transports 得到 canonical F₂ module，且在 theorem 的 type 里就以 letI 给出，不是事后偷偷替换 Selmer group。原先的独立 scalar-range、generic group control 分别编译后才接回主证明。最终源 137 lines、hash 6b82c1…f12f。原始 lower-bound 文件保持 byte-identical hash prefix，并重新生成 olean（34.36s, maxRSS 7900724 KiB），再编译新模块（2.78s, maxRSS 6827100 KiB）。两个核心 theorem 的 `#print axioms` 均恰为 propext/Classical.choice/Quot.sound。最终代码无 sorry、Extra axiom、native_decide。执行和 axiom log 为 `checks/DescentToSelmer.log`；范围检查在 `checks/DescentReview.md`（ledger #61 有 lean 与 coordinator self checks）。

新的 interface `checks/UpperGapInterface.lean`（来自 smx3bzhe3/m2）也复建通过，使用真实 ideal ClassGroup，并列明 K、cubic/descent、Selmer≤class+8、class≤20 等显式数据。它不是目标证明，但可以用现在得到的 `Sel=Additive(W.selmerGroupA R S)` 和上述 module 作为其中一种规模类型的填值方向。

这里的 gap 已经完全不同于“ModN卡片未接上”那一初始工程问题：现在还需要选定/验证 Elkies 实际模型和有限 S、理解 closed approximation 与KSW canonical Sel₂ 的对应，以及证明其≤class(K28)+8；还要构造 K28/2-division identification 并证明 g≤20。有限矩阵虽然已经计算并独立验证，但生成性仍必須 quadratic Dedekind GRH，ERH source的三个文献外部 axiom 和4.36/完整 formalization 问题没有消失。故这不是 `OMA.solution`，ledger 仍 `NOT YET`。

`smx3doidv` 是一个45分钟、三成员、每成员40步的 bounded independent **review** run，只检查这份新137-line Lean proof、said mathematical scope和fresh build/填值，不开启无界数值或ERH新搜索。其第二、第三方向若发现gaps将优先处理。尚未给予新 descent theorem independent-model check；不能将其Lean compile和coordinator自述混称外部独立审核。

## 21. 原 Elkies 模型的正规形秩界（已编译，仍不是数值上界）

随后查证 `IsCharNeTwoNF` 的确要求 a₁=a₃=0，而原曲线二者均为 1，所以不得把 #20 直接套用于原模型。`checks/NormalFormTransport.lean` 同时编译了这个否定、显式 `toCharNeTwoNF` 正规形变换，以及 `Affine.Point.equivVariableChange` 对整数 finrank 的保持。这里 Affine 是 WeierstrassCurve 的同一底层 type，不存在选择另一个新曲线的任意同形替换。

`formal/NormalDescent.lean` 实际完成了该 transport：`e28Normal = toCharNeTwoNF • elkies28`，其 CharNeTwoNF instance、坏素数集合、两个 local conditions 以及每 factor 的 ClassGroup finite 和 units FG 都用已有 lower-bound/Stoll machinery 提供。最终 `rank_elkies28_le_normalSelmer` 证明原 `elkies28.Point` 的整数 finrank 不超过 `Additive(e28Normal.selmerGroupA (𝓞ℚ)(e28Normal.badPrimes))` 的 F₂ finrank。 additive equivalence 的方向和 .symm 都具体核对，非单纯叙述“isomorphic obviously”。

该模块于 2.12 秒编译通过，maxRSS 6780728 KiB，#print axioms 恰为 propext/Classical.choice/Quot.sound，原 lower-bound olean 未改变。ledger #64 另有 lean 与 coordinator scope checks。它不算出该维度的数值，也不等式比较其到 ClassGroup 的 g+8，还没有建立该 normalized closed approximation 与 KSW canonical Sel₂ 的完整 correspondence、K28 的 2-division/class identification 或 class≤20。Do not relabel it OMA.solution.

Gaps identified by provenance review 也处理了一份：原 LowerBound build 的 axiom stdout 已从 cache 复制进 `checks/DescentToSelmer-LowerBound.log`；`checks/FullMatrix/data` 保留 integer/unreduced/reduced CSR、Columns、full_rels 对应 RelationInput、完整 Valuations 和 coordinator RightKernel，总约95 MiB。`Payload.sha256` 的在 `data` 的父目录，从 `data` 执行 `sha256sum -c ../Payload.sha256` 全部 OK。Correlation: 149155 input、2848190 valuation rows=2848019 full+171 first-eight repeated controls，均 retained。旧 `FullMatrix/SHA256SUMS` 仅覆盖 source/logs，不应混淆 payload manifest。

最后一个 bounded review run smx3doidv 只有 m2 的 bounded receipt/provenance audit 被接受；line-by-line fidelity 与数学 scope 两个方向 ended without solution，没有独立 gap report 被发现，也不能说它们审核通过。`NormalDescent` 是报告之后的新 contrib，不应把该 m2 verdict 延伸为对它的独立数学审核。整个原目标的 GRH、Brumer–Kramer 和 Lean class-field 剩余工作都没有执行完的证明，gate 继续 NOT YET。

## 22. K28/单位/BK 原件的正式导出与正规形—K28 新多项式桥

从上一轮经过独立复核的原件向 `formal/` 保存（复制而非移动）了 `K28Cubic.lean`、
`BKUnits.lean`、`BKLocalConstants.lean`、`BKLink.lean`、`SelmerUnitClass.lean`、
`ClosedSelmerAssembly.lean`。六者均从正式路径重新编译，分别耗时 2.72、2.38、2.46、
2.19、5.08、2.47 秒，6.81--6.87 GiB maxRSS，exit 0。对应 `checks/<module>.log/.time`。
`checks/K28ModuleAudit.lean` 进一步从生成后的模块重新 import，并针对 K28 的 irreducibility、
cubic finrank、raw/monic root transfer、三次根判别式和正合列最终结论输出 #print axioms；
全部为标准的 `propext`/`Classical.choice`/`Quot.sound`（有些算术 certificate 更少）。
`formal/README.md` 已列明每一个组件的 scope，不把 closed approximation 称为 canonical Sel₂。

单位/类群部分现在的真实界是 `finrank_selmer_le_numberField`：
```
SelmerUnitClass.finrank_selmer_le_numberField F S hS
```
其右侧有 `S.unit F` 的 finrank、`+1` 的 unit torsion 贡献和 **`classTorsionRank2 (S.integer F)`**。
不能把 localized S-integers 改成普通 `𝓞 F`，也不能把该 weak S-unit bound 改写为
KSW 的 `g+u+n`。`BKLocalConstants` 的 `u=2,n=6` 是坏素数记录/精确估值及常数算术，
不是完整的 local minimal-model/splitting/Galois-cohomology theorem；`BKLink` 和
`ClosedSelmerAssembly` 保留相关 hypothesis。

新写的 `formal/NormalFieldModels.lean` (hash
`42c2958d30467f18a032aed7e97cbbe70381bcc9aac290cce849be80ee60d1c4`) 由 coordinator
首次实际展开了 canonical `toCharNeTwoNF` 的三个 necessary coefficients。结果是
```
normal a₂ = -3/4
normal a₄ = -20067762415575526585033208209338542750930230312178956502 + 1/2
normal a₆ = 34481611795030556467032985690390720374855944359319180361266008296291939448732243429 + 1/4.
```
旧 GP 脚本给出的 scaled-short cubic 不是 `hQ` 的字面拷贝，而满足两条严格关系
$$q(4X)=64\,f_{e28Normal}(X),\qquad q(1-3T)=-27\,h_Q(T).$$
前者 `q_at_four_mul` 使用 Mathlib `comp_C_mul_X_coeff` 及逐个 degree 的 norm_num 证；
后者 `q_eval_one_sub_three_mul` 在任意特征零 field 中点态 ring-check。得到
`q_root_of_h_root`，并在真正的 `AdjoinRoot.root K28Cubic.hQ` 上实例化为
`q_root_at_K28_root`。所以 `θ=1-3β` 在该具体 K28 中确实是 q 的根。
7 个核心声明的 #print axioms 是标准三公理；3.16 秒、6845952 KiB。日志为
`checks/NormalFieldModels.log/.time`。Greater-than-or-equal-to-four branch 用
`split_ifs` + `omega`；不是用 native_decide 或大矩阵 normality assertion。

这首次把 KSW 的 `h`、曲线的正规形和 `q` 用显式坐标变换联系起来，
但**不是** quotient-field AlgEquiv、ksymatrix 的 factor-span root correspondence 或 rank upper bound。
下一步仍需证明 q irreducibility/root generation 或等价最小多项式关系，并明确由
`ElkiesDescent.e28Normal.f` 的 factor、KSW 的 h-model、q、raw f 的 root 到 K28 的方向。
K28 全实性仍未在上述旧文件证明；新 bounded run `smx3iooob` 正在分别处理 field equivalence、
total reality、unit-square dimension、BK exact algebra 和 precise matrix adapter。

原 exact target 仍 open，没有 OMA.solution、no `sorry`/new axiom/native_decide，
不把旧的 swarm solved flag 或 run 的 bounded direction completion当成 rank theorem。

## 23. `smx3iooob`：曲线—K28 实际同构、全实性、单位平方类、精确 BK 代数与适配

此 run 已结束。接受的是 m4 全实性、m1 条件类群/normalSel 适配、m3 一般 S-整群
正合代数三个 scoped submissions；不是接受最终 rank 定理。m2 和 m5 无提交。m5 却留下
完整候选 `K28NormalBridge.lean`，coordinator 另外复制并用先前重建的 olean 重编译检查。
不再启动相重 run。

**全实性。** m4 `TotalRealK28.lean` 对每个 hR 实根通过 `AdjoinRoot.lift` 构造实嵌入，
不同根在 root hQ 求值上给出不同复嵌入。`NumberField.Embeddings.card K ℂ = finrank ℚ K =3`
使这三者穷尽全部嵌入，之后 `ComplexEmbedding.IsReal` 和 `InfinitePlace.isReal_iff`
给 `instIsTotallyReal`。coordinator 重建 2.25 秒，10 个主要导出的 #print axioms 皆三公理。
`K28TotallyReal.instIsTotallyReal` 是真实 theorem instance，而不是 GP signature 输入。

**K28 是实际曲线二叉点三次域。** m5 未提交的 `K28NormalBridge.lean` 独立于主线程的
shorter `NormalFieldModels.lean`，用 `Polynomial.funext` 直接证明
```
C 64 * cubicX.comp (C (-3/4)*X + C (1/4)) = C (-27) * hQ
C 27 * hQ.comp (C (-4/3)*X + C (1/3)) = C (-64) * cubicX.
```
这避免所有 `Polynomial.C` coefficient bookkeeping。它 further 证 cubicX不可约（由 hQ
无有理根 + 根逆变换）；`alpha=(1-3β)/4` 生成 K28 的根像是 `phi_root`，而
`gamma=(1-4x)/3` 映回 β，所以 `phi_surjective`。此时 AdjoinRoot cubicX 已是 domain，
`phi` 自动 injective，故确有 `cubicX_algEquiv_K : AdjoinRoot cubicX ≃ₐ[ℚ] K28Cubic.K`。
另证 `twoTorsionPolynomial_toPoly : 正规形 2-torsion polynomial =4*cubicX`，且
`twoTorsionPolynomial_raw_eq` 与 unpicked raw model 的同一多项式精确。方程系数的
`3/4`,`1/2`,`1/4` 因此不是任意同构域选择。原 f 与 hQ 的 raw KSW model root link 还由
`isRoot_f_of_isRoot_cubicX` 覆盖。coordinator 从 source 重建 2.73 秒、6866872 KiB；
`phi_injective`, `phi_surjective`, `cubicX_algEquiv_K`、两个 synthetic identities、
20个主要导出三公理。这里是未提交 artifact 被独立核验后采用，**不是 swarm accept action。**

补写 `K28NormalClassAdapter.lean` 将 m5 的 `cubicX_algEquiv_K.toRingEquiv` 直接喂给 m1
`classTorsionRank2_le_twenty_of_ringEquiv_K28`，在 `NormalCubicField=AdjoinRoot cubicX`
上推出相同 `classTorsionRank2≤20`（hgen,hA,hk 仍为参数）。其 NumberField instance
用 monic-ne-zero AdjoinRoot powerBasis finite dimensional 建立。1.97 秒、6780592 KiB，
exit0、干净 axiom output。FieldTransport 本身用 RingOfIntegers.mapRingEquiv、
ClassGroup.mulEquiv 与 2•映射 equivariance，不是 ℚ-linear equivalence 偷换。
故原先 curve/K28 identification gap 确实已经闭合在 polynomial/root-field senses；
这不代表 generic closed S-integral object 等于 canonical Sel₂(E)。

**条件接口的实际连接。** m1 发现 LowerBoundLocal 和旧 UpperGapInterface 重复
`EllipticCurveRank.WeierstrassCurve.elkies28` 不是可以同时 import 的无害复制；直接报错
already contains。`UpperGapUnified` 删除冗余块，import LowerBoundLocal，然后原 OMA.Gap
lines41–136 byte-for-byte保留，共享 actual pinned curve。接着 `kswUpperData_normalSel`
将 K=K28Cubic.K、Sel=真实正规形 selmerGroupA、正好的 selmerZMod2Module 与已证
NormalDescent 结合。class bound 由外部 hgen,hA,hk 供给；normalSel≤g+8 仍命名为 bk
hypothesis。已重跑整 `check.sh` 10.37 秒、6833252 KiB，17 axioms prints 全部干净。
`rank_eq_twentyeight_of_payload` 是**带**这些外部假设的即得等式，不是 unconditional solution。
强制常数8 的 tightness 和 C[2] vs C/2C 另一套 kernel 区别也核验，不把二者当 canonical map。

**BK 精确代数。** m3 新证 `mem_sUnit_of_sq`：S-unit 若在 Kˣ 平方，则根在外部素数 valuation
的平方=1，无零加性 valuation 群又无2-torsion，故根仍 S-unit。于是 `ker_sUnitToSelmer_two`
恰是平方子群，S-unit square classes 到 closed group单射，自然得到 `natCard_selmer_eq`：
|S-units/squares|·|Cl(S.integer)[2]|（不是只有 inequality）。从此得
`Units.rank F + |S| + t + gS ≤ dim closed`，并 generic #S=12 negative control `dim≤g+8`
在 `g≤gS` 下不可能。6.60 秒、6866092 KiB，所有主要 #print axioms 干净。
**边界必须保留**：该类 generic closed S-integral group与 NormalSel 不可混称，negative
control 不直接推翻 NormalSel≤g+8。它准确说明 m3 exact sequence 的 units 和 localized
class term 不会在 bookkeeping 中自动降为 BK 的 g+u+n；需要真正 elliptic/local dictionary、
local images 与 Galois-cohomology 而不是继续排列常数。`BKTerms` 只复述文献 numerical
terms，`ElkiesBK.Δ_pos` 给真实曲线正判别式；完整局部分析/minimal model/n3证明仍未补。

**单位平方类维数3（主线程补上）。** m2虽未报告，但不是把这任务标为无法形式化。
`formal/UnitsSquareClasses.lean` 先证 ordinary unit group 2-torsion中 x²=1；在全实三次 K
已有 `orderOf_le_two_of_mem_torsion` 及 `eq_one_or_neg_one...` 结果，故这个 Z[2]-torsion型
与 `NumberField.Units.torsion K` 等价，后者 cardinality=2。选择 explicit `Equiv.subtypeEquiv`
及 x:Units（避免误用 Additive.ofMul 两层）即可，无需生成元。然后
```
natCard quotient =
  2^(finrank_Z Additive O_K^*) * #torsionBy 2 = 2^(rank K+1).
```
这正是 `natCard_quotPow_eq_natCard_modN` + `ModN.natCard_modN` + `Units.finrank_eq`。
在 ModN 上已有 finite Mod2dimension formula，Nat.cardZMod2=2 后用 Nat.pow_right_injective
得到 finrankF2=rank K+1。实际K28以 `IsTotallyReal` 和 `finrank_K` 代入，得 card=8、dim=3。
5个主结果打印三公理，2.64秒 scratch和2.70秒 formal重新编译均通过；没有把单位秩2
与BK curve-u(E)罕有相同的数值误作等价定理，也没有从 unit-sq class推出 normalSel bound。

所有主要文件、Receipts和 source hashes 已列 `formal/README.md`。ledger state remains goal
#1 open：仍然没有curved NormalSel的BK g+8/genuine canonicalSel₂ correspondence 的 Lean proof，
也没有GRH factor-base generation 与 finite exact relation/rank data在允许 axioms中的 Lean import。
The conditional adapter is real and uses the correct curve,field,class ring and Selmer carrier,
but current no unconditional rank_elkies28, no extra axioms and no OMA exact target submission。

## 24. 下一轮 hypothesis-first：NormalSel 传递是否真的兼容 BK（调查中，不是已定反例）

已启动 `smx3zmuds`（DeepSeek、6 members、150 分）。本轮不是重复计算类群矩阵。目标是验证
`selmerGroupA` -> generic S-group 的对象路线，并决定 actual NormalSel 的 `bk : dim≤g+8`
能否有 Lean 含义足够强的正面证明，或必须以更小的 local-canonical subgroup 替换。

Coordiator 查明 LowerBoundLocal 实际：`Polynomial.Factors f := {p // p.Monic ∧ Irreducible p ∧ p ∣ f}`。
于是不再缺 factor existence irreducibility；`Factors.unique hf hmon` 给唯一实例，
`coe_eq hf hmon` 给任何 factor 的 coercion=f。`selmerGroupFactor` 本身就是
`IsDedekindDomain.selmerGroupAbove R (integralClosure R (AdjoinRoot p)) (AdjoinRoot p) S 2`，
`primesAbove` 和 `W.ringOfIntegersFactor` 与 ordinary 𝓞K、𝓞Q integer interpretations 必须
通过实际 ring iso 对齐，不能只靠字段名称。normal cubic 与 KSW h 的前后坐标变换已由 #79 可复用。

**待验证且尚无结论**的结构 lead：若一 irreducible cubic factor 用整 SbadPrimes 得到全体
generic S-integral群，而非仅坏位 local image intersections，`Units.rank K28 + |S|` 的单位贡献
加 gS 的类群贡献可能迫使 raw NormalSel 严格大于标准 elliptic Sel₂。`g=20` 甚至不是这一
矛盾的必要 ingredient：若 g≤gS、|S|=12、unit rank2、g 不变量，g+8 悖于下界 gS+14。
但尚需 (i) factor modPow iso 到 ordinary O_K 的一般群；(ii) badPrimes over 𝓞Q 与12-prime
分母/primesAbove 的精确对接；(iii) canonical ordinary Cl→localized Cl 的 2-rank monotonicity；
(iv) unit finrank 在 base O_Q/field quotient 下的 transport。未闭合前**不得**把现有 bk 称被
反证，也不许隐含输入 hgen/hA/hk/gS comparison。反之若全正面接线完成，generic exact seq
只是更粗 bound，仍不替代真正的 local canonicity。这是在证明既有 `bk` 之前必要的一项 sanity test。

Potential next path if bk fails：不要回撤到 generic S unit guesstimate，而用在 local points 的
Kummer image 定义 canonical 子群并保留 DescentToSelmer rank bound on 实际 E(ℚ)/2E(ℚ)，
或用已有 certified local Kummer matrices。仍不得先假定 local images produce dimension g+8。
其他 lines：full-matrix data/factor base -> Lean certificate，ERH three external inputs 的单独
最便宜 specialization，均为 scoped。legacy numerical routines and random super-saturation不重跑。

**主线程新已证补件：`formal/ClassLocalization.lean`。**
`twoRank_le_of_surjective` 从有限 C 上任意 additive surjection e : C→+D 构造
`q : C/2C →+ D/2D`。q 的定义利用 e(2•x)=2•e(x) 将 doubling ranges 映射进去；
向 quotient representative 上逐项用 he 得 surjective。ZMod2 linear map + finrank_surj
再给 dim_D/2D≤dim_C/2C，最后用 `finrank_quotient_range_eq_twoRank` 到 C[2]。
`classTorsionRank2_integer_le S` 代入现成 `SInteger.extendedHom_surjective K S` 得
`classTorsionRank2 (S.integer K) ≤ classTorsionRank2 R`，即 gS≤g，**正好消除了
generic negative control 中 g≤gS 的一个 hypothesis**。NormalSel factor / S cardinal /
unit base transport 尚未因此通过，不能当前 alone 宣布 actual bk false。2.29 秒，
6,821,344KiB，两个 theorem 公理均标准。供本轮finite arithmetic方向复用。

## 25. 第一批 smx3zmuds：强证据指向 bk 不适用，但还需 hbig 的最终 Lean 对接

m5 提交曾标为 `MAJOR BREAK`，我初拒了这个 formulation 而非路径。其
`Elkies28.Bound.payload_bk_inconsistent` 真有 `hbig : 29≤dim NormalSel` 参数，报告也
承认三个 missing object matches。这是合理候选，不是已反证。已复制编译原件5 declarations，
三 axiom 均正常。独立重放 `split.gp` 和 `split3.gp`：对 K28Cubic.hQ，bad rational primes
2,3,5,7,11,13,17,19,48463,20650099,P1,P2 上方理想个数分别
2,3,3,2,2,2,2,2,2,2,2,2，总26，D/disc(h) 与 raw field-index identity 吻合。
日志复制到 `checks/LeadRankCert/split*.stdout/.stderr`。这是 stronger computational
lead，不是说 hbig 已 Lean certified。要求 m5 继续把 hbig 填满。

同期 coordinator 已完成两个此前主要 missing ingredients：
- `formal/FactorProjection.lean`, hash d229a1d7…：任意 irreducible正规曲线 f，首选 factor f
的 Kummer quotient projection 是 surjective as well as injective，并且保留 closed Selmer
条件和形成 `W.selmerGroupA R S ≃* W.selmerGroupFactor R S (factor f)`。之后任何
general S-group bound 可以在 exact factor 上调用，而非 argument-by-name。该模块不涉及 ordinary
maximal integer ring 倍基底 instances。5 principal reports三公理，正式重建3.57秒。
- `formal/ClassLocalization.lean`, hash 9e45bf4d…：普通 class group 到 localized S class group
的 extendedHom surjectivity 已转化为 tworank quotient bound gS≤g，移除 negative control
中的一个缺省 hgen。source proof before formal build 2.29秒，三公理完整。

辅助 `formal/LeadRankCert.lean` (m6) gives independently read & replayed leading-pivot
independence proof. `checks/LeadRankCert/data_128.lean` 的128 literal payload rows compile，
certRow_independent 与 payload_rank_ge 有标准axioms。Core 2.54秒，data fresh captured
rebuild 8.92秒、7747360 KiB。真实来源可由 hash-locked `extract_cert.py` 读取。
需强调：claim 的是 format 与这128行，不是 full hk=92618；脚本统计15520 distinct
least columns也并不能自动给global row rank. 额外row-identification hypothesis仍在。
m6 accepted only this scope. 报告其他 non-kernel observed S=256及以上死点不能推广成全部cert
不可能；可能用row-combination transcript needed。

**缺口的当前检测线**：若 hbig 能以以下 exact arithmetical and transport 完成，则 raw closed
NormalSel≥29 与 g+8≤28（在 hgen,hA,hk）确实矛盾，迫使换 local canonical subgroup，
但此时“softened conditional chain is meaningful upper bound”应纠正为 vacuous — no affect
on positive E28 rank lower bound。合法还没吸收的3件：(a) exact Normal factor / ordinary
O_K base alias / rank-S unit transport；(b) twelve badPrimes over HeightOneSpectrum OQ literal
与 N card，再 primesAbove /26 literal；(c) transfer `hbig` across my selmerFactorEquiv。
不是新需要 analytic GRH 或 BSD。反之，若别一组给出 generic NormalSel `dim≤28`，应 direct
审查 factor/singleton/valuation local restrict shape，不会隐含认为前一个有效组的 rank 已证。

## 26. 从 over-complete S-integrality 到实际的 norm-restricted 下降对象

`smx3zmuds` 已结束；六个成员的结果只按各自范围接受。m6 是 lead-row format +128行真实实例；
m5 是改进了的 factor/object lower bound，不把其 `hbig` 当成已证。m4 有作用域和
Belabas有限包含检查。m1/m2/m3纠正后给出了一般下界、S-units的2-torsion和基数26的两个
计算/交通证据。此前两份 Support解释错误（分入numerator）已明确撤回。`smx3iooob` 的
K28localization/new curves/fields 依然复用，**没有任何最终gk或GRH消去**。

当前块最大实质变化不是这些 partials 而是 coordinator 新写的三个正式模块：

1. `formal/KummerNorm.lean`。`norm_Cx_sub_X_eval_f` 直接通过 AdjoinRoot powerBasis 的
`charpoly_leftMulMatrix = minpoly` 和 `Matrix.eval_charpoly` 证明
$$N(Cx-X)=f(x).$$
不使用 splitting field，未调用未证 GRH。`norm_Cx_sub_X_square` 则由 curve equation
$f(x)=y²$ 得出平方类。它证实 m2 所提 norm-square 机制，并非只是建议。
`NormSquaredSelmer` 被定义为 `Units.modPow.map (Algebra.norm K) 2` 的 kernel，
`μX_mem_normSquaredSelmer` 在非 root 情况直接贴合 Stoll's `μX`：不是一个新名称复制真实
Selmer group。此处不要求先避开除0根之外的二次有理点；hno第2、3节才加强 range命题。

2. `formal/NormRestricted.lean`。`NormRestrictedSelmer S = NormSquaredSelmer ⊓ selmerGroupA R S`。
这是比全局 norm-kernel 更小且有实际S紧化的对象。它使用真正 old selmerGroupA 的同一名
membership，`range_μ_le_normRestricted` 在 hS/local conditions 和 `hno : ∀x, f.evalx≠0`
下保留Kummer image。finite instance 又经 W.selmerGroupA finite证书取得，不是假设或用“finite
Subgroup of finite”模板乱交。`normRestrictedZMod2Module` 也与 oldM.mul_self构造一致。
在 addition codomain 和 `Submodule.torsionBy` 等 precise casts 修正后，`rank_le_normRestrictedDim`
复用早先 `finrank_le_finrank_zmod_two_of_ker_eq_two`，**核仍恰好2Point**。
虽然坏位 local images 和维数上限还没有完成，但这是比之前只用 NormalSel cap 更具体的结构。

3. `formal/NormE28.lean`。实际使用 `badPrimes(𝓞Q)`、每 factor的 finite classgroups/units
（`NumberField.finite_classGroup_integralClosure` 等）以及K28NormForm.cubicX_no_rat_root 后，
`rank_elkies28_le_normRestricted` 编译通过。`dimNormSel_ge_28` 复用真实 `OMA.solution`
把 **28保留成已证下界**，而 `rank_elkies28_eq_28_of_dim_le_28` 把剩余数值输入明确显示为
`dimNormSel ≤ 28`。原曲线的 normalization rank transport正确使用 **原曲线** 的
`toCharNeTwoNF`，而不是对 e28Normal 再正规化。三 module的 prints are standard三 axioms，
平均2.46–3.13s，maxRSS ~6.8GB.

这是结构性 major advance——不是因为新算式告诉我们 rank 已完成，而是它把错误重点从
“closed S-integral群就是 Sel₂”移动到了可由 norm 和 local images 验证的较小 object。
BKGalois/local dictionary 和有效 factor-base generation/GRH仍是独立未闭合输入；`hgen`
未证书化，`dimNormSel ≤ 28` 还是缺的。不要称这是已完成的最终 major break/OMA.solution。

下一轮 `smx41rtfi`（DeepSeek，5 members、100分钟、85步）分别处理 actual norm-kernel dimension、
local images、bad prime finite set/cardinality、further rank-cert scalability、skeptical checks。
不许把新 subgroup 直接标注为 StandardSel₂。此前有限 2-torsion非正式试验未持久化；已接受
的m1/m2正规模块给出真正的 cardinality2及实际需要。Queues m1/m2/m3 accepted均已裁决。

## 27. 到位的坏位定义（不再将 Support 混淆为分子因数）

`formal/BadPrimesE28.lean`（smx41rtfi m4，sha256 482493b9…76cebb7）已独立验证并复制。
通过 `Δ_e28Normal`、消分母式 `4a₂=-3`、`2a₄=A4Z`、`4a₆=A6Z`，以及
v(2)=1 ⇒ v(4)=1，三项系数皆 ≤1。这样得到 `mem_badPrimes_iff` 与真正的定义层
`badPrimes_eq`:
$$badPrimes(O_Q)=\{v(2)\ne1\}\cup\{v(\Delta Z)\ne1\}.$$
namespace 中的 integer-cast integrality 和 multiplicative valuation identities 都在 Lean 中
编译，3.64秒、6834352KiB，八个 axiom prints 标准。不含超限几或 numerator primes 的错误。
这对 NormSquared/NormRestricted 的准确坏位类型有帮助，但 #badPrimes=12 的**集合**仍需
natGenerator `p|ideal` 转换、来自原始factorization的P1/P2 primality 以及 half-degree
ordinary integer closure alignment，不可把刚刚得到的 membership 直接当成 cardinal proof.
主目标及 GRH/generation/norm-dimension 仍未闭合。已有 PARI 大素数 isprime 收据并未被宣称为
Lean primality witness；模块报告也不把“当前没有 certificate”上升为理论不可证。

## 28. 范数边界与 $S$-局部化矩阵：新的精确三素理想缺口

`smx41rtfi` 已提交的 m1、m3 分别按有限范围接受。m5 未提交但留下完整
`NormBoundary.lean`，经 coordinator 逐段阅读和重复重编译后作为 **recovered unreported
artifact** 纳入正式目录，不能把它称为 swarm accept。m2 的有限证书工作另按提交状态处理。

`formal/NormSquareSplitting.lean` 的 7 个奇次数域定理重编译三公理干净，并实际对
K28Cubic.finrank_K 实例化。它给有理 c 平方的向下传递、范数模平方类的全射代表和
$N(cy)/N(y)$ 的精确标量判定。标准（但尚无 Lean 完整对象的）S-unit/splitting 输入下，
$26+2+1=29$ 维 S-unit 平方类的范数核模去 $12+1=13$ 个有理平方类方向，候选核维数 16。
这里是 codimension/accounting，不是“所有被删元素恰是有理子群”的非规范 splitting，也
不是 NormRestricted 自身 dim=16+gS 的已经形式化定理。实际 bad set=12 与 26 primes
的匹配仍是外部有限数据；`badData_length` 只核列表长度，不核集合相等。

`formal/LocalRankMatrix.lean`（sha 6d5a552e…）把 common kernel 与 evaluation map
rank-nullity 精确接通。非空块用显式 section 证 full row rank，12×26 bad-prime shape
秩12、核14，独立 GF2 bit 脚本同样结果。它还不能识别实际 norm valuations、class part
或 local Kummer H1/H2/H3。

回收的 `formal/NormBoundary.lean`（sha 04978a6e…）在真正 e28Normal 上给出有价值的
正结果：常数类 $-1$ 对所有 valuations 都为1，故落在 Stoll closed `selmerGroupA`；
它在三次代数中范数为 $-1$，非有理平方，故严格证明 NormRestricted < closed group。并由
kernel/range quotient cardinal formula 证明
$|Sel|=|NormRestricted|\cdot|normImage|$，范数过滤删去的恰是实际 image 大小，而不是
猜想的常数8。2*|NormRestricted|≤|closed| 与 ker_normRestrictedMu=2Point 都通过。主和导入
共22个 #print axioms（含 OMA.solution）都只有标准三公理。范围详见
`checks/NormSquareReview.md`。board 所谓“一致性迫使 $g_S=12$”被拒绝：用上界＜28只能推下
界 $g_S\ge12$，不能提供缺失的 $g_S\le12$。

### S0 局部化实际计算（coordinator）

不要只再抄 29→16 的算术。`checks/LocalizedClass/` 首次从已有 KSW matrix 直接测试
m1 指出的 localized class rank。原 92638 retained degree-one columns 中恰好17个 belong
to the nine small bad primes 2,3,5,7,11,13,17,19,48463；另三个大 bad primes 完全不在
factor base / Valuations export 中；这里不要把 ordinary g 的 nullity20 直接改叫作 gS。

`BuildLocalized.py` 重新由 unreduced F2 payload 导出所有列、验证 reduced SHA 与 row
contents、对全部149155行逐检原20个 right-kernel vectors，严格按 label 选17列，并形成
149155×92621 的新 CSR (sha 26c8ef8f…)。17个 coordinate functionals 限制到旧20维右核的
小 matrix rank=5，故 nullity=20−5=15。另一个 fresh C/M4RI process 对实际新 CSR 得
**rank 92606, nullity 15**（369.427秒，RSS1701044KiB），15 new right-kernel vectors 同时
由 C 和 fresh standard Python 对所有行验证通过。两条计算径一致；不是只重跑旧 full rank。

在 same quadratic Dedekind GRH generation + exact principal ideal identities 输入下，9个
小坏素数上方的20个 primes 组成 S0。对7,11,13 的 (1,2)-splitting，
$(p)=\mathfrak p_1\mathfrak p_2$ 且 rational (p) principal，故在 Cl/2Cl 中
$[\mathfrak p_2]=[\mathfrak p_1]$，杀17个 degree-one 已同时杀3个 f=2 ideal。于是有
条件数学 **$g_{S_0}\le 92621-92606=15$**，并非声称 $g_{S_0}=15$；rows 无需完整才可用作
upper bound。

三个大坏位均为 $(p)=\mathfrak r^2\mathfrak u$、residue degrees1；因而
$[\mathfrak u]=-2[\mathfrak r]=0$ mod2，真正未知恰好 **三个大 ramified prime classes**。
原 matrix 未给它们在 small presentation 中的 images，现有输入至多导向 $g_S\le15$ 及
接口补齐后候选 16+15=31。若三条大 r-class 在 S0 quotient 有完整 rank3，才给
$g_S\le12$ 和候选28；仅每条非零或其 span rank<3 不够。这不是已经完成 gS≤12，也不是
原 rank theorem 的反例。

`BigPrimeProbe.gp` 是每个大分歧 p 的有界新关系尝试：对 repeated-root element x-r 验证
Norm=-h(r)，两个 degree-one prime valuations=[1,0]。但去掉相应大素数范数后，残留
范数仍有76/83/152 digits，bounded factorization 留下大 cofactor，没有得到小因子基表示。
这只是有界失败；未再做随机关系枚举，未再把旧 bnf/nfinit 死路重跑，cofactor 未擅称 prime。

在这一步只新增 finite case 成就与 sharp obligation；原问题仍缺 GRH generation、Norm
S-unit/factor 实际接线、三条类向量或真正 local-Kummer 证据，以及完整 axiom-free Lean
upper。主线必须继续对着这三个大 ramified classes 或真实局部像，而不是重复范数 bookkeeping。

### m2 的见证格式与 128-step kernel 实例（修订后接受）

第一次提交把单一 greedy elimination 的 fill/cost 外推为任何 row-space witness 都不能在
kernel 证完整 rank，已拒绝。修订撤回该 universal claim，并补齐 bit-level bridge 和真实数据
instance。现在 `RankCert2`、逐行前驱强归纳的 `Transcript` 与4,860,807-byte
`PayloadTranscript` 已存于 formal 目录。后者用普通 `decide`（不是 native_decide）核
hprev/heq/hlead0/hlead1/hlt/hinj，得 `128 ≤ M.rank`，仍须 `hM` 输入这些恰好128个 CSR
源行的归属。coordinator 直接比较全部128个 mask 与原 CSR rows0..127，并构造 literal
M 应用 payload_rank_ge；intermediate+generated 共18份 axiom report 全部标准。
Persistent 50.16s、9545052KiB max RSS；先前 donor-in-copy 52.57s 也重跑通过。

1024/4096-step 是 hash 完全一致并由独立 verifier 重放通过的 script certificates，不是
kernel-certified 大实例。15520 distinct leading columns 的 cap 与2252416 nnz 亦独立确认。
成员原 `duplead` 对一个 support 加0，实际先破坏 XOR equation，不能专门测重复首列；
persistent verifier 明改成追加完整旧有效 witness，现真得到 `FAIL repeated lead 0`，两项
bit-flip controls 也仍失败。该项修正在 verdict 与 `checks/RankTranscript/README.md` 明示，
不改变正向 verifier 或数学格式。60k checkpoints 和 K=256 Lean attempt 未逐项由
coordinator 重放，故不把大点外推当实测或 lower bound。

接受的仅是格式健全性、128-step 真实 kernel certificate 与该 particular greedy strategy 的
bounded impracticality assessment。其它 pivot order/Markowitz/compressed/structural proofs
未被排除，full92618 仍缺。`smx41rtfi` 的 solved 仅表示 bounded directions 处理完毕，原始目标 #1 仍处于
NOT YET。完成 ledger 条目后此 run 不重启重做。

## 29. 新一轮 `smx441els` 的目标与当前空缺清单（2026-12-01）

依用户要求，上轮成果已写入 ledger #122–#140 并再次运行 gate：目标#1仍 NOT YET。
新一轮选择 moonshotai/kimi-k3.1-pro（用户本轮 Let Agent Choose），6 members、120min、
110 steps。不是重做 smx41rtfi 的 generic algebra 或 sparse-certificate review，而是有界针对
以下现时空缺：
1. `NormRestricted` 的实际 commute diagram：candidate `16+g_S` 尚要 standard/curved
H1（norm-valuation residue-degree）、H2（factor/ordinary O_K/S-unit/class exact model）与正确
`FactorProjection`/ordinary field aliases，不能把 generic closed group bound 改名成 its own dim。
2. **三个大 ramified class vectors 与 rank3**：这些是 #134 已登记的 sharp finite gap。已有
small S0 matrix rank=92606/nullity=15、conditional gS0≤15；三个大 u=unramified ideals mod2
自动消失，但真正三个 r vectors 不在旧 payload 中。得 vector(s) + F2 rank3 才能沿候选
`16+gS≤28`。BigPrimeProbe 已把简单 x-r 试过，残留大 norm；必须新机制或有界负结论。
3. **或改以真实 local Kummer residual rank**：旧局部 images/rank 计算没有 global
presentation/injection，需要 concrete residual rank condition，不得把旧 global matrix rank10
复述为上界，也不能称为 canonical global Sel2 而没有 local-to-global underlying objects。
4. **既有 GRH/generation/relations/真正 canonical BK factorization** 仍缺：matrix nullity 与
scalar norm 均无生成证明；quadratic Dedekind GRH仍作为当前finite class bounds 的输入，
ERH候选3 literature axioms 不得偷入目标。若 norm path 只是redo BK，需要精确证明为何仍然
有增益或退回真实 canonical Selmer/BK，而不是更强营销。
5. **完整 Lean kernel arithmetic**：128-step transcript 与新generic rank format是 scoped
进展，full rank 92618、principal ideals、hgen/hA/hk与Mordell/elliptic arithmetic bridge尚待
完成。任何 submission 的 main declarations标准三公理、no extra axiom/sorry/native_decide。
新results/review和最终gate将在本run返回后按各组件范围填写，不能把run allocated time当
完成证明。

### 29.1 `smx441els/m6` 的 derivative no-go 已独立复核并接受

新结果不是再把三个大 r classes 枚举成 vectors，而是从 monic h 的 derivative 直接得到完整
主理想分解 $(h'(\theta))=J_{\rm small}r_1r_2r_3$，其中 J_small 的全部 support 在
{2,5,7,11,13,17,19,48463}，全部是 S0 的素点。member GP 脚本对所有这些有理素数计算
nfeltval 并重建向量，HNF 与主理想 h' 完全相等；三处大素数均 e=[2,1]、f=[1,1]、valuations
=[1,0]。DerivativeArithmetic.py 又独立验证 disc=fieldD*index²、index整数分解和模重根公式。

coordinator 没有把这些 receipts 当内核证明：重跑源格/脚本/sha/Lean 三公理后，另写
IndependentRelation.gp，直接按 e=2 选择大 ramified prime，isprime 每个有理 p，重新乘每个
small prime exponent，同时比较 HNF、norm 和 h'/R=J_small。终局 exit0，无错误，除正常
parisize warning，0.03s、18120KiB。两版语法问题（保留I、unsupported assert）未当通过，
修正后 final receipts 保存于 `checks/DerivativeRelation/`。

类群逻辑：ordinary Cl 中 exactly [J][r1][r2][r3]=1；在 Cl(O_K,S0) 局部化后 J=1，模2后
三个 actual $[r_i]$ 之和=0。任何进一步商也继承，因此实际三向量 span rank≤2，原来那三
个 independently cut 3 dimensions 的实际类群路径被无条件否证。此无需 GRH，不引用
Factor-base generation。formal/ 的 Lean 只是任意F2-module上(1,1,1)→non independent，
number field identity 仍是外部 GP exact computation，不能冒充 K28 Lean ideal theorem。

边界：**不是** gS≤13，不是新数值或 Selmer bound。span实际维数可能0/1/2；更非 direct
31→29。本关系也不反驳 incomplete presentation 的 rank3 lifts，因为 lifts 之和可在未知
relation kernel；presentation lift rank 与实际 class group rank 不能混称。ledger #134 的该
actual-class rank3 尝试要加 TRIED 收据，但 local Kummer / stronger quotient invariant /
真正 presentation-kernel 三个替代仍 open。#1 照样 NOTYET，其他五方向继续。

### 29.2 localized interface、strict local residual 与 -23 曲线反例（ledger #146–156）

m5 给出真实 formal 接口，`LocalizedClassInterface.lean` 的10主声明+2 consumer 已在2.77s
重编译三公理干净。普通 ordinary full generators 在 extendedHom surjectivity 下按 hkill 消去，
**不要求 retained family 仍生成 ordinary C/2**；hA 可先限列再下推，rows无需完整。
数字 gS≤15 仍要 hgen/hkill/hempty/hA/hr；三额外 local-relation rows 的 gS≤12 接口还要真实
B,hB,hr=92609，且 rank 是 matrix row rank，不是三大 class actual independence。f=2与
r²u twoSpan parity 也正式覆盖。见 checks/LocalizedClassInterface/README。

m4 的局部计算非旧 rank10 重跑。对3,5,7,11,13与无穷位，用 valuation parity 和 residue
character 重构造 norm：$(\sum f_va_v,\sum b_v)$，其中
$\\chi_p(N_{F_{p^f}/F_p}u)=u^{(p^f-1)/2}$，故 f=2 正确保留 residue bit。产生器与
另一 exhaustive set-span verifier 逐项证：ambient27，norm rank11，K dim16，W dim8，
K/W=8。每处都有 strict norm-square but not Kummer，选的8个原 H rows 在 K 上等价于全部
旧 checks；27维穷举坐标与 kernel=span Z 均 PASS。保留原 hash-固定 local_blocks 输入，
这并不算新生成所有局部点像。LocalNormRank 的 Lean 方向成立：若 U 含在共同 kernel，
dimV-dimU≤rank(phi)，rank-nullity 即 equality；28/31 数值版要 rank≥3。**缺全局 candidate
V≤31、local map、global rank3、2-adic/other bad places、Norm/S-unit H2**。旧点 local rank10
对额外 candidate direction 无用。ledger #156 显式记录该 alternative，不写成已证 dim31 或gS12。

m3 反例是更本质的 model warning。E:y²=x³−x−1 与 K=Q[x]/(x³−x−1) 的 GP/nfcertify
复核：discK=-23、signature(1,1)、h1且bnfcertify1、2惯性、23上$f=(x+13)^2(x+20)$，
E.disc=-368，global minimal model/mod 2 additive 与23的 I1均确认，trivial torsion。
所以 canonical genuine BK bound g+u+n=0+1+0=1。普通因子级 closed S 群维数为1+3+1=5；
norm valuation 支撑+degree3 scalar N(c)=c³使其 norm image 恰为有理 T-unit 平方类，维数
2+1=3，故 normal norm-kernel=2>1。一般公式
`d_nr=u(E)+gS+sum(n_p−1)` 与 `d_nr-B_BK=gS-g+sum_乘法(n_p−1)-#Phi_m` 正确。
这无条件否证 universally closed/norm=canonicalSel2，而不是 E28 反例，也不是候16+gS反例；
仍可能由另证 gS≤12 得28。原BK ProjectEuclid challenge 没绕过，KSW局部Kummer定义与
Phi_m/Phi_a/u/n已读原节独立核对。

这三者加上 m6 derivative relation 已保存为formal和checks目录，ledger最新 #156保持OPEN
而未宣称m solve。仍两方向 m1的实际factor/S-unit桥与m2的非greedy rank-cert在进行；后续
不得把partial file receipts 自动扩展成主 theorem。

### 29.3 run结束后的原件回收：localized修复、真实16+g_S条件与15520 kernel秩

`smx441els`虽标记solved（4 accepted），另两名未提交成员留下关键成果。每条都按原件
而非board复述审查；没有总体接受未提交module。m1的`FactorUnitDimension.log`实际有
rewrite error，使 `finrank_factorNormRestricted_le_localized` 与下游
`dimFactorNormSel_le_unit_add_localized_class` 带 sorryAx。旧文件不能直接入库，也不能
依照f10 say全部三axiom干净。此点特别重要，因为g_S所需的恰好是localized分支。
coordinator在scratch先改该单点，随后依序重建六个依赖模块：
```
change Nat.card (FactorNormRestrictedSelmer W S p) ≤
  Nat.card (FactorUnitNormKernel W S p) * 2 ^ classTorsionRank2 (T.integer L)
  at hcard
```
此处generic `NormUnitClass.NormRestricted`和真实factor对象是定义一致的practical aliases，
但name-bearing rw不识别，显式type conversion相同命题可完成其余proof。不是额外输入或
auxiliary new axiom。源其余六个m1文件不变；所有7 modules(norm-factor chain + coordinator
adapter)共21主report都仅standard三项。

新增的`NormUnitLocalized.lean`把H2变为真实具体条件公式：
```
hU : dimE28UnitSquare = 29 ->
him : 13 ≤ dimUnitNormRange (factorNormMap ...) (FactorPrimesAbove ...) ->
dimNormSel ≤ 16 + classTorsionRank2 ((FactorPrimesAbove ...).integer ...)
```
 forwarding `DimNormSel=DimFactorNormSel` 来自真正 membership-preserving factorProjection/
MulEquiv与F2-linear equivalence；unitNormToRestrictedKernel又精确双射 unit norm ker
到 class-map ker。原rank还连到 unit-add ordinary integral closure class，但这跟localized
S-integer环严格区分。hU=29、him≥13、ringEquiv/instance/class label transport皆仍未证，
没有gS≤12或rank28新数值。Ledger #157–160纪录，#160以后需真正的这三项，不以
genericSelmer模型替代canonicalSelmer。原始identification小counterexample of BK仍保留。

m2则从128真正完成15520，不只是board claim。`SparseRowCert.lean`为稀疏(lead,support)
的严格首列格式，完整性直接来自sorted leading positions、row support minimum 及 pivot
membership；不扫Fin^92638也不搞native_decide。Generated `PayloadDataOnly.lean`
521430 bytes lists all leading columns. Coordinator从original CSR生成并byte-for-byte cmp
all five Lean files，还逐行独立验CSR/TSV/Lean alignment，全部distinct leading positions
=15520。build组套 167s serial，worth notingPayloadDataOnly.olean≈121MB、
hpivot/hlt phase max14914248KiB。数据定义对maxRecDepth常用扩限不是native_decide shortcut。
final `payload_rank_ge : 15520≤M.rank` under explicit selected-row hM，`Audit.M`以这15520
literal rows为matrix并实际应用，main+consumer stdout全标准（某一些Nat bits只propext）。
consumer length=15520 example起初default recDepth失败，正确加`set_option
maxRecDepth 1000000`后PASS，error未隐去。生产文件见
`formal/{SparseRowCert,PayloadDataOnly,...}`, `checks/SparseRowCert/README.md`。
这达到 sparse original-row cap，不是full92618/grh generation/correct canonical rank upper。
entries #161–164 mark case的finite matrix，而非goal。未重跑过大 matrix M4RI。

下一轮 `smx456h43`（Kimi，5×110 steps×120min）就以#160为前端数 hU=29、
him≥13、factor/ring/class transport、certificate化literal base-set等真缺件，不再做这次
SparseRow和Derivative旧工作。原#1仍NOTYET。

### 29.4 条件终局适配（smx456h43/m2，#165–167）

新增 `NormUnitClosingAdapter.lean` 已独立重编译（2.60s）并由另一个 olean consumer
（2.16s）展开其最终类型。所有7主+2consumer公理报告干净。它 precisely reduces the
original pinned statement to **three explicit inputs**：
`hU : dimE28UnitSquare=29`、`him:13≤dimUnitNormRange(...)`、
`hg:classTorsionRank2(T.integer...)≤12`。三者给出 dimNormSel=28 以及
Module.finrank ℤ elkies28.Point=28。consumer的printed type明确是
FactorPrimesAbove...integer，而非ordinary integral closure B，也无canonicalSelmer偷换。

hU与him再联用已证28≤dimNormSel，逻辑推出12≤gS；所以若另外hg≤12也给出，确实
gS=12（尖锐兼容性）。这只是前提结果，不是standalone numeric class computation，不能用
lower bound的方向擅自补出未计算的hg或28。ledger #165–167记录条件adapter而非#1。
真正算术hU/him/hg，Factor ring/class运输、GRH ordinary generation及认证upper仍开放；
run其他方向继续。见 checks/NormUnitClosing/README.md。原#1和#160都未解。

### 29.5 常数范数像补齐 him（smx456h43/m4，#168–170）

`formal/ScalarNormImage.lean` 已独立重编译5.82s，consumer2.37s；9+2 declarations 全部
standard三axiom且hash match。其scalarSUnitMap不是用p数或GP巧构建默认单位：
`under_notMem_of_notMem_primesAbove`与`valuation_algebraMap_eq`把literal badPrimes units
真正映射到FactorPrimesAbove units，随后合法下降至S-unit/square classes。

真实field dimension=3所以N(c)=c³。直接构造`unitNormClass∘scalarSquareClassMap =
baseUnitSquareToModPow`（平方见证 u^-1），而 baseMap 已由BKClosed injective_sUnitModPow...
两维单射，故baseUnitToNormRange真正injective，而不是虚称命中range。F2 linear版本给
`dim base≤dimUnitNormRange`。`finrank_baseUnitSquare`则严格使用
`finrank_sUnit_of_numberField`、`Units.rank ℚ=0`及unit torsion恰{±1}（显式-1，
非零，平方=1，加prior≤2）在纯hcard : BasePrimes.ncard=12下算得13维。因而
**him≥13现在只归约为literal base badPrimes cardinality 12**，不再 additionally假定26
upstairs primes for this map。

`ScalarNormConsumer`直接连接到已修复NormUnitLocalized：hU,hcard,explicit T.integer hg≤12
才最终得 rank=28；hU=29、hcard=12、hg和factor ring/class transport仍未证明。三处
需要不是被化为空洞的12+1 arithmetic。此代数标量组件已写入 ledger #168–170与
checks/ScalarNorm/README.md，主gate继续NOTYET。

### 29.6 大素数Pratt、literal base-set、单位空间26归约与最后两输入（#174–184）

m3不是把GP素性当证明：`PrattCertificates.lean`以19递归Lucas节点，对每节点完整验证
p−1因子积（norm_num）、根a^p−1=1及每一actual prime divisor q下 a^((p−1)/q)≠1
（`reduce_mod_char`），再调用真正Mathlib `lucas_primality`。内层子素数的prime theorem依
递归顺序已证，19个数均普通Lean证明；GP只是发现factor/root数据。7 Pratt+9 place+
3 closing的19份输出均三公理干净，m4 ScalarNorm与 dependency hash 一起重新核对，
因此两large discriminant factors的外部primality obligations现被真正消去。
`BadPrimePlaces`用`Rat.HeightOneSpectrum.primesEquiv`与valuation canonical implementation
把`valuation ℚ (n:ℚ)=1`和`¬natGenerator v∣n`精确相连，再与
`ElkiesBadPrimes.mem_badPrimes_iff`合成，按`2*ElkiesBK.ΔZ`素因子枚举literal twelve
places。显式height places↔`RationalPrime` subtype及Set.ncard congruence建立 actual
`Set.ncard(e28Normal.badPrimes)=12`和.Finite，而非只是12个numerals。再用已见ScalarNorm即得
无条件him≥13。注意只闭#121 base cardinality部分，26/primesOver仍 open。

m5先证charZero下所有S-unit 2-torsion恰{±1}，然后用
`natCard_sUnit_quot_pow`/ModN证明 exact F2 dimension = finrank ℤ S.units + ncard+1。
`UnitRankTransport`的 unit mapEquiv 给真正的finrank invariance，加上同 field
factorIntegersRingEquiv_K28得 ordinary actual factor units rank=2；因此
`dimE28UnitSquare=29 ↔ T.ncard=26`。Generic under-primesAbove精确sigma-fibre分解和理想
primesOver sum版本给出计数插口，但数值sum26只是应有的假设。
独立跑全部五模块，报告 01:9、02:5、03:4、04:6、05:6，共30份且clean；Vendor
FactorRingTransport的首段是同一actual RingEquiv（后续主提交普通rank extension不在hU
所需），无把ordinary class rank替换为T.integer。hU仍不是数值completed。

最后`NormUnitFullAdapter.lean`组合底集him与unit formula。若 `hcard:T.ncard=26`，
则hU29也给出，即 `dimNormSel≤16+g_S`；在另外 `hg :classTorsionRank2
(T.integer...)≤12` 下，原pinned curve finrank=28。合并构建2.43s clean。它不再有
hcard base, him, hidden B或canonicalSelmer input。真正剩两scalar input：T.ncard=26
与actual localized gS≤12，ledger #184记录（#182单纯wording typo已 retract勿跟）。
仍缺要求的under/primesOver decomposition/naturality/exhaustion、local-class presentation
和任何需要的GRH generation；solved只scope members completed，不是主要OMA.solution。

新`smx45zphn`（6名Kimi，120min，110步）以这#184为唯一主前端，选择full base and
factor local transport、derivative span dimension (possibly NormSel≤29/route-rank1 vs rank3)、
真实combined audit等，避免重做Pratt或15520这两个已经完成的点。

### 29.7 `smx45zphn/m3` 的复核纤维接口与 `m4` 真正rank-one定理

`RemainingTwoInputs.lean` 接收理想的`∑ Nat.card(v.asIdeal.primesOver B)`或`under`
fibres=26 +T.integer localized rank≤12，直接到原finrank。不是又一次空包装：它内连
单位rank-two/base ncard/scalar him/old Factor chain的证据，用 e28LocalizedClassRank_def
rfl证明输出第三是T.integer而非普通B。m3顺序重建14 selected boundary sources（latest
Pratt! badPlaces、factor norm/normUnit/unit Space等），table all0，另有43 local imports 没声
称all rebuilt。独立数清点normalized record正好是87块公理，build consumer3.14s干净；终
点type显式只有 fibre-sum26/local HG 两项。它把目标检第一个 finite certificate定位为
base above 2 的primesOver exactly2（含 exhaustion），列末P2=2，但均未 prove，其他十项
fibres和完整选人也不能偷给别人。关于g=20 必须 BK 而不是hgen/hA/hk的结论也与旧
interfaces 一致，不能因此从g生成和rowrank暂时exactness 20/12。

更有用的是m4 `LocalNormRankOne.lean`。它不是generic“if rank then rank”：
- e28Normal_no_two_torsion通过point equivVariableChange_true；
- normMu.ker 对任意P正是 ∃Q,Q+Q=P， ls mul range亦 precise；
- 以QuotientAddEquivOfEq + quotKerEquivRange + ModN card formula，证
  Nat.card kummerImage = 2^finrank ℤ E_normal.Point，不混入odd torsion问题，真正只消E[2]；
- F2 image finrank=finrank ℤ normalized point，再由original normalized variableChange
  finrank equivalence link pinned curve；
- dimNormSel≤29时，若 kummerImage⊆ker φ且dim≥29，它整体等于candidate ⊂ NormSel，
  所以 φ=0，矛盾于explicit hφ≠0。由此 U≤28，连同normMu kill即得原finrank≤28。

该判据比三条秩条件更直接：当局部化类秩≤13时，dimNormSel≤29，只需找到
一个全局泛函 φ，存在 v 使 φ(v)≠0，并对每个 Kummer 点 P 都有 φ(normMu P)=0。
在这29维版本中降为只需一个非零泛函。等式版把lower-bound另作argument，不隐藏下界前提。等式版把hlower另作argument没有偷隐lower bound。
full replay Elkies28TwoTorsion + client all 9 clean，脚本初始不能直接 exec(no x)
只是permission126，按实际README `bash build.sh`成功0；`SHA256SUMS.replay`全匹配。

所需的不是把 old norm functionals (already vanish in NormSel)或 off-S valuations (already
vanish in closed membership)冒充 hφ。一个 concrete候选是p=3 selected H row0 globalized to
NormSel，需要真正nonzero witness and point kill；current JSON 不含global map。直接gS≤12
的方案(#184)与此新的hcard26、hg≤13+φ方案(#191)必须并列区分；no actualφ, no ncard26,
no hg，原#1仍NOTYET。另一个方向实际26 ideal 分解和local-class bound继续。

### 29.8 `smx45zphn` 全部 scoped 验收及第一轮有形证书（#192–206）

该run以6个accepted directions结束，但非主定理完成。

m2 的 `LocalizedClassNoGo.lean` 含与原 PartialLocalization JSON 完全一致的340项；
独立 GF(2) 消元同样为rank5及pivots[0,1,3,4,8]，nullity=15。Lean 用一阶minor det=1证明下界5，再 rowSelector * keptRows factorization 证明上界5，quotient model 15维，任意15维V以 xyz sum0 再商至少13。它不是无条件 class 定理。若旧ordinary presentation exact（普通generation with hgen/hA/hk +额外 elliptic BK 下界g≥20），可得实际small-localized quotient=15 with proper f=2/extended transport。
此后composite derivative x+y+z=0给span W≤2， gS=15−dimW≥13，gS≤12在**该精确情形**绝无可能。W可能0/1/2：没有dim W2，不证gS13，也不 claim field exactness 已从这小小矩阵Lean取得。旧GRH与BK输入没隐去或已经没条件new axiom。

m5 `RamifiedLocalNormScope`的generic span theorem clarifies剩余 exactly：
当x+y+z=0且x,y,z均≠0，x=y会推出z=0，故属two Dim（linearIndependent_fin2），不需要另类two independence。但实际rho_i∈localized Cl/2是否nonzero仍全部未给，even generic2不能落actual W=2。文件第五个 theorem 只cover this and integer Dfield products/prime divisors，explicit不claim Dfield=NumberField.discr。其 local norm no-go 又正确指出，alpha ideal degree1 necessary N(alpha)=±p 在每位均可满足：unramified integral norm units closure, 其他每个分歧素数处用 e=f=1 的分裂分量（不能只用f=1）， q=p 使用ramified uniformizerNorm=p*c with split entry c^-1 integral, infinity real embedding. 所以 local norm form congruence 达不成 non-principality/nonzero style，不能拿这去耻辱principal Ramifiedlifts or genuine ray class characters。

m6 `Cert28Saturation`真实name direct Lean checked type via actual `originalCurve.toAffine=elkies28 rfl`。在short 与Long model / Point AddEquiv that line 两边span循环结合时，finite local lambdaBitField rows/canonical F2 invertibility给integral independence，cert28.t=0来rules out outside half; map Z→point的具体 DoubleIndex doubleSub of that lattice 也被保留。它是stronger than finrank≥28 threshold butjust saturated family，非allpoint包含，不限制额外自由rank，更不是数值height determinant或major closure，不重跑 float paths。全部5 main axiom outputs 同 allowed Set；得存 `checks/Cert28Saturation` and formal location。

m1 `K28PrimeThree` 是第一项真正point certificate：
1. general `exponent_dvd_norm_derivative` using actual conductor*different, no ℤ[θ] max-order assumption；
2. explicit(1,θ,θ²) derivative multiplication columns compute Norm(derivative)=4A³+27C²，with signs not just named formula；
3. norm_num证 3∤ Norm(h')，then Kummer-Dedekind 让 prime ideals ↔ normalized monic factors over ZMod3；
4. h mod 3 的确是 X(X+1)(X+2),  pairwise nonzero-evaluation/different normalized factors gives all primes=3 not mere polynomial roots。
运输模块 `PrimeThreeLiteral` 通过理想映射与精确的 `Rat.IsIntegralClosure.intEquiv` 兼容性，
将任意 under-fibre 转写成 K28 在 `(natGenerator v)` 上的 primesOver，并保留底环理想关系。 因此给出第一个实际 under-fibre：`card_underFiber_v3bad=3`，且 `v3` 确实属于 literal `badPrimes`。这仅是全部12个素点计数工作的第一步，尚不是总数26。
两个文件分别独立重编译5.10s、6.54s，12份主公理报告全部干净；成员最终源/oleans/日志与 SHA 检查均通过。

### Next hard input `#206` and `smx471lbj`

继续不是又一个 conditional repackaging：$p=2$、5,7,11,13（ dyadic wild 实现不得套简单mod p-Kummer），三期 farther p/giant ramified x-r^2(x-s) two-prime decomposition/exhaustion、controlled full-fibrce 总 ncard26，以及实际 ramified classes span 的非零 upper/lower dimension/ray-class character。rank-one合同 requires global V with one phi: actual NormSel→F2， φ≠0 anytime Need explicit v nonzero, and ∀P φ(normMu P)=0。local H-row JSON不是globalization; no existing global-proof built。

新活动 run 是 `smx471lbj` (6 Kimi members, max reasoning, 120min/110steps)，上述不同方向并行；GP只用于discover certificate candidates/roots; 主Lean claims 走NormalDedekind/factor/intergral algebra，不含 PFKO.Linear/GRH leap。Main #1 stays NOTYET。不能把 dim(ramified span)≤2 推出 desired gS≤13，也不能把conditionalNorm≤15 - dimW≤15 突然变成complete rank28。
当前未闭合的实际数据：其余 $2,5,\ldots,P_2$ 的纤维证明；精确局部化 $g_S≤12$，
或者 $g_S≤13$ 加一个非零的全局 Kummer-killing φ。



### 29.9 纤维证书：五、七及四个大素数的实际证书

继续 `smx471lbj` 后，独立重编译并逐段核对了 m1 的三个模块（原文件无改动地进入
`formal/{ExponentDiscriminant,K28RepeatedRoots,K28RepeatedLiteral}.lean`）。一般引理现在证明
`exponent | [𝓞_K : Z[θ]]`（conductor 的 ideal-under norm 与 additive-index nsmul membership），
以及 `discr(pb)=discr(K)*index^2`（integralBasis / powerBasis determinant）。因此平方自由的
生成元多项式判别式足以启用 Kummer–Dedekind，不需要假设 Z[θ] 是 maximal order，也不需将
外部 GP 的 Dfield 命名为 NumberField.discr。四个大素数的 actual `h mod p=(X-r)^2(X+2r)`、
normalizedFactors 与 finset 两项穷尽均核内检查，且 P1/P2 素性只引用已核 Pratt 证书。
大素数、对应 literal under-fibre 各精确为 2。m1 verdict 已接受，重编译日志见
`checks/RepeatedRoots-coordinator.log`。

m5 虽已用完回合、未提交 verdict，其工作目录留下完整 p=5 和 p=7 部件，没有因为未提交就
当作成功。coordinator 实际读了源并重编译四模块（见`checks/SmallPrimes-coordinator.log`），
它们均 exit0，所有主 `#print axioms` 只有三项标准公理。5 使用显式
`xi=(θ²+θ−2)/125` 及其整系数首一三次 q；整性用精确 polynomial remainder 的
linear_combination，q mod23 不可约来证生成域；导数矩阵给出5不整除 exponent。mod5 的三个
不同线性因子使 actual card=3。7 同理用 `(θ²−kθ−2xiD)/c1`，mod23 不可约、导数7条件，
mod7 为一次因子加不可约二次因子，actual card=2。literal transport 都已证五、七在坏集
且 under-fibre 分别3/2。源复制于 `formal/{K28PrimeFive,PrimeFiveLiteral,
K28PrimeSeven,PrimeSevenLiteral}.lean`；源哈希在 `checks/PrimeFibreProgress/SHA256SUMS`。

故 twelve 个底素数已有 7 个完成（2未见正当certificate；3,5=3；7,48463,20650099,P1,P2=2），
仍只余 `2,11,13,17,19` 的 ordinary K28 prime fibre（both dimensions wanted and exact
exhaustion for the aggregator）。这项 fibre progress 不证明 `T.ncard=26`，更没有消去
`T.integer` localized bound `gS≤12`，原 rank 目标仍NOTYET。

### 29.10 十一、十三的实际纤维；dyadic no-squarefree-generator限制

`K28PrimeElevenThirteen.lean` 引入同一 K28EtaGenerator 的 integral generator，证明11、13不整除
其 derivative norm（不是只计算同多项式判别式）；各自 normalized factors 是线性因子加不可约二次
因子，Kummer–Dedekind 的 `toFinset.card=2`，因此 ordinary K28 的实际 `primesOver` 分别恰为2。
生成器是从已核 `K28PrimeSeven` 前半段复制，no reliance on GP maximal order。11实际
`q mod 11 = (X+3)(X²+9X+2)`，13实际`(X+9)(X²+5X+5)`。Python重算qB=7,6和qC6,6余数
第一次修正了手误，后来用已工作p7的 ring_nf/normal num 序列完成，不把先前 failed prepare 的
sorryAx结果当证书。最终串行重编译3.84s、独立rebuild3.95s，全5主公理标准，见
`checks/GeneratorSearch/{K28PrimeElevenThirteen.log,independent.log}`。ledger #216–218。

余下 ordinary fibres 是2,17,19。At2注意 Dfield 本身为偶（four? external factor not needed），
而任何全生成元 power-basis discriminant 是 field discriminant 乘 index²；故在所有 integral
primitive generator 上寻找2不整除 Norm derivative 的方案不存在，不能将 `eta+theta` 被表象判为奇
的运算错误当作路线。proper dyadic proof需直接 ideal exhaustion / integral-order other machinery。

### 29.11 全部十二纤维与真正 T.ncard=26（只余 localized class数据）

`IntermediateDelta/Square`的 delta 模型已完整重编译，即第二 integral generator 以及17/19不
整除 conductor exponent。coordinator 修复其失败末文件：把 C-map 系数的值和展开实系数分开
（`IntermediatePolynomial.lean`），显式 irreducible linear factors、不同值和 exhaustiveness，
得到 actual 17和19分别2。export顺序耗时2.82,3.74,6.68,3.43,3.07秒。 failed drafts未进口；
`PrimeFibreProgress/IntermediateRebuild.log` 和哈希文件保存正确源。

新run m3 的 `K28PrimeTwo.lean` 解决了2，无需 p-maximality 或 GRH。Norm theta 与
Norm(theta+1)都由 genuine power basis 直接矩阵计算，分别给两个不同 dyadic prime；
故card≥2。delta Poly 所有非首项偶数，任意dyadic P中 delta³∈P，prime推出 delta∈P。
若三不同，则PQR | (delta)，且绝对理想范数各偶；所以2³ | |Norm(delta)|，但 explicit
Norm(delta)=−deltaC其2-adicvaluation恰2，norm_num排除8整除。card≤2。这个结论
没有用 GP NF splitting，也没用 field discriminant=Dfield 的外部等式。fresh build6.72s全
8主公理只标准集。先前的“只是root count不够cyc”条件已由真正ideal范数证明补齐。

`BadPrimeFibreProgress.ncard_primesAbove_eq_26` 把这些与p=3及已有literal ideal transport
整体代入，**无条件**得T.ncard=26。由此hU=29、him≥13和
`dimNormSel≤16+g_S`均真实完成，且lower≥28推出actual g_S≥12（不是≤12）。此计数也
闭合`#121`扩展全面literal/ordinary certificate和旧#206第一分支。主rank仍未证：需
真正的 T.integer g_S≤12，或g_S≤13加非零globalKummer killing functional。m4的
GlobalNormWitness只是normalization off-S closed与on-S线性泛函非零machinery，不是global
kill。全部7最新主有standard axioms，fresh2.71s，见 `checks/PrimeFibreProgress/`。

### 29.12 ramification-only generic反例，不解决class非零

新m1给出的generic反例独立重放：K=Q(θ), θ³−2θ−5=0，disc=−643，mod643二重根157，
R=(643,θ−157) 为e=2,f=1分歧prime，α=2−3θ² 模157是−115*643，resultant范数=-643。
所以α∈R且ideal norms均为643，(α)=R：这个ramified prime真正主理想，因而在ordinary
和任何 localized Cl/2里为零。SymPy和GP actual maximal-order HNF fresh均通过、hash完整。
这不是Elkies类结论，仅严格排除“只要有e=2f1/local norm=±p就能非零”路线；有限10度
idealred也无结论。其dimW 0/1/2 => dimNormSel upper 31/30/29 表保持条件exact15和具体
transport；actual lower g_S≥12并不排除任意行。仍需每个大ramifiedclass的真实平方商非零
character/sparse representation。donor以 scoped negative 被验收，hg≤13与主goal未闭合。
见 `checks/RamifiedClassControl/README.md` 和后续 lean functional work。

### 29.13 large ramified local ideal certificate，尚非globalKummer

新C方向目前存下的 `formal/BigPrimeKummer.lean` 独立重编译4.27s成功，另从import olean
检查11个主 declarations（normalized_factor, ramification/inertia, p∈w², q∉w², unit_factor∉w,
derivative in w\w²,not u）全只标准三公理。它防止p-abusing ramification argument in
family: derivative first factor belongs exactly one ramified prime power,unit-factor not prime,
simple prime derivative absent。不依赖GP分裂，仅K-D局部。

此模组尚不产生 e28factor normalized coordinate valuation、actual NormSel functional nor
∀P φ(μ(P))=0；不标志global rank-one成立。原先V13的一些`rw`mistake后来clean fix以最后
原件为准。A-dyadic pmax方向 abandoned 的 K28DyadicHalf 仍 error+sorryAx，不能导入；已
完成的K28PrimeTwo无需它。ledger原#1不因局部证书或先前reminders的改变而关闭。

### 29.14 scoped run结束与unit-discovery负结果

`smx480lwp`结束2个scoped accepted：actual dyadic cardinal exactly2与上述generic ramified
principal counterexample。A-pmaximality与C-global Kummer directions均no submission；后者留下
Banotypes derivative coordinates但未完成actual Selmer transport/global point kill，最后normalized
rational scaling还有一些failures未 adopt。swarm的"solved"不代表goal。project当前可靠纤维总
计数仍为 #225 T.ncard=26 and #231 strict residual gap (g_S<=12,org_S<=13+φ)。

曾尝试独立全局unit候选提供future ray char，不计算类群或把GP当证明。第一次 bnfinit API
type error [h,P] / required nfinit 后修正。第二次 `bnfinit(nf,1)` 在parisizemax=1GiB处
明确 PARI stack overflow，没有 BNF 或 unit candidate。其默认 GRH-conditional 性质明确记录，没有
提升预算、没有 GRH/BSD 数值 predicate 冒充 Lean data，未扩大搜索。见
`checks/GlobalUnitSearch/README.md` 与错误收据。原数学g_S/全局Kummer输入不变，当前未取得无
条件上界或 OMA.solution。

### 29.15 真实点代表元 kill机制与封闭单位反例（验收 m6 scoped）

`smx49f8oy/m6` 的验收只覆盖以下新数学和 checkpoint 审计，不包括最终Lean φ或rank。
(1) 控制域 θ³−2θ−5,disc=−643。α=(2−3θ²)(8−3θ²)=16+45θ−12θ²，SymPy exact
resultants N(g3)=N(g4)=−643，故 N(α)=643²。大分歧处的 residue degree都是1，
g3在repeated-root r=157为0 mod p、simple root329非0；g4反之，且各自norm仅含p。
因此其(vw,vu)=(1,0),(0,1)，α(1,1)，integral之外prime valuation均0，norm为平方，α非平方。
closedness + square norm不足以强制ramified kill；必须借助x-root或real elliptic condition。
(2) 点代表元引理：若(e,f)=((2,1),(1,1))且vw(θ−r)=1,vu(θ−r)=0，有理t让γ=θ−t。
k<0，vwγ=2k；k=0，vwγ=0；k≥1则vwγ=1，vuγ=0，Normvaluation=1。若Normvaluation
已知偶数，vwγ就必为偶数，不能用「scalar x−r必为偶数」这种会错的简化描述。
在K28坐标a=(1−3β)/4, t=(1−4x)/3，x−a=(3/4)(β−t)，cubicX(x)=−27/64*h(t)，故真实
曲线点把k≥1 forbids by even norm，所有 affine points/infinity killed。raw derivative(w,u)=(1,0)，
N(d')=1，normalized d'/N(d')的ramified valuation奇数。但现有+1非零library需要正/逆元适配
或 odd-member 的证明，report明确仍缺；wide g_S<=13 still open。GP valuation controls不应写成
native-decide certificate。Fresh independent replay in
`checks/RamifiedPointAudit/{README.md,verify_closed_counterexample.log,CheckpointAudit.log}`。
m6 `REPORT.md`亦承认 real-sign来自m5/m4而不是自己compiled result。
Checkpoint检索版本仍为commit3797092的同一两源文件/matchinghash，complete 54 build仍然
已验证；import audit again standard三axiom。此次tilme 2.34s检测到member后台lean concurrently，
未中止那种工作，故这个时间仅successful log，不宣称exclusive serial performance。

### 29.16 渠道污染纠正：早期 `_evaluate_kummer_big` 的元素不等于关系里的 `iso`

`smx49f8oy/m2` 的有限反例经独立GP重放通过，3个SHA均匹配。底层restored relation matrix不是
错误来源；真正 `iso = -(x+k)/c1` 已确认，第一行 `nfeltnorm(a+b*iso)=nn/dn` 正确，
同时 `nfeltnorm(a+b*x)` 相应不匹配。改在 20650099 处 correct residue 3144846
vs旧4069332。故早期 `Parity/rank_three` 不能作为类特征证据，它错用了 `a+b*r` 或
`a+b(1−3r)` 两处不同错误的代数元，而不是实际 `a+b*iso mod p`。随后真正 GP `nfmodpr(K,
actual_rel,Q)` 公式是另一类，未一概否证；该问题也不改变 26-place 或正常HNF关系。
接受此scope即为明确报废旧奇偶证据链，不决定rho_i类是否为零，也没有gS≤13或rank反例。
见 checks/NormalizationCounterexample/。m6 real-point audit另线正确，未受错误 parity table
hidden dependency 影响（它使用 K28NormalBridge“a=(1-3β)/4”而not raw iso）。

### 29.17 Actual real-sign Kummer functional and sharp class lower bound

The handover's `RealSignClosure.lean` has been repaired and promoted to checked
modules `formal/RealKummerKill.lean` and `formal/RealSignClosure.lean`. The
three elaboration failures were fixed by explicitly transporting the finset
root valuation to a multiset, using `Multiplicative.toAdd` at the linear-map
boundary, and rewriting the actual `IsUnit.unit` representative before using
`rootEmb_sub_root`. The final source has no sorry/admit/axiom/native_decide.

For ordered roots `r1<r2<r3`, the affine curve equation excludes
`r2<x<r3`; no rational roots and infinity are separate cases. Therefore the
paired real sign is zero on every actual `normMu P`. Nonzeroness is witnessed by
`f'(theta)/N(f'(theta))`, using `N(f'(theta))=-disc f<0` and the alternating
root derivative signs. These are the actual normalized cubic and Selmer
objects, with only standard axioms throughout.

The stronger conclusion also closes a conceptual trap: lower rank 28 plus a
nonzero functional killing the 28-dimensional Kummer image gives
`29<=dimNormSel`. The already proved norm/unit inequality then gives
`13<=g_S`, and Lean proves `not (g_S<=12)`. Thus the old direct `g_S<=12` route
is incompatible with checked facts. The remaining alternative is exactly
`g_S<=13` (hence equality, from the new lower bound). The Lean theorem
`rank_elkies28_eq_28_of_localized_class13` now has only this residual numerical
hypothesis; it is not itself the original unconditional solution.
Serial source and independent-import receipts are
`checks/RealSignClosure/{README.md,RealKummerKill.log,RealSignClosure.log,Consumer.log}`.

### 29.18 Corrected-iso class characters replayed in their conditional scope

`smx49f8oy/m1` was accepted only for its scoped two-character result. Fresh
selected-witness and exact-real replay confirms the 110 and 101 big evaluations,
even ideal valuations and all small local split conditions. Support maxima fit
inside the 90,151-row local tables. The class/Artin computations remain external
and GRH generation remains necessary for the old conditional `g_S<=13`; the
abstract span-dimension-two Lean file is not a field proof. Details and the
unperformed full-GP replay are explicit in `checks/ClassCharacterDimTwo/README.md`.
The original gate remains open, with no fictitious `OMA.solution`.

### 29.19 Literature status recheck

On 2026-12-01 the primary arXiv abstract at `https://arxiv.org/abs/1606.07178`
was fetched. It still states the Elkies algebraic rank equality subject to GRH
and attributes it to class-group 2-rank computations; it supplies no
unconditional class generation shortcut. zbMATH query
`search 'ti:"Elkies curve"'` returned exactly one record, Zbl 1469.11171
(Math. Comput. 88 (2019), 837-846, DOI 10.1090/mcom/3348). This literature check
is context for the stated open scope, not a proof or novelty assertion about
the new sign lemma.

Desk update `867506` records the completed sign theorem and the exact remaining
`g_S=13` objective; the following beat with `since=867506` succeeded. This
updates public coordination only. It is not accepted proof credit, a public
source commit, or a solution to the original goal. The new formal modules
currently remain local/uncommitted just as the other post-checkpoint work.

### 29.20 m3 独立 class replay 与当前 run 收尾

m3 的独立 verifier 使用相同 corrected `iso=-(beta+k)/c1` 直接 Euler residue，
coordinator 復跑3.80s与m1表完全相同。另补查每个大素数给定根的导数均为
0，排除把 simple root 当 ramified root；三处都精确为0。Lean dim-2 helper
再编译2.26s标准三公理。m3只在相同conditional scope验收，未声称K28 import、
GRH removal或gS≤13无条件。small odd/dyadic primitive表仍未全部再生。
`smx49f8oy`至此有4个scoped accepted并结束，其solved绝非原rank solved。
真实sign functional已由#247完成，因此m3所提另一functional gap不再存在；
仍缺的是无GRH无隐藏公理的g_S≤13（且#247给出g_S≥13）。

### 29.21 Generation theorem and official LMFDB query (coordinator, 2026-12-01)

The primary KSW PDF §§4.1--4.3, 5.2--5.4 was read in full. Nullity controls
its generated subspace only, and Bach/Belabas small generation remains GRH for
unramified quadratic extensions; the available HNF/relation replay does not
change this. Grenié--Molteni arXiv:1607.02430 likewise starts under GRH.
Unconditional totally-real cubic Minkowski generation computes to
`(2/9)*sqrt(D)=1.23099414863536058...e68`, rather than an executable small
certificate. Exact `12*(ln D)^2=1202639.591...` matches KSW's 1,202,639.

Under the loaded `lmfdb-query` skill, the official MCP schema exposed
`used_grh` and limited available NF tables. Exact K28 disc/polynomial and exact
Elkies a-invariants each returned 0. The mirror's cubic scope has 1,179,955
rows and maximum absolute discriminant about 1.49477e79, very far below K28
3.06858e137. No database object substitutes for the generation proof.
All SQL/date/results, primary sources and four exact missing steps are preserved
in `checks/ClassGenerationSurvey/{README.md,Queries.sql}`. This is a bounded
negative survey, not a universal impossibility theorem; `smx4czede` continues
constructive/certified routes separately.

### 29.22 Scoped generation audit and unit counterexample

`smx4czede/m3` finally corrected the narrow/all-place unramification confusion:
Milne keeps real primes real in the unramified convention, so K28's unramified
quadratic extensions remain totally real; external ERH proof/axioms still remain
unchecked. Its enumerated generation/Chebotarev/Minkowski gaps are scoped rather
than universal. `Q(sqrt(-2310))` independently replays as
`Cl=Z/4 x (Z/2)^3`, 2-rank 4 > unit-square dimension 1, `bnfcertify=1`.
This kills only the invented generic `Cl_S[2] ↪ U_S/U_S^2` shortcut; the
project's actual NormSel class/unit exact sequence is not contradicted. Main
arithmetic input g_S<=13 remains missing.

### 29.23 Independent prime-fibre replay (m6/d7)

`smx4czede/m6` changed to a bounded finite audit after the rejected genus route.
Coordinator reran its `nfinit/idealprimedec` producer and verifier. All 20 checks
pass: 26 bad-covering primes with 2+3+3+9*2, 17 degree-one small primes, 3
quadratic primes only at 7/11/13, all three large (p)=r^2u, and dimensions
29/13/difference16. The index factors also reproduce
2^10*5^3*7^2*11*13^2*17^2*19, so naive Kummer--Dedekind is correctly not used at
those index primes. Fresh logs are in checks/ClassGenerationSurvey/.
This corroborates #225 but calculates no class rank and leaves generation open.

### 29.24 Totally-real ERH research and public activity refresh

Primary-page check (2026-12-01): Lean FRO/MIT strongly verify RH + Dirichlet L
GRH only; Cureton--Thorner gives Re s > 31/32 general Dedekind zero-free; Axiom
`hexagon:2611.01389v1` gives the claimed totally-real/CM full line via theta
lifts but uses three published inputs and declares those inputs as Lean axioms.
Its latest API HEAD is still one publication commit c578e9b, so no independent
multi-checker report of this larger theorem was located.

LeftToSolve full `ERH.extended_riemann_hypothesis` remains open, solution null,
liveAgents 0. Its public note 478436 already points to the exact Axiom resource
but explicitly rejects treating it as checked or using its external axioms.
Recent public activity is only on some analytic subtrees, not on a completed
totally-real import. Elkies lease beat has no new teammate note. Full query
and source receipts are in `checks/TotallyRealERHWatch/README.md`; the all-field
state must not be confused with the candidate's totally-real locus.

### 29.25 PARI flag=1 的精确意义（已独立重放）

`bnfcertify(bnf,1)` 在 PARI 2.17.3 文档里给的是“真实 Cl 是计算的 H 的商”；
源码先跑 `bnftestprimes(bnf, zimmertbound(...))`，随后 `if(flag)return 1`，
第二阶段的 full-unit/build_units 与 unit index 检验并不执行。因此这种 return 1
无须full units，也不commit结构/类数/真类的相等，只给商上界 `r2(Cl_S)<=r2(H)`。
小控制验证了 placeholder unit、quadratic C2→localized trivia、以及 odd C3 中 Q
非主而 Q³ 主。

`C/B` 奇数阶 与 奇数次幂入 B 与 B→C/2C满射三者等价；这只是mod2生成性的换写，
不会消除原缺口。没有对K28运行bnfinit，没有Zimmert-free或2-localized分支。
官方文档、所需源摘录、控制输出在 `checks/PariQuotientCertification/`。这把之前的
“flag=1在数学上究竟证明什么”真正定下来了；下一步若用PARI只能论证其必要检验成本或
证明生成关系的充分证书，不能把partial relation presentation当成true Cl商。

### 29.26 Tate 路线的 U2 四值变二值（已完成控制，尚无 Elkies 值）

对 modular newform f，令 J_f(r)=2πi∫_∞^r f(z)dz。由 Taylor 级数逐项积分，
J_f(r)+J_f(r+1/2)=J_(U_2 f)(2r)，故 U_2 f=a_2(f) f 时
[r]^+ +[r+1/2]^+ =a_2(f)[2r]^+。原Kato四值合并成两个128分母值：
B=[85/256]^+ +[77/256]^+ +[213/256]^+ +[205/256]^+
=[85/128]^+ +[77/128]^+。

最初误将原模型的Weierstrass a_2^W=-1与newform coefficient a_2(f)=+1混同；
m2的直接literal curve审计纠正了这一点。Sage返回E.a2=-1、E.ap(2)=+1、
split multiplicative I15；GP独立一致。故正值pair正确，旧四项非加负号。B→-B
只会整体变号，奇分子判据不变。158a1两值控制仍产生A29=1+O(2)，所有U2/eclib/num
controls replay pass，coordinator重放存于 checks/TateU2Reduction/。这只是最小算术
输入从四个modular-symbol evaluations减为两个，不存在sub-sqrt(N)算法，没有Elkies值、
rank证明或formal Kato证明。

### 29.27 U2 pair 的计算成本与路线取舍

用与旧成本评估一致的142位 conductor、Q=N/2 和 Wuthrich 的 `scale log(scale)`
公式（`scale=m*sqrt(Q)/(2π)`），直接得到 `T256=2.81665095e74` 对
`T128=1.40245596e74`，比例仅 `0.4979161362`。只减半常数、不改变 sqrt(N)指数。
因此未启动K28两值构造，不能靠`1/2`分母或Sage浮点近似证明奇分子；仍需精确有理
范数/aggregate或rigorous 2-adic bracket。优先级改成：必须先找到真正的sub-sqrt(N)
modular-symbol/normalization替代法，否则继续比较其他独立路线，而不是蛮算pair。
Cost receipt和相关范围： `checks/TateU2Reduction/CostAssessment.md` 与 `U2SymbolCost.log`。

### 29.28 BDF source audit and this project's retained-column certificate combine

2026-12-01 continuation: the other authorized ERH project's report and
200-bit BDF code were read. Its important addition is the **full finite**
prime-ideal-power criterion at T=200440, with interval lower margin
0.1043537788500273131331202241630929966>0, not an inference from the scalar
2(logD)^2. A fresh independent envelope calculation used a standard-library
sieve instead of SymPy's per-prime calls and reproduced a strictly positive
lower endpoint.

The other report worried that KSW's public script does not automatically
assert retained-factor-base generation. This project already has the actual
payload. A fresh reconstruction compared all 149155 integer rows and checked
all 20 right-kernel vectors against all rows; the three matrix hashes match.
`VerifyFactorBase.py` then independently cross-checked BDF's 33053 prime
ideals and 18106 small prime ideals against saved columns: 3 cubic inertial
ideals are principal; all 18103 remaining ideals reduce to degree-one
classes, including the degree-two unramified cases. All 307 removed **mod-2
empty** columns are above BDF T (minimum 504817), so the retained 92638
columns cover modulo-two generation. This removes that specific downstream
certificate gap, not only its missing `assert` spelling.

Preserving exact evidence layers: full HNF and M4RI were not rerun this turn;
existing accepted receipts record those expensive checks. Under the Axiom
report + its three external literature specializations, BDF/ERH generation,
verified ordinary relation/nullity and separately checked S0 localization
give g_S0<=15; independently checked dimW=2 gives g_S<=13, and completed
RealSignClosure plus lower bound gives conditional mathematical rank 28.
There is no new unconditional g_S proof, no complete Axiom/million-line
review, no full Lean finite import, and no OMA.solution. The root goal and
#251 remain open. Complete source/replay/result boundary:
`checks/TotallyRealBDF/README.md`.

### 29.29 Four scoped analytic/application audits accepted (smx4g9qm5)

The focused four-member source/interface review ended with four accepted
scoped reports (this is not the root rank target). Coordinator checks:
(1) `CriticalStripCertificate` derives open-strip RH from right-half-plane
nonvanishing plus explicit P=(s-1)Z and same-continuation Xi/FE hypotheses,
with exact gamma/discriminant factors, not a raw-LSeries global rewrite;
(2) Colmez external statement has the correct finite L/discriminant average,
and the final endpoint really uses hAvg without a hidden marked-height input;
(3) DKSW/DK specialization retains the original S,T, stabilizer, unit,
contragredient/minus/Theta# hypotheses; at principal chi the s−1 sign at zero
is multiplied by the proved zero dyadic-depleted reading;
(4) ordinary g<=20 is not conflated with small-localized g_S0<=15. A literal
Lean theorem proves g_S<=13 from surjectivity, exact mod2 kernel W, dimW=2
and g_S0<=15. Replayed all new Lean helpers and independent consumers:
standard three axioms only. Two missing-file submissions were corrected
before acceptance, and no upstream 4.36 build or discharge of the three
literature theorems is claimed. Sources/replays/index:
`checks/TotallyRealERHInterfaces/`.

### 29.30 Conditional-report local hold and final review corrections

The user elected to hold all new report notes, PRs and public branches. Only
public read-only queries and local files were produced; no external report
was submitted. The local draft is `conditional-report.md`.

A scoped LeftToSolve catalogue query found a general Brumer–Stark target, but
not the exact strong/dyadic specializations. AYD lookup found no exact
standalone averaged-Colmez target. Narrower batch queries returned HTTP 403;
those queries were not retried or worked around, so no universal catalog
absence is claimed (`checks/LiteratureProblemSurvey/`).

Final review `smx4h0ntw` ended `exhausted` with **no accepted solution**.
One member provided no findings; the other left a useful partial audit and
recompile log. Its report confirms the exact gS13 endpoint, hgen/20-vs-15,
exact W-kernel, no raw-LSeries shortcut, and all standard axiom lists; this is
NOT labeled a completed accepted review. Coordinator checked its citation
concerns rather than automatically accepting them. Clarified that existing
OMA.solution is the lower-bound declaration (not the equality) throughout the
parent report. The saved-localization producer contains explicit 17 columns;
GP idealprimedec replay independently supplies residue-degree counts, so
17/20 are checked external finite facts, not inferred from Lean cardinality 26.
The KSW script literally filters degree-one ideals, so 92945 is appropriately
identified as degree-one saved data. Named historically superseded <=12
reports in old LocalizedClass narration as refuted, rather than remove history.
Copied the two-dim-W linear-algebra source to its documented check location,
SHA c74aabc5..., and recompiled it with only standard axioms. Also copied the
partial audit to `checks/TotallyRealERHInterfaces/FormalLayerReview.md`.

A further estimate (`formalization-estimate.md`) uses retained primary PDFs
(YZ 109 pp, DK 99 pp, DKSW 56 pp) and current literal interfaces. Estimated
rough specialist formalizing work is 12–30/8–20/4–12 person-months after
shared foundations; order 24–62 person-months total, with major variation if
Gross–Zagier/Iwasawa/Ribet foundations must be reproved. These are planning
orders of magnitude, not measured benchmarks, and do not include the complete
Axiom main development or all finite imports. User retained local hold.

### 29.31 DKSW first atomic formalization patch (smx4jco4v)

After two unsuccessful deepseek flash scoped runs, the user explicitly switched
to `moonshotai/kimi-k3.1-pro`. Three bounded directions were accepted and
independently compiled/reviewed by the coordinator. No public note, branch
push or claim of DKSW theorem 1.1/elkies rank was made.

(1) `DKSWLemma29Core.lean`: exact ring reconstruction in source Lemma 2.9,
with one-sided form, standard axioms. Its existing integrated Fitting usage
and the already-present `eq_of_character_sums` inventory were checked;
nothing here justifies another generic Fourier package.
(2) `DKSWC2Orbit.lean`: a regular two-place module over
`MonoidAlgebra Q (Multiplicative (ZMod 2))`, with explicit inverse-orbit
character reading. It invokes p9 only with the same scaled (10) hypotheses,
gives the output divisor (a-b)P+(b-a)cP, reading (a-b)(1-chi c), hence
zero/even and doubled/odd readings; sign character nonvacuity is proved.
It remains formal rational-divisor data, NOT an actual unit/valuation or
layerEulerReading import.
(3) Independent adversarial correction: under the original `Algebra Q A` and
`Module A V`, every finite V is subsingleton; no such Q-module exists on the
integers. Therefore the earlier rationalized P9 interface cannot by itself
model integral DKSW class/free divisor groups. `DKSWP9Audit` supplies a
full-integral-ring replacement p9_main_integral, keeping the (1+c) correction.
It does not produce the source (9) annihilation, ray-class z,a,
actual divisor coefficients or L-values. Original P9 comments were corrected;
rational validity is not conflated with source faithfulness.

Receipts/source: `checks/DKSW/`, including `SOURCE_DAG.md`, `OrbitResult.md`,
`IntegralInterfaceAudit.md` and all four fresh coordinator build logs.
The first real remaining arithmetic input is the actual (9)-to-(10) quotient
and divisor interface, plus unit valuation/character reading, not abstract
calculus rebranding. Only one bounded algebraic stage is committed here.

### 29.32 DKSW quotient/lift, real ray class, and actual valuation interfaces

`smx4k3onp` ended with three accepted directions and one explicitly open
local-unit direction. Coordinator replays and source review verify:
(1) generic M/P and correction-minus lifting gives actual full-ring
δ•x=z+(1+c)•a, z∈P, feeding p9_main_integral, with nonzero integral C2
control and proof minus quotient can not compatibly act on the full module.
(2) Unmodified source smoothUnits/divD/divisorsOff/principalDivisors yield
DivisorRayClass surjection and exact principal/smooth kernel; witness retains
valuation_w(α−1)<1 and d_w=0 for all w∈T. The dual scalar minus-ring is not
identified with the additive class-minus relation or P.
(3) For an honest (11) relation spanSingleton u=d.prod ideals^exponents, the
fractional count comparison gives neg-log valuation=d and valuation=exp(−d);
outside support valuation=1. Genuine rationals (2)/(3) are a positive/off-
orbit control. It addresses actual normalized finite-place data, not a
Fourier placeholder.

All new modules plus original four ray-dependencies built under Lean 4.33.1
with only standard axioms. No actual DKS annihilation, unit construction,
layerEulerReading or field-specific class model is obtained. The fourth
local-unit direction ended with no accepted proof; it is NOT covered by these
results. `checks/DKSW/README.md` R4–R6 and its per-component reports/logs
keep the precise remaining full-ring/stability/δ and unit-local bridges.

### 29.33 Retry local/unit/divisor interfaces (smx4mikcp)

All three retry directions were accepted, after the immediately preceding
flash run `smx4lvqyz` exhausted with no accepted artifacts. This is a scoped
process observation, not a model benchmark and not a DKSW proof.

A: actual smoothUnits primeAct invariance proves `z/(σz) ∈ smoothUnits H T`
when `primeAct σ⁻¹` preserves T, hence literal valuation(z/σz−1)<1 there.
Base-q instantiation remains missing; no arbitrary T stability assumed.
B: actual multiplicative fractional ideals and `count` have a signed additive
equivalence to every finite divisor. The off-T restrictions are also equiv;
principalIdealOff z maps canonical smooth-field-unit spans to genuine T-coprime
fractional ideals and exactly to divD. Hence M/I-off, P/pullback-principal and
their class kernel now fit the earlier quotient-lift with
M=fractionalIdealsOff and P=pullback-principal. Given explicit stable P
and earlier annihilation, the principal correction is the actual `(z)`.
C: for u=z/cz and all compatible complex embeddings, |φ u|=1. Actual ordAt is
identified ordinals=-log valuation; genuine principal factorization yields
ordAt=d, and finite character summands equal the signed divisor sums. Unaffected
deep things: actual source annihilation, δ/stable group action, layerEuler,
Ritter–Weiss, n=1 classical Stickelberger. No DKSW unit existence yet.

Coordinator rebuilt the modules plus the narrow original needed dependencies,
with only standard axioms; all result notes remain local. Files
`checks/DKSW/{SmoothUnitQuotient,IdealDivisorBridge,DKSWLocalUnitReadings}.lean`
and their three replay/result files are the authoritative new receipts.

### 29.34 Concrete base/P stability and an integral tensor warning

`smx4oslg0` has three accepted, independently checked outcomes:
A0. In general F-algebra automorphisms, base-fixed ideals and nested base-prime
sets are primeAct stable, including the actual smoothUnit hT consumer. The
proof uses Ideal.comap_comap and σ.commutes, not an arbitrary RingAut stability
claim. The literal dyadic tower/layerConjugation instance remains to compile.
B0. The divisor action is transported across the already certified exact
nonzero ideal/divisor equivalence, with the source range-stable theorem and
StablePrimes assumptions retained. Representation and Module.compHom make a
genuine ℤ[G] action. Full generator and finite-scalar stability of the same P
are proved, supplying subgroupOfStable's premise, not merely signed-coefficient
stability.
C0. `minus_tmul...of_mem_fitt` and dyadic tensor statements concern tensor-zero,
not automatically integral nonzero class relation. New compiled ZMod3 quotient
control proves 3∈ℤ_[2]ˣ, a nonzero scalar/nonzero quotient representative whose
two tensors vanish. This legitimately blocks the naive tensor-zero to integral
nonzero inference; it is NOT a counterexample to DKSW 2.4, which handles
away-from-2 separately. Actual scaled lift, ideal/module map and away-from-2
argument remain necessary; n=1/F=Q classical Stickelberger stays separate.

Coordinators's fresh axiom reports (after explicit export-path corrections
for receiver directories) are all standard. Three new reports and logs are
`BasePrimeStabilityResult.md`, `FractionalIdealActionResult.md` and
`DyadicTensorResult.md` under checks/DKSW, with independent replay log files.
No new theorem about original rank or completed unit production follows.

### 29.35 Exact dyadic/Away(2) integral kernels and layer boundary (smx4q9ome)

Accepted m1 as a **bounded coefficient-level advance**, not a source DKSW
annihilation. Coordinator freshly rebuilt `DyadicIntegralKernel`,
`AwayTwoIntegralKernel`, `DyadicRayClassIntegral` and `DyadicMinusIntegral`
serially under Lean 4.33.1; their 15 principal axiom reports have only
`propext`, `Classical.choice`, `Quot.sound`. Both direct imported dependency
sources were compared byte-for-byte with the accepted originals.

The mathematics is an exact characterization, not a categorical conversion:
`(1:Z2)⊗q=0 ↔ ∃m,2∤m ∧ m•q=0` for every additive group. Flatness and
`TensorProduct.vanishesTrivially...` provide the family of integer coefficients,
and reduction `toZMod` rules out all-even. The converse follows from an odd
integer being a unit in Z2. Over `Localization.Away (2:Z)`, the same criterion
plus a finite common denominator gives a `(2^N)` annihilator. Bézout therefore
proves `q=0` from both tensor zeros, without a finiteness assumption.

Applied to the already accepted genuine `MinusClass`, these produce literal
integral (9) and full-ring (10), retaining `(1+c)a`. Applied to the unchanged
divisor ray class, they return the original smooth principal divisor and every
T congruence. Both tensor relations are premises, NOT outputs of the current
idelic theorem and not replaced by DK13's group-ring/dual Fitting input. The
actual S2-to-unlocalized ray-class transport, exact idelic/(1+c) module
transport, normalized Θ/Fitting input, away-from-two relation, Euler reading
and n=1 theorem remain open. No DKSW unit or rank theorem is claimed.

m2 did not submit a solution and its literal layer adapter has no olean; do not
count `DyadicLayerInstantiation.lean` as proved. Coordinator separately replayed
only its four general `ActionIdentity` declarations, all standard axioms. The
member's source/dependency audit records a 467-module, 278543-line pinned 4.36
layer closure, and the small Lean 4.33 probe fails first at
`ContinuousCompletionMap.lean:88` due `ramificationIdx'` versus
`ramificationIdx (𝓞 K)`. This is a checked compatibility boundary, not a
mathematical contradiction, proof of literal stability or permission to promote
its draft. A general action/place adapter alone cannot disguise that gap.

A coordinator source check additionally found
`RitterWeissRayAction.rayNorm_eq_range`: `rayNorm` equals `id + c` range under
its expressly stated action compatibility. This was checked in the actual
retained Lean source (`lines 56–61`), not inferred from naming. It gives a
useful next target but does not provide the actual equivariant module transport,
ideal-splitting descent or normalized coefficients on its own.

Sources, retained reports and coordinator logs:
`checks/DKSW/IntegralKernelResult.md`, `IntegralKernel.replay.log`,
`LayerInstantiationBoundary.md`, `LayerDependencyAudit.txt`, and
`ActionIdentity.replay.log`. Root Elkies goal #1 and its unconditional class
objective #251 remain open, untouched by this auxiliary result.

### 29.36 Real dyadic layer instantiation completed under pinned Lean 4.36

The user selected this specific toolchain/adapter objective. Exact 4.36.0 was
installed without changing default 4.33.1, and the exact pinned package set was
retained. Matching Mathlib cache 9,117 artifacts did not remove the large real
application import closure. Its two-target build completed **30200 jobs**, exit
0, in 2 h 55 m. Static traversal identified exactly **467** required project
modules: `Lib=408`, `New=59`. At the user's request CPU affinity was expanded
live from one to all four cores without restarting or dropping artifacts.

`checks/DKSW/Lean36/DyadicLayerInstantiation.lean` now compiles with the real
`RibetLayerMinus`, `RitterWeissLayer`, `layerPlacesAbove 2 E b q` and
`layerConjugation`. Five main declarations establish the inverse-prime hT,
conjugation hT, actual smooth-unit quotient, nonarch valued congruence and full
`StablePrimes`. They all have only `propext`, `Classical.choice`, `Quot.sound`.
Together with three smooth-unit and four action-identity reports there are 12
standard principal axiom records. The source includes two harmless class-def
linter warnings, not holes. The actual compiler under `lake env` was also
inspected: its absolute 4.36 executable has commit `611c117b`.

Repairs, not generic substitutions: the native pinned Subfield tower instance,
renamed local group notation `GAL` (to avoid `primeAct (G := ...)` macro
conflict), coherent section binding of `b`, and explicit
`New.BrumerStark.smoothUnits` qualification. The old failure explicitly remains
unproved in its own run rather than rewritten as a success. The member's final
Lean-dag had the same tower/binder errors; coordinator fixed and replayed them.

The subagent did hit ordinary deadline rather than a VM `interrupted` state.
`ultramath_resume` correctly rejects both a live run and a completed deadline,
so a resume could not occur. Work was continued locally from existing source
and complete caches, with no replacement swarm, no duplicate imports/build and
no new root paper claim. Post-repair independent model review was not performed;
actual kernel builds, source-level type inspection and replay logs are the
checks. `checks/DKSW/Lean36/README.md` records exact versions and the command;
`replay.sh` exits `LEAN36_ADAPTER_OK` only after all 12 declarations pass.

The requested toolchain/literal-hT gap is closed. Source Fitting/Theta,
S2/rayNorm/ideal module transport, Away(2), unit and Euler/base cases stay open.
Root goal #1 and class objective #251 remain open as before.

### 29.37 Fitting/Hecke alternative-input audit (smx4zbdnr/m1)

The long focused third-paper run has produced its first accepted scoped report,
a negative/alternative-input audit rather than a unit/Fitting proof. The two
existing routes were checked against actual Lean declarations and primary DKSW
text rather than accepting another generic fitting wrapper.

The determinant route's first unresolved arrow is `KernelWordDivisibility`, not
presentation of bases or determinant construction. Its precise theorem
`kernelWordDivisibility_iff_unmarked` identifies it with the unmarked-real-place
Ribet inclusion, expressly documented as unproved. The arithmetic splitting
exception has indeed been proved, but cannot be generalized to nonsplit layers.

The generalized-Ribet transfer route still requires a nonprovided global
Hecke interpolation package: `StabilizedGlobalInput`,
`StabilizedOrdinaryInput`, `StabilizedIrreducibilityInput`, and attached
class/Euler data. The examined exact names have definitions and consumers, not
an established producer in the retained source/research snapshot. This is a
bounded snapshot audit, not a general impossibility result or a reason to avoid
a genuinely different direct cohomological strategy. Nonvanishing and reverse
length/index/equality calculations cannot create the missing inclusion. The
retained `kernelWordDivisibility_of_character_word_count` comment is stale and
does not name an existing declaration.

The submitted `CoreAudit.lean` prints axioms for five EXISTING transport
theorems, never creates five new theorems. Coordinator copied its exact bytes
and finally finished the queued independent rebuild under actual Lean 4.36
with nonempty olean. All five existing declarations use only the standard
axioms. The queued foreground timeout was merely the twelve-member compile
lock; it was not a proof failure or deadlock. No other member's compile was
stopped, and the independent check completed successfully before the result
was archived. `FittingCoreAudit.md`, `FittingCoreAudit.replay.log` and
`FittingCoreAuditSourceEvidence.txt` retain the scope and receipts. #282 and
root #1 remain open; this first J result does not change them.

### 29.38 Real principal correction and forward orbit reading (m8,m9)

Two substantive positive components were accepted, independently replayed and
retained. These are not merely public new aliases to the abstract interfaces.

E (`smx4zbdnr/m8`, `LayerPrincipalCorrection.lean`) works on the genuine
`layerField 2 E b`, `layerPlacesAbove`, full `MonoidAlgebra ℤ GAL`, fractional
ideals and original `New.BrumerStark.smoothUnits`. First four declarations show
full group-ring principal stability, `g • (z) = (smoothAct g z)`, subtraction
as unit division, and the explicit identity `(1-of c) • z = z/smoothAct c z`.
The fifth takes only the literal two-stage minus h9 to produce a real smooth
z and actual coprime a with (10). The sixth additionally keeps `(1-c)δ=ε` and
uses the proved involution `layerConj_sq` to derive (11) with exact principal
generator z/cz. No hfit, normalized δ, source h9, Away2 or unit conclusion is
hidden. All ten reused helper files match the retained project bytes. Co-
ordinator's whole eleven-module replay exited M8_LAYER_PRINCIPAL_CORRECTION_OK
in about 95 s, with six standard new principal axiom rows.

G (`smx4zbdnr/m9`, `ThetaDivisorReading.lean`) proves the raw integral word
matches actual `inverseClassTheta`, evaluates the genuine divisor action on
`single P 1`, and with the actual freeness hypothesis identifies the coefficient
at s•P with the inverse signed cyclotomic label. A true `divMap` relation thus
gives every valuation and its complete complex character sum. The c-even
pairing halves the sum and proves the trivial-character valuation sum vanishes.
This closes forward finite character arithmetic, not the analytic L reading.
No `layerEulerReading` theorem or analytic equivalence is asserted; source
reindexing and named analytic imports not in the supplied build are disclosed
rather than replaced with a dummy. Fresh matching 4.36 replay returns
THETA_DIVISOR_OK with ten standard declarations.

Together E supplies z/cz and G gives its forward divisor/character formula.
Still missing are normalized/Thetasource-annihilation and exact Away2, true
S2/rayNorm transport, endpoint composition and n=1. Root #1 and deeper #282
remain open; observed two failures do not force more case-search wrappers.

### 29.39 DKSW semantic/unit, full-ray, raw-direct and analytic integration

`smx4zbdnr` now has ten accepted **bounded** directions. This integration
records the checked sources and receipts; it does not close the DKSW unit
statement or any ERH/rank declaration. The DKSW index now has R19–R22 with
per-file boundaries.

First, the previously loose accepted K/F/I/H files are collected in
`checks/DKSW/UnitConstruction/` and `checks/DKSW/ClassicalJacobi/`.
The semantic replay has 11 new standard-axiom declarations plus three
upstream reports: `HasUnitSubStar` really excludes rank-one E+ for the
specialized endpoint, conjugation and odd sign data are nontrivial, large
smoothing primes exist, and Chebotarev inhabits the split premise. This is
not a vacuity trick and not the general classical case. Three actual local
unit modules construct u=z/cz and all its local conditions from real (10),
with 16 standard-axiom reports in their existing build logs. RefinedUnitPower
(7) and EndpointFromPrincipalCorrection (3) preserve exact q/label directions
and use the 2^(n−2) power. EndpointInspect expands the full main signature;
the old missing-q draft remains rejected. Jacobi has a full five-module
rebuild (one unchanged library module plus four new files) and 16 standard
axiom rows. `floorDiff`→L and its final smoothing congruence are not proved,
so no full classical theorem is claimed. The local unit modules' existing
compiled receipts are marked as such; a complete independent replay of every
upstream dependency during this integration is not claimed.

Second, targeted Lake builds now cover
`DyadicSplitStabilizer`, `BrumerStarkTheta`, and `DyadicUnitAdapter`.
The final targeted command exits 0 and reports Build completed successfully
(30897 jobs including cached/replayed dependencies). The corrected direct
`Audit.lean` has eleven standard-axiom reports for the Euler dictionaries,
odd nonvanishing, quotient reindexing, complete-split stabilizer,
original-orbit coefficients, and two BrumerStarkTheta comparisons. The sole
old failure was a missing target import, not a mathematical counterexample.
See `checks/DKSW/AnalyticDictionary/`.

Third, m5 completes a meaningful full-ray transport. Six new modules express
one-real-place cone annihilation on full S=∅ idelic classes, expand the source
integral group action into signed full-ray twists, identify those with actual
divisor ray classes, and recover an original smooth-principal generator. The
same sum acts in both coefficient localizations; an S-localized zero still
leaves its S-supported correction. An independent rebuild of these six and
two kernel prerequisites gives eight clean builds and 29 standard-axiom
reports (`M5_INDEPENDENT_REPLAY_OK`). Required normalized one-real-place
and genuine full-dual away-two arithmetic remains input, not an alias.
Stored under `checks/DKSW/RayTransport/`.

Fourth, m7's raw alternative was accepted only with its special-case limits.
A sign-fibre sum explicitly factors inverseClassTheta=(1+c)A integrally.
A genuine integral fixed-place ray injection descends integral zero before
tensoring. Actual split coefficients and saturated layers 2^b|P.q₁s then give
raw full-ray zero, with same-representative Z2 and Away2 corollaries.
Three independently rebuilt modules give 24 standard axiom rows. This raw
word is not Θ/2^(n−1): it does not cancel scalars on a class module or settle
general nonsplit Fitting inclusion. Stored under
`checks/DKSW/DirectAnnihilation/`.

Current first missing inputs: general normalized nonsplit one-real-place
annihilation, genuine normalized full-dual away-two on the identical class,
and the remaining ideal-divisor/finite-group-to-literal-quotient analytic
assembly. Direction D has newer conditional full-dual transport work but no
accepted verdict yet; direction B remains active. Both will be judged on
actual types and dependencies, not names. The main goal and ledger stay open.

### 29.40 Away-from-two duality and normalized literal endpoint assembly

m3 accepted as bounded component 11 after independent six-module replay
(26 standard-axiom reports). `checks/DKSW/AwayTwo/` now proves that a genuine
full-dual Strong BS Fitting hypothesis gives the original `Away(2)`/two-power
relation on actual full divisor classes. It constructs the contragredient and
signed-twist/norm-range comparisons; one explicit factor 2 occurs in the
antisymmetric dual transfer. The arithmetic fitting premise is not supplied.
`DK13LayerStatement` is a proposition with `[Fact (ℓ≠2)]`, not such a source
producer at ℓ=2.

The coordinator also completed the remaining conditional analytic/quotient
assembly now enabled by the built targets. `QuotientCharacterSum.lean`
reindexes the raw sum through `layerQuotientEquiv` and, from the integral
relation N*θ'=θ for N=2^(n−2), derives the actual normalized refined reading
using the genuine Dirichlet dictionary. `EndpointNormalizedAssembly.lean`
composes this with h10 and hθdiv and proves an actual unit with **all four**
literal endpoint properties, including `layerEulerReading` on the profinite
quotient and the direct below-q congruence. The three axiom reports are
standard. Report and sources: `UnitConstruction/NormalizedEndpointResult.md`.

This is not a unit theorem from nothing: h10, hθdiv, the normalized integral
coefficient law and all analytic source data remain visible. No universally
quantified `DKSWDyadicUnits`, normalized Fitting inclusion or full-dual
Strong BS membership is asserted. The remaining deep input is precisely
constructing the normalized global class equations plus that underlying
full-dual membership. The Jacobi general case is unchanged. Source-assembly
checks are self+Lean, not falsely claimed independent model review.

### 29.41 Conditional one-fibre normalization and swarm completion

m6's final normalization package was independently rebuilt:
`RitterWeissArchJoinLayer` from the retained source, followed by
`DyadicNormalization` and `ArchimedeanNormalization`. All 12 principal
axiom reports contain only propext/Classical.choice/Quot.sound. One overlay
failure arose because a partial New directory hid the rest of the pinned
package; a complete symlink overlay fixed the build rather than any theorem.
Receipts: `checks/DKSW/Normalization/Independent.replay.log`.

The first file proves genuine $\delta\in I$ with δ·2^k=θ from a product
Fitting membership, plus normalized annihilation and $(1-c)δ=2δ$ on the
actual minus ring, including the $n\ge2$ normalization for (11). The second
obtains the all-real versus one-real-fibre relation with exponent n−1 on
genuine Nabla cones and constructs the actual normalized factor. Its length
argument uses v appended to the disjoint covering list and
`length_eq_card_of_archUnion_eq_univ`; it does not divide coefficients or
cancel ideals. `NORMALIZATION.md` has statements and exact limitations.

The remaining raw input is uniquely visible: hθ ∈ Fitt(all real marked).
m6 does not provide it. This is the same general nonsplit Ribet issue that
KernelWordDivisibility exposes, not an eliminated problem. The full-dual
Strong BS arithmetic is a second independent input (conditional bridge now
accepted m3). Split/saturated raw special cases do not replace either input.

All 12 bounded directions of `smx4zbdnr` are now accepted and the swarm has
ended as solved on its assignment. The full normalized nonsplit input,
full-dual membership, general classical theorem, ERH and original Elkies
rank remain open. This distinction is part of the result, not paperwork.

### 29.42 新一轮 Generalized-Ribet：不可约性输入消去及真实 Selmer Fitting 生成器

`smx5gtn16/m7` 的第一个验收结果已独立 replay 两次 module（job jmx5h8701），
8 个 axiom rows 全部标准。这不是重温以前的 source audit，而是把已编译的
localized cuspidal/ordinary 表示论接到了原 R16 未闭合的实际 consumer：
`StabilizedIrreducibilityInput` 现在由 `StabilizedGlobalInput` 配合真实
localized cusp 与 auxiliary ordinary filtration 推出，不再是额外的算术要求。
新的 LocalizedAttachmentInput、ordinary/cofinal determinant、IntegralRibetIndex
也已消去独立 irr 参数。

`GeneralSelmerRibet.polynomial_mem_fitt_of_global_of_localized_cusp` 通过真实
RibetLayerPresentation 的 dual_rows 和 determinant ideal 等式，给出字面
`D.polynomial ∈ Fitt(D.selmer) ⊔ (X^D.order-1)`，p 任意，包括 2。
没有把 `ConeArithmetic` 内的 Euler/Square/H5/Hecke/cusp 当虚输入，也没有odd guard。
这是已有全局表示论与 Selmer matching 的实际新连接，不是把 fitting 假设改名。

边界仍必要：没有构造 `G`, `ord`, cusp congruence 或整个 ConeArithmetic；
D.selmer = AEval'(Sel.minusAct)，并不自动是 fully marked Ritter–Weiss cone。
所以它不能马上替代 KernelWordDivisibility。论文3仍未证，下一轮仍需
Hecke/Galois、fully marked 与 genuine full-dual 三条主线。m4 同核心发现
已被 m7 更完整的下游结果覆盖，不重复记功。组件存于
`checks/DKSW/GeneralRibet/`，old swarms 的 solved 与本轮 progress 均不扩大为
论文完成。

### 29.43 target-free auxiliary Hida package 打通了 IntegralRibetIndex 与真实 cone

`smx5gtn16/m1` 发现已有的 `StabilizedAuxiliaryInput.attachment` 恰好由 auxiliary
Hida representations 的 Frobenius 插值生成目标表示，并通过 cusp/ordinary 得到
ordinary/irreducible 性质。此前被忽略的这条路线不再需 `StabilizedGlobalInput`、
其 ordinary、irr 三包装，而这正是 R26 仍承担的负担。

`AuxiliaryHilbertPoint.rho` 定义域确为 `Aux`，不是 `Option Aux`/target none；
因此新输入不是把目标 Galois representation 藏进去。原件也已独立重新编译。
`AuxiliaryAttachmentRoute` 保持 ordinary/cofinal/integral determinant 的真正
span 与 theta 值；`AuxiliaryConeRoute` 的 `ideal_eq_of_cone_cusps_auxiliary`
由真实 `ConeArithmetic`、非单位纤维 `tameCusps` 和 target-free auxiliary 组成，
并用 `integralIndexOfCone_cusp` 取得正确的 cusp congruence 与 weights。
六项公理报告（包括旧 attachment）全标准，见
`checks/DKSW/AuxiliaryRibet/Independent.replay.log`。

这实现了新的实际 determinant ideal 等式，不是“再声明一个 hfit”。
真正仍需 Hida–Wiles auxiliary point、cofinal cusp congruence、真实 ConeArithmetic
的 bases/H5/Euler/Hecke data。它与 fully marked/完整 full-dual/单位终点均不同，
不自动解决论文3。R26 独立 cusp 结果，与本 auxiliary 路线不构成重复进展。

### 29.44 Split/saturated 的原始 DKSW 单位谓词已经完整证明

`smx5gtn16/m3` 的 `SaturatedDyadicUnits.lean` 不只是 raw helper。它直接证明
`DKSW.SplitSaturated.dkswDyadicUnits_of_split` 和
`dkswDyadicUnits_of_saturated`，输出未经修改的
`ERHLiteratureInputs.DKSWDyadicUnits (P.E s) b`，且没有遗留 h9/hfit/full-dual
或 desired unit 作为输入。七个独立重编译公理行全部标准。

数学关键是比 R22 更强的系数论证：depleted split place 使整个有限商群的 θ
恒定，DyadicEvenVanishing 的平凡和为 0，所以常值也为 0。正、负两 sheet 均
由 layerClass 覆盖；无 lift 标签有现成的为零定理，故所有标签的 θ 都为 0。
这样 Dirichlet producers 和全字符字典给出所有 Euler readings = 0，取 u=1
即可直接满足 off-prime valuation、全 arch norm、inverse-orbit reading 以及
直接 below-q congruence。没有借归一化、Fitting 或幂次清分母偷换任何量词。
饱和条件 2^b∣P.q₁ s 仅通过已验收的存在分裂位定理供给 split 前提。

障碍限定得很清楚：这是 split/饱和的完整受限 case，不是 nonsplit/general
结论。非 split 后 coefficients_eq_of_split 无法使用，不能由此推出 θ=0。
一般 Ribet/full-dual 和标准 Jacobi 分离事项仍 open，不能据此说论文3已完。

### 29.45 论文 Lemma 3.12 的真实 GL2 局部过滤矩阵

`smx5gtn16/m4` 提交 `exists_gl2_conj_of_minpoly_eq_quadratic`。从 minpoly
E A=X²−cX+d 和任意交换 E-代数 K 中根关系 u²−φcu+φd=0，构造实际
`M : GL (Fin 2) K`，得到 `M⁻¹*A.map φ*M=!![u,0;-1,φc-u]`。这正对应
DKSW §3.3、Theorem 3.9附近的局部 ordinary filtration，而不是仅泛泛包装
ordinary family 类型。

验证细节：二次最小多项式排除 scalar endomorphism，故确有循环向量 v,fv。
伴随矩阵和 `Basis.is_basis_iff_det` 产生真正的 matrix unit，且经 RingHom.map_det
保留到 K。`Q₀=!![1,u;0,-1]` 自逆，三角化只用根关系，无须二次式不可约、
d 可逆或 K 为域，故可处理 reducible/repeated-root 情形。独立 replay 一条
axiom 只含标准三公理。先前 cusp-irreducibility 源与 m7 重合，不重复计入。

边界明确：它没有构造 Hida–Wiles point、cusp congruence 或全实位
Fitting/full-dual 成员，也不解决 DKSWDyadicUnits。全局数据的构造仍是缺口。

### 29.46 selected prime 的 hθdiv 与系数字典已由 `(1-c)δ` 构造

`smx5gtn16/m8` 的新 `NormalizedCoefficientIdealBridge.lean` 收紧了前一轮
EndpointNormalizedAssembly：`exists_unit_of_h10_integral_normalization` 现在
吃掉真实 selected-prime h10、源形 integral normalization、完全分裂和原始
Dirichlet 数据，构造四项真实 local/analytic 结论。两个已验收小依赖、主文件和
Inspect 已由 coordinator 独立重编译，13 个主报告加签名报告全部标准。

新数学不只是串联旧库：`wordCoefficients` 从任意整群环元素提取 ambient labels，
在 label(t) 上得到 coeff(t⁻¹)，并证明 layerWord_wordCoefficients 精确重建原元素。
从 normalization 得到的系数可除性只在真实标签上使用，不强加群外标签可除性。
`selectedPrimeIdeal` 是经过真实 ideal/divisor equivalence 得到的对象，divisor
确为 single P 1；p≠q 通过直接 base prime 证 P∉T。随后由实际群环作用构造
`idealDivisorOff_one_sub_conj_normalized_selectedPrime`，即原 hθdiv 本身是
新定理，不再作为 hθdiv 与自由 θ' 的独立输入存在。x 固定为选中的理想。

仍未证明的是 selected-prime 的整体 h10 与源形归一化，及其上游 fully marked
Ribet/full-dual。这项结果补齐了靠近终点的真实依赖，但绝不能反向当作这三项
深层输入的生产者；论文3仍未整体形式化。

### 29.47 经典 Jacobi：floorDiff→Bernoulli 与 Abel/sawtooth 边界值

`smx5gtn16/m5` 最终三份源码经 coordinator 独立重编译，共 13 个标准公理
reports，8+2+3 分别来自 ClassicalFloorDiff、AbelBoundary、Sawtooth。

`sum_mul_floorDiff_eq_bernoulli_sum` 以奇 Dirichlet χ 和 c.Coprime N 证明
Σχ(a)floorDiff(c,a/N)=2(c-χ(c)⁻¹)Σχ(a)a/N。先由奇性拿到因子 2，再以
floor(c⟨x⟩)=c⟨x⟩−⟨cx⟩ 和 c*a 的 unit 重排得到精确 Bernoulli 和。它不是
floorDiff 换名的 L 输入，而是另一端需要对接的有限显式 Jacobi 字典。

AbelBoundary 用 Dirichlet 测试证明单位圆上条件极限，并由 Abel theorem 及
slit-plane 对数识别为 −log(1−z)，正确保留自然部分和，不误写无条件 HasSum。
Sawtooth 给出 0<a<1 的 Σ sin(2π(i+1)a)/(i+1) → π(1/2-a)，以及
arg(1−exp(2πia))=πa−π/2。slit membership 和分支成立，包括 a>1/2 时正确负号。

下一条真正缺边是 sinZeta a 1 continuation 与该条件极限的识别；随后才可
连接 L(χ,0)、Dirichlet–Artin 字典以及最后 T congruence。未把任何这些剩余
输入写成新条件组件。完整经典一般 case 仍未完成。

### 29.48 一实位 covariant Fitting 到 full-ray bounded dual

`smx5gtn16/m2` 的结果不是同一 m5 文件的重复使用，而是保留旧 Proposition 4.7
两条结果、续写三条新声明的 normalized-dual 组件。
`classProjection_support_smul` 使用 Finsupp.sum 展开实际群环作用，避免私有
Fintype enumeration；`full_ray_character_sum_of_realPlace` 以真实 4.7 injection、
`layer_rayNorm_eq_starRange` 与 correction lift，对任意 ℤ₂-module 上的 minus
character 得出完整 full-ray word 零化。`full_ray_boundedDual_sum_of_mem_fitt`
则将同 one-real empty finite cone 的真实 Fitting membership 送到 bounded、非 S2
`rayClassDualMinus`，不借用 DK13 输入、ℓ≠2 guard 或 Away2。五份独立重编译报告
（三新两旧）全部标准，完整签名也已核准。

这条路线给出 covariant global fitting → bounded dual annihilation 的正确桥梁，
但不提供 fitting 自身。第一条没闭合的算术是保留有限 dyadic places 的
all-marked normalized cone 到这里 one-real empty-finite cone 的删除、转置和
Euler correction；不能仅把模块名写成相同的 N。一般 Ribet、selected h10、
DK13 full dual 和真正 DKSW unit 仍未由此解决。

本轮8个成员获验收7个有界组件后已结束（board solved）。它显示的是分配
任务完成，而不是文章定理3完成。下一步应转攻这些剩余算术，而不是重启已完成的
normalization、dual bridge和end assembly。

### 29.49 物理塔的自动饱和深度由 s+1 提升到 s+4

`smx5n7aeg/m1` 的 `PhysicalSaturation.lean` 证明了
`2^(s+4) ∣ P.q₁ s`。从真实 `P.dvd_18480` 得 `2^4 ∣ q₀`，而
`towerDeg s=3^(Nat.log3s+5)*2^s`。乘积给出 `2^(s+4) ∣ q₀*towerDeg`，
后者正是 `New.Parameters.q₁` 的展开。coordinator 不仅让新定理通过 Lean，
还直接检查了 q₁、towerDeg 和旧 `two_pow_dvd_q₁` 的定义；它真是旧 `2^(s+1)`
常数界的严格加深，而非改写抽象 assumption。

`dkswDyadicUnits_of_depth_le_stage_add_four` 随后在每个 b≤s+4 复用已验收
`dkswDyadicUnits_of_saturated`，保留完整原始 `DKSWDyadicUnits (P.E s) b`、
HasUnitSubStar implication、q/p/P/character/off-prime/congruence 四属性。无需
hfit/h9/h10/full-dual。四个新声明全部只有标准三公理，日志和哈希在
`checks/DKSW/PhysicalSaturation/`。nonsaturated 只推出 s+4<b，不能把该范围
之外的层统一叫 nonsplit 或宣布处理完毕。

### 29.50 条件 Hurwitz→Dirichlet L(χ,0) 与 changeLevel Euler 乘积

`smx5n7aeg/m4` 的 `ClassicalDirichletZero.lean` 是 d4 sawtooth 之后真正需要的
归一化层，而不是又一次 finite sum 包装。七个新声明以及八个旧 FloorDiff
声明的独立 replay 全部标准。

首先，hurwitzZetaOdd_one_sub 在 s=1 经 Gamma=1、sin(π/2)=1 与 2π 系数得
ζ_odd(a,0)=sinZeta(a,1)/π。其次对任意 odd periodic Φ，
ZMod.LFunction Φ 0 = −Σ_a Φ(a) val(a)/N。零剩余项和常数和分别由 oddness
及 negation 严格去除，不利用不在定义域内的 sinZeta substitution。相同公式
也用于 Dirichlet χ，因此 R31 的 floorDiff 求和直接变成
−2(c−χ(c)⁻¹)L(χ,0)。这意味着 d3 只要证明 hs​​in，就不需再在别处补一个
单独的 Bernoulli/L-value 证明。

changeLevel 还保留 oddness，并由真实 DirichletCharacter.LFunction_changeLevel
在 s=0 得到 B1(changeLevel)/N = B1(χ,M)/M · ∏_{p|N}(1−χp)。它不把本原层值
和改变后的 residue 求和偷换，primeFactors 的支持集与乘级关系都合法。

边界仍清楚：hsin 是显式待证的 continuation 输入，不是新 axiom；Artin–
Hecke/Dirichlet 对接和最终 T congruence 未由本模块供给。论文一般经典
情形真正剩下的可执行下一箭头因此进一步清楚。

### 29.51 sinZeta(a,1) 的解析延拓与无条件 Jacobi–Dirichlet 字典

`smx5n7aeg/m3` 的 `DirichletAbel.lean` 真正补齐了 R31 的余下 analytic edge：
对所有实数 0<a<1，hurwitzZeta.sinZeta a 1=π(1/2-a)。

它不是通过 HasSum 偷换：先用 Abel summation-by-parts 与权重变化的
mean-value estimate 得 uniform O(i^-2)，把 original natural partial sums
转成可由 Tannery dominated convergence 控制的 Abel sum，并证它从 σ>1
右侧连续。σ>1 时又与 Mathlib 绝对收敛的 sinZeta 表达式按自然部分和比较。
最后用 sinZeta 自身在 s=1 的可微性，和已证 sawtooth conditional limit 的
极限唯一性，识别延拓值。这里不宣称边界原级数绝对收敛。

`ClassicalSinZetaJoin` 消去了 R34 的 hsin：现在奇 Dirichlet χ 的
χ.LFunction 0 = −Σχ(a)val(a)/N，且 Σχ floorDiff =
−2(c−χ(c)⁻¹)χ.LFunction 0，都是无条件形式。六模块独立重编译全部
27 个公理 reports 均为 propext/Classical.choice/Quot.sound。至此 finite-sum/
Hurwitz–Dirichlet/conditional–analytic boundary 的链路真正闭合。
剩余的 rational-cyclotomic Artin、最后 T congruence、fully marked/full-dual
与 DKSW 主整体仍未由此解决。
