# Brumer–Kramer 与 norm-restricted closed 模型：精确比较及真实曲线反例

## 结论与 scope

本轮得到两项新结果。

1. 对普通三次域因子级 $K/S$-unit/norm 模型，给出范数核维数公式，并与 Brumer–Kramer（BK）上界作精确比较。
2. 给出一条没有有理 $2$-扭点的真实椭圆曲线，使该范数核的维数严格大于 BK 上界。这否证了“普通 closed/norm 模型可以普遍识别为 canonical $\operatorname{Sel}_2(E/\mathbb Q)$，再直接套用 BK”的论证。

**限域：**这里计算的是项目中候选 `16+gS` 公式所面向的普通因子级模型，不是新证明的
`Elkies28.KummerNorm.NormRestrictedSelmer` 数值定理。没有把尚未完成的 Elkies28 ordinary-$K_{28}$/norm bridge 当成事实；没有计算 Elkies28 的 $g_S$；没有证明 `rank_elkies28`、`OMA.solution` 或任何新的 Elkies28 上界。反例也不是对候选 `16+gS` 的反例，而是对该模型与 canonical Selmer 的普遍识别的反例。

## 1. 普通因子级模型的维数公式

取短 Weierstrass 曲线 $E:y^2=f(x)$，其中 $f$ 为不可约整系数首一三次多项式，且 $E(\mathbb Q)[2]=0$。令

- $K=\mathbb Q[x]/(f)$，使用其通常的极大序；
- $T$ 为曲线的坏有理素数集；
- $S$ 为 $K$ 中位于 $T$ 上的全部素理想；
- $n_p$ 为 $K$ 中位于 $p$ 上的素理想个数；
- $g$、$g_S$ 分别为普通类群及 $S$-局部化类群的 $2$-秩。

为与 BK 的局部参数直接比较，以下假设 $T$ 同时是 closed 模型和极小模型使用的坏素数集；第 3 节反例由 `ellglobalred` 验证了这一点。第 4 节只沿用 Elkies28 已有的同一个十二坏位集，不额外声称新的极小模型定理。

记 $\operatorname{Sel}_{\rm cl}(K,S,2)$ 为普通有限 $S$-integral closed 群，记
$$d_{\rm nr}:=\dim_{\mathbb F_2}\ker\left(N:\operatorname{Sel}_{\rm cl}(K,S,2)
 \longrightarrow \mathbb Q^\times/(\mathbb Q^\times)^2\right).$$

项目已编译的 `BKClosed.natCard_selmer_eq` 给出普通 closed 群的严格 Kummer 正合列公式。由于特征零域的 $2$-扭元恰为 $\{\pm1\}$，其维数为
$$d_{\rm cl}=\operatorname{rank}O_K^\times+|S|+1+g_S.$$

范数像恰为 $\operatorname{Sel}_{\rm cl}(\mathbb Q,T,2)$，理由如下。

- **包含关系。** 若一个平方类在 $S$ 外只有偶赋值，则对任意 $p\notin T$，
  $v_p(Nx)=\sum_{P\mid p}f(P/p)v_P(x)$ 也是偶数。调整一个平方因子后，范数只由 $T$ 及符号支撑。
- **反向包含。** 对任意有理 $T$-unit 平方类 $c$，把 $c$ 当作 $K$ 中的常数。三次域中 $N(c)=c^3$，而 $c^3$ 与 $c$ 的平方类相同。因此整个有理 $T$-unit 平方类群都在像中。

有理数域的单位秩为 $0$、类群平凡、$2$-扭维数为 $1$，故范数像维数为 $|T|+1$。由有限向量空间的核—像公式，
$$d_{\rm nr}=\operatorname{rank}O_K^\times+|S|-|T|+g_S.$$

对短三次模型，$\Delta_E=16\operatorname{disc}(f)$，所以 $\operatorname{rank}O_K^\times$ 恰等于 BK 的 $u(E)$（判别式正时均为 $2$，负时均为 $1$）。于是
$$\boxed{d_{\rm nr}=u(E)+g_S+\sum_{p\in T}(n_p-1).}$$

这里只用了上述普通模型的严格正合列、范数赋值和奇次数常数范数，没有使用 GRH。

## 2. 与 BK 上界的精确差

KSW Proposition 3.1（转述 Brumer–Kramer Proposition 7.1）针对所有位均满足局部 Kummer image 条件的 canonical $\operatorname{Sel}_2(E/\mathbb Q)$，在 $E(\mathbb Q)[2]=0$ 时给出
$$B_{\rm BK}:=u(E)+g+\#\Phi_m+\sum_{p\in\Phi_a}(n_p-1)
 \;\geq\;\dim\operatorname{Sel}_2(E/\mathbb Q),$$
其中 $\Phi_a$ 是 additive reduction 素数集，$\Phi_m$ 是 multiplicative reduction 且 $v_p\Delta$ 为偶数的素数集。

令 $M=T\setminus\Phi_a$ 为所有乘法约化坏素数。两式相减得到
$$\boxed{d_{\rm nr}-B_{\rm BK}
 =g_S-g+\sum_{p\in M}(n_p-1)-\#\Phi_m.}$$

因此局部化类秩差和乘法素数处的分裂项都不能省略。特别地，范数平方条件本身并不使 BK 不等式自动适用于 closed 模型。

## 3. 可复算的真实曲线反例

取
$$E:y^2=x^3-x-1,\qquad f=x^3-x-1,\qquad K=\mathbb Q[x]/(f).$$

由于 $f(1)=f(-1)=-1$，三次多项式无有理根，故不可约且 $E(\mathbb Q)[2]=0$。

`CounterexampleProbe.gp/.log` 给出以下用于核对的数据：

- $\operatorname{disc}(f)=\operatorname{disc}(K)=-23$，签名为 $(1,1)$，故单位秩为 $1$；
- `bnf.no = 1`，且 `bnfcertify(bnf) = 1`，所以 $g=0$；其任意局部化的类群也平凡，故 $g_S=0$；
- $2$ 在 $K$ 中惯性：唯一素理想有 $(f,e)=(3,1)$，故 $n_2=1$；
- $23$ 上有两个一次素理想，$(f,e)$ 分别为 $(1,1)$、$(1,2)$，故 $n_{23}=2$；
- $\Delta_E=-368=-2^4\cdot23$；`ellglobalred` 返回同一极小模型，`elllocalred(E,23)` 给出 Kodaira 类型 $I_1$（乘法约化），`elllocalred(E,2)` 给出 additive reduction；
- 所以 $\Phi_m=\varnothing$、$\Phi_a=\{2\}$，而 $n=\#\Phi_m+(n_2-1)=0$。BK 上界为
  $$B_{\rm BK}=g+u+n=0+1+0=1.$$

这里 $T=\{2,23\}$、$|T|=2$、$|S|=n_2+n_{23}=3$。严格正合列给出
$$d_{\rm cl}=1+3+1+0=5.$$
常数截面及其赋值含量给出范数像维数 $2+1=3$，故普通 norm-restricted closed 模型有
$$d_{\rm nr}=5-3=2.$$
可直接核对一般差公式：$2-1=0+(2-1)-0$。因此
$$\boxed{d_{\rm nr}=2>B_{\rm BK}=1.}$$

这精确否证了以下普遍命题：上述普通 norm-restricted closed 群总能与 canonical Selmer 群识别，从而继承 BK 上界。它不依赖 Elkies28 的未证 bridge，也不声称已经以 Lean 实现这个小曲线的全部对象识别。

## 4. 对 Elkies28 路线的实际含义

若另行人完成 Elkies28 的 H2 ordinary-$K_{28}$/S-unit/norm 接线，则已有计数 $|S|=26$、$|T|=12$、$u(E_{28})=2$ 使第 1 节公式变为
$$d_{\rm nr}=2+g_S+(26-12)=16+g_S.$$
这解释了候选常数 $16$ 的来源，而不是把它提升为已证项目定理。

与 $B_{\rm BK}=g+8$ 比较，模型界之差为
$$16+g_S-(g+8)=8+g_S-g.$$
在 $g=20$ 的尖锐情形，沿这条闭范数模型达到 $28$ 恰好需要 $g_S\le12$；仅知道 $g_S\le g\le20$ 完全不够。常数 $-1$ 见证所给的“至少去掉一维”不能把旧 closed 假设 `bk : NormalSel <= g+8` 修复，因为该旧假设本来就不能由 BK 用于 closed 对象。

这是一条路线选择结论，而不是否证：

- 若能独立证明 $g_S\le12$，闭范数模型路线可达到所需的 $28$（H2 仍是独立必要条件）；
- 若不做局部化类群削减，就不能借 BK 或局部 Kummer 的名称跳过相应工作；
- 反例没有证明 Elkies28 上 $g_S>12$，也没有证明附加局部 Kummer 条件无效。

## 5. 文献与原文访问边界

- Klagsbrun–Sherman–Weigandt, *The Elkies Curve has Rank 28 Subject only to GRH*, arXiv:1606.07178v1，第 3 节及 Proposition 3.1：<https://arxiv.org/html/1606.07178v1>。本地 `KSW-section3.txt` 是直接从 HTML 抽取的完整第 3 节，包含 canonical Selmer 定义及 BK 假设。
- Bhargava–Shankar–Taniguchi–Thorne–Tsimerman–Zhao, arXiv:1701.02458v1，Theorem 5.2，独立转述了更粗糙形式的 BK 界及 étale cubic algebra 表述：<https://arxiv.org/html/1701.02458v1>。本地 `BSTTZ-section5.2.txt` 保存了上下文。
- 曾按准确 DOI 请求 Project Euclid 上 Brumer–Kramer 原文，但站点返回 Incapsula 人工挑战，未绕过。因此本报告核对的是 KSW 对 Proposition 7.1 的完整转述及另一独立文献转述，**没有声称逐行审计了 1977 原文**。

## 6. 执行命令、收据与 hash

所有命令均在本目录 `.ultramath/smx441els/m3/` 下运行。

```bash
curl -fsSL --max-time 40 https://arxiv.org/html/1606.07178v1 \
  -o ksw-1606.07178v1.html
curl -fsSL --max-time 40 https://arxiv.org/html/1701.02458v1 \
  -o bhargava-1701.02458v1.html
python3 extract_sources.py
/usr/bin/time -f 'elapsed=%e sec maxrss=%M KiB' \
  -o CounterexampleProbe.time \
  gp -q -f CounterexampleProbe.gp > CounterexampleProbe.log 2>&1
sha256sum -c SHA256SUMS
```

最终 GP 收据包含 `bnfcertify = 1`、`all numerical assertions passed`，耗时 $0.02$ 秒、最大 RSS $18{,}956$ KiB。另检查日志没有 GP `***` 诊断。主要 SHA-256（完整清单见 `SHA256SUMS`）为：

```text
0045681724722ed2dcda47b743d7dbf8df02f2665ba46d85bb12f945d63a4e8e  CounterexampleProbe.gp
ad4cf446482b6d2ba29083040e6d2ff3c87296550783922525803704c52b3d76  CounterexampleProbe.log
4e486dfd353d664720e41f55be207d7bf6bec5dcfc5c91a569b199ebac2614eb  ksw-1606.07178v1.html
27030144985eded3fa84922ab05f16bd7f5611a895d25aded6fb0ff091c0c340  KSW-section3.txt
30b715d298a9b307db5575f212c3f8a976fd5e0474fb877994e2ae9c80060f4e  bhargava-1701.02458v1.html
94681605df616ae519cf4d319bf09e83bfef90de25c221e98052684900bc25b6  BSTTZ-section5.2.txt
```

本轮没有新增或修改 Lean 文件，没有运行大量 Mathlib 编译，因而没有可宣称的 `#print axioms` 新结果；也没有使用 `sorry`、新公理、GRH、`native_decide` 或 opaque shortcut。PARI 计算是有外部收据的小域/曲线核算，不是 Lean kernel 证明。
