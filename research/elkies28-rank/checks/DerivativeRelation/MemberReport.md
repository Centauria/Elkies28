# 三个大 ramified primes 的 derivative relation：真实类群商中 rank-3 的精确否证

## Scope / outcome

本方向没有证明 `Module.finrank ℤ ...elkies28.Point = 28`，没有证明 `OMA.solution`，也没有建立
`NormRestrictedSelmer` 到 S-unit 模型的接线或任何 `dimNormRestricted` 数值上界。

得到的是一个与 Elkies28 的真实 K28 maximal model 直接相关的、无需 GRH 的精确否证：

> 令 `r1,r2,r3` 为三个大坏有理素数上的 ramified degree-one prime ideals，令 `S0` 为九个小坏有理素数上的全部 20 个 primes。则在 `Cl(O_K,S0)/2 Cl(O_K,S0)` 中
>
> `[r1]+[r2]+[r3]=0`。
>
> 因而三条类在该真实类群商中的 rank **至多 2，绝不可能为 3**。

这否定的是“三条大 ramified classes 在**真实** `S0` class-group quotient 中独立成三维”的解释；它不断言 `g_S>12`，也不排除其它数学路线证明上界。

**Presentation/lift 范围必须分清。** 若旧矩阵 cokernel 记为 C，只有满射 `C -> Cl(O_K,S0)/2` 且可能尚有未知关系核，那么三个 lifts 在 C 中仍可能 rank 3，尽管它们在真实商中的和为 0（此时 lifts 之和位于未知关系核）。因此本结果**不否定 presentation-level lifts 的 rank-3 证书可能性**，也不能把实际类群 rank 与矩阵中 lift rank 混为一谈。任何这种证书仍需严格证明满射、lifts 的代表关系及 quotient accounting。

## Field data and exact principal ideal

使用现有 `BigPrimeProbe.gp` 的同一个 `h` 与 `nfinit([h,P])` maximal model。记 `theta` 为 `h` 在 K 中的根，
`a` 为 `x` 的系数。计算核对

```
disc(h) = -4*a^3-27*b^2 = D * index^2
index = 64023127168000
index = 2^10 * 5^3 * 7^2 * 11 * 13^2 * 17^2 * 19
D = 2^3 * 17 * 19 * 48463 * p1 * p2 * p3
Norm_{K/Q}(h'(theta)) = -disc(h).
```

这里 `p1=20650099`、`p2=315574902691581877528345013999136728634663121`、
`p3=376018840263193489397987439236873583997122096511452343225772113000611087671413`。
三个 `pi` 都满足 `v_pi(D)=1` 且 `gcd(pi,index)=1`。它们与 `2,17,19,48463` 的并集恰为 D 的全部有理素数支撑。

`DerivativeRelation.gp` 对有理素数集合

```
{2,5,7,11,13,17,19,48463,p1,p2,p3}
```

中的每个 `p` 枚举 `idealprimedec(K,p)`，逐项计算 `nfeltval(K,h'(theta),q)`，以这些赋值构造理想 Q，
最后用 `idealhnf(K,Q)=idealhnf(K,h'(theta))` 比较**完整主理想**，而不是只比较范数。
三个大素数处的输出均为：

```
residue_degrees=[1,1]  ramification=[2,1]  derivative_valuations=[1,0]
```

故若 `ri` 指每行第一个（ramified）prime，精确等式为

```
(h'(theta)) = J_small * r1 * r2 * r3,
```

其中 `J_small` 的全部 prime support 位于

```
{2,5,7,11,13,17,19,48463}
```

之上；这些是 `S0` 覆盖的九个小有理素数集合 `{2,3,5,7,11,13,17,19,48463}` 的子集。

## Independent arithmetic cross-check（不调用 PARI）

`DerivativeArithmetic.py` 只使用 Python 整数和模运算，独立核对上述判别式与 index 恒等式、D 的分解指数、
三个大 `pi` 与 index 互素，以及重根/单根结构。对 `h=x^3+a*x+b`，由

```
h-(x/3)h' = (2*a/3)x+b
```

直接取 `r=-3*b/(2*a) mod p`，并验证 `h(r)=h'(r)=0 mod p`、`s=-2r`、`h'(s)!=0 mod p`
及 `h=(x-r)^2(x-s) mod p`。因此 ramified prime 整除 `h'(theta)`，另一个 degree-one prime 不整除它。
又因 `v_p(Norm h')=v_p(disc h)=1`，两个 residue degree 都是 1，赋值只能分别为 1 和 0。
其余支撑由 `Norm(h')=-disc(h)` 的完全有理整数分解限定在上述小集合。这个论证与 HNF 重建共同给出同一等式。

## Class-group consequence

在主理想类群中，等式给出 `[r1][r2][r3][J_small]=1`。映到 `Cl(O_K,S0)` 时，`J_small` 消失，因为其全部 support 已局部化。
再映到 mod-2 商即得三个 images 之和为 0。这个关系在任意进一步 quotient 中仍成立。

另外，每个大素数的分解 `(pi)=ri^2*ui` 给出 `ui` 的 mod-2 image 为 `2[ri]=0`。
因此新增六个大 degree-one primes 时，真正被 quotient 掉的子空间仅为

```
V = span{[r1],[r2],[r3]},  dim_F2(V) <= 2.
```

所以真实类群商中的 `dim V=3` 是假命题。任何声称在**该真实 quotient** 中算出 rank 3 的证书都必须有误（或说的不是同一个 quotient）。

若记 `H0=Cl(O_K,S0)/2`，全 S 的相应真实 quotient 是 `H0/V`。只使用这里的实际 images、现有条件式输入 `dim H0<=15`
以及一个额外的 `dim V=2` 证明，至多经此推出 `g_S<=13`、候选公式至多给 `16+13=29`；当前也没有 `dim V>=2` 的证明。
所以**本结果本身不提供新的数值上界**，existing `g_S<=15`、candidate `31` 不能仅借实际类群中的这条和关系自动改进。

再次强调，这不排除在 incomplete presentation C 中找到 rank-3 lifts 并借额外未知关系核得到更强商上界；那是另一种 statement，
必须由该 presentation 自己的严格 surjection/lift/relation 证书判断，不能用上述 `dim V<=2` 一句话否决。

## Lean check

`DerivativeRelationNoGo.lean` 形式化了抽象推论：任意 `F2`-module 中若 `x+y+z=0`，则 `![x,y,z]` 不 linearly independent。
这**不声称**已经在 Lean 中形式化 K28 的 ideal identity。命令：

```
lean DerivativeRelationNoGo.lean > DerivativeRelationNoGo.log 2>&1
```

成功（仅一条 unnecessarySimpa linter warning），输出：

```
'not_linearIndependent_three_of_sum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

无 `sorryAx`、无新 axiom、无 `native_decide`。

## Reproduction and execution receipts

在本目录执行：

```
gp -q DerivativeRelation.gp > DerivativeRelation.log 2> DerivativeRelation.stderr
# 检查 log 末行 DERIVATIVE_RELATION_CERTIFICATE_OK；stderr 只有 parisize warnings
python3 DerivativeArithmetic.py > DerivativeArithmetic.log
# 末行 DERIVATIVE_ARITHMETIC_OK
lean DerivativeRelationNoGo.lean > DerivativeRelationNoGo.log 2>&1
sha256sum -c SHA256SUMS
```

成功 GP 运行的 `DerivativeRelation.time` 记录 exit status 0、user 0.01s、system 0.01s、max RSS 15396 KiB。
没有运行 default `bnf`、无界关系枚举、随机重启或大 residual factorization；全部计算有限且有精确 equality checks。

`SHA256SUMS` 记录脚本、日志及 Lean 文件的 hash。旧 README 中所列 matrix nullity、GRH generation、S-unit bridge 均未被本计算复证或消解。

## 仍未闭合的条件

1. 旧 localized presentation 的 GRH generation 与 Lean import；本否证不使用也不解决它们。
2. 实际 e28Normal/factor 到 ordinary K28/S-unit/norm exact model 的接线，candidate `16+g_S` 尚非曲线定理。
3. `V` 的实际维数未知，只知 `<=2`；没有求出三条单独 class vectors，也没有声称 `g_S<=13`。
4. K28 derivative ideal identity 尚未翻译为 Lean number-field 声明；Lean 文件只覆盖其后继的线性代数 no-go。
5. 主 rank=28 与 OMA.solution 全部仍未解决。
