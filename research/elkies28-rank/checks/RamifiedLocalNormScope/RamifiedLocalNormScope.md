# 大分歧类的二维判据与局部范数 no-go

## 结论和范围

本轮完成两件互不冒充的事项：

1. **Lean 核证的精确二维判据。** 在任意 `ZMod 2`-模 `V` 中，若
   $$x+y+z=0,\qquad x,y,z\ne0,$$
   则 `finrank_span_triple_eq_two` 证明
   $$\dim_{\mathbb F_2}\operatorname{span}\{x,y,z\}=2.$$
   证明中先排除 $x=y$（否则由 $x+x=0$ 和原关系得 $z=0$），所以 $x,y$
   线性无关；而 $z=x+y$。因此不需要额外的两两不同或三元独立性证书。
   这正好补足既有 derivative relation 的抽象线性代数部分，但 **derivative
   的理想恒等式仍是外源 GP 事实，没有被本文件导入为 Lean 定理**。

2. **一个准确否证。** 对三个大分歧素数 $p$，不可能靠局部范数同余
   排除“$\mathfrak r_p$ 主”。方程 $N(\alpha)=\pm p$ 在每个局部域甚至
   局部整环中均有解（见下文逐项构造）。所以继续寻找模一个小素数的
   norm-form obstruction 不会抵达非主性。这个否证不给出 $\mathfrak r_p$
   主，也不决定任何类群维数。

没有证明 `Module.finrank ℤ elkies28.Point = 28`、`OMA.solution`、`T.ncard = 26`、
`g_S ≤ 12` 或任何 Selmer 数值上界。

## Lean 实际核证的数值部分

`RamifiedLocalNormScope.lean` 另证明：

- `big0 = 20650099` 为素数，两个更大因子复用已有 Pratt/Lucas 证书；
- `Dfield_eq_discFactors_prod` 给出整数恒等式
  $$D_{\rm named}=2^3\cdot17\cdot19\cdot48463\cdot20650099\cdot P_1\cdot P_2.$$
  这里 $P_1=315574902691581877528345013999136728634663121$，
  $P_2=376018840263193489397987439236873583997122096511452343225772113000611087671413$；
- `mem_discFactors_of_prime_dvd` 证明该含重数列表穷尽命名整数 `Dfield`
  的所有素因子。

**严格界限：** 这些 Lean 定理没有证明 `Dfield = NumberField.discr K`；
该等号仍采用现有 GP `nfinit` 计算。split3 的素理想分解也没有在这里变成
Lean 定理。Lean 核证的是整数恒等式、素因子完备性和抽象线性代数，不是外源
field-specific 数据。

最终日志 `RamifiedLocalNormScope.check.log` 中五个 `#print axioms` 均只有
`propext`、`Classical.choice`、`Quot.sound`（纯整数恒等式仅 `propext`）。

## 为什么局部范数 obstruction 不存在

固定一个大分歧 $p$，并设 $\mathfrak r_p$ 主。因为 $\mathfrak r_p$ 整且
degree-one，生成元 $\alpha$ 是整元素且 $N(\alpha)=\pm p$。以下证明这个
必要条件在任何局部位都不能被排除。考虑 $K\otimes_{\mathbb Q}\mathbb Q_q$
的各个局部域分量。

### 非分歧有限位

此时 $q\ne p$，故 $\pm p$ 是 $q$-进单位。每个局部分量 $E/\mathbb Q_q$
均非分歧。非分歧扩域的范数在整数单位群上满射，所以可在第一个分量取整
单位，使其范数为 $\pm p$，其他分量取 $1$。满射的标准直接证明如下：剩余
域范数满射；对 $n\ge1$，由 $1+a\pi^n$ 诱导的主单位分层映射是剩余域迹
$$\operatorname{Norm}(1+a\pi^n)\equiv1+\operatorname{Tr}(a)\pi^n
 \pmod{\pi^{n+1}},$$
剩余域迹满射。逐层修正并用整数环完备性收敛，即得全体单位的原像。

### 分歧有限位 $q\ne p$

现有 `split3.stdout` 对每个 `Dfield` 素因子都列出了至少一个同时满足
$e=f=1$ 的素理想。这里两个条件都需要：只有 $f=1$ 仍然可能是分歧二次
分量，而 $e=f=1$ 才保证相应局部分量就是 $\mathbb Q_q$。在这个分量放
$\pm p$（它是 $q$-进整单位），所有其他分量放 $1$。乘积范数即为 $\pm p$。

### 位 $q=p$

局部分解具有 $(p)=\mathfrak r^2\mathfrak u$，两个剩余次数都为 $1$。
故局部分量是一个全分歧二次局部域 $E/\mathbb Q_p$ 与一个分裂分量
$\mathbb Q_p$。取 $E$ 的整数 uniformizer $\pi$，则
$N_{E/\mathbb Q_p}(\pi)=p\,c$，其中 $c\in\mathbb Z_p^\times$。在分裂
分量放 $c^{-1}$（仍是整单位），即得范数 $p$；再乘以 $-1$ 可得 $-p$。
因此这里连局部整性也不构成 obstruction。

### 无穷位

$K$ 是三次域，至少有一个实嵌入；现有项目也另有全实性结果。在实分量放
$\pm p$，其他分量放 $1$ 即可。

### 可满足性清单的独立检查

`verify_local_norm_scope.py` 不重算分解：它固定输入 SHA-256，解析现有
`split3.stdout`，核对 `Dfield` 的七个不同素因子每一行都有 $e=f=1$ 的
分量，并核对三个目标均为两个 degree-one primes、e 分别为 $2,1$。输出是
`COVERAGE_OK`，并明确打印 `EXTERNAL_SCOPE`。整数乘积同时由上述 Lean
定理核证。

## 与“模二非零”目标的区别

上述 no-go 的直接对象是“主理想生成元的范数 $N(\alpha)=\pm p$”。
在 $C_{S_0}/2C_{S_0}$ 中非零是更强条件：还必须排除
$$\mathfrak r_i=\mathfrak a^2(\alpha)$$
的平方类情形（以及局部化后的对应表达）。因此普通非主性本身也不够。
本轮没有把局部结论误用于这个更强目标。

令 $\rho_i$ 表示三个大 ramified primes 在真实
$\mathrm{Cl}(\mathcal O_{K,S_0})/2$ 中的像，并采用外源 derivative identity
给出的 $\rho_1+\rho_2+\rho_3=0$。编译过的二维判据把剩余工作精确化为：

1. 第一个未闭合证书：$\rho_{20650099}\ne0$；
2. 随后需要：$\rho_{P_1}\ne0$；
3. 最后一个未闭合证书：$\rho_{P_2}\ne0$。

等价地，每一个非零性都可由实际类群上一个在对应 $\rho_i$ 取 $1$ 的
$\mathbb F_2$-同态见证。当前没有这三个实际类群输入中的任何一个。故本轮
仍不决定 `dim span` 是 `0/1/2` 中哪一个，也不推出 `g_S=13`。

## 再现命令

在本目录执行：

```bash
bash reproduce.sh
```

该脚本设置现有 `.scratch/descent-export` 的只读 olean 搜索路径，顺序运行
一次 Lean 编译和上述 Python 只读检查，并打印源文件与输入 hash。独立收据是
`reproduce.log` 和 `SHA256SUMS`。未使用 `sorry`、`admit`、`native_decide`、
新公理、opaque proof 或上游 `mordell_weil`。
