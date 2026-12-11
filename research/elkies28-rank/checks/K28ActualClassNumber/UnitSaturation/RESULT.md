# 单位子格的 2、3 饱和证书

## 范围

这是实际数域的一个有界外部算术组件，**不是实际 ordinary 类数证明**。令
\(u=\alpha\) 表示项目定义的原始 `K28RawPrincipalRelations.rawAlpha =
-（theta+k）/c1`，不额外除以 `dn`。由两个已核实的整数行关系得到
\(u_3=\prod_i(a_i+b_i\alpha)^{w_{3,i}}\) 和
\(u_4=\prod_i(a_i+b_i\alpha)^{w_{4,i}}\)，终止行本身除外。

本组件验证：\(u_3,u_4\in\mathcal O_K^\times\)，它们在
\(\mathcal O_K^\times/\{\pm1\}\) 中自由秩为 2，并且它们生成的子格在当地商中的指数 I 满足
\[
  \gcd(I,6)=1.
\]
因此排除了 2、3 饱和方向的失败。**不声称 I 已知、5 及以上素处的饱和、真实 regulator、classNumber、 ordinary generation 或整数核精确性。** 本组件没有 BNF 或 GRH 输入，也不会关闭原任务的红色节点；Lean 中尚未新增该单位命题的形式化定理。

公开入口：[replay.py](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/replay.py)。全部核验步骤见[重放说明](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/README.md)。

## 数据如何从真实矩阵进入证书

- [rebuild_weights.py](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/rebuild_weights.py) 对两份 `K28ROWORDER2` 数据逐行读取、检查行号/终止行/操作形状，以当前实际导出的 `FullData.A` 重新计算 primitive 终止行，并检查实际被排除的原行。它不把文件名或已有报告当作身份证明。
- 按代码页以前的 307 列补零，`*(17 mod 2^k)` 的 64×64 block、128×64 合成交换和 64 位 chunk 索引得到原始 92945 列表示。w=307 不在 `(0)...(64)...(384)` 交错矩阵插补范围中；完整 n=92638=57×1024+334。此映射也被独立源解码器使用，当前实际矩阵逐项对比为 149155×92638、2848019 个非零项。
- 初值取负的证书 denominator，反向操作 `w[src]-=w[dst]*a`。不以证书头的小数 gcd 证明 primitivity，而是对真实 primitive 整行求 gcd。随后逐行验证原始 CSR，并分别检查 u3、u4 的全部 92945 列整数加权和为零。小的已知例子先检查了零列、逆序和系数方向。
- 成形输出是纯文本 GP 权重和逐 token 的 `pilot-support.txt`，不依赖子代理私有 JSON、路径或已有打印摘要。支持行数分别是 78261、78262，并集 78263，非零权重合计 156523；规范化 LF 支持文件 SHA-256 为 `88fc5090a979c6f6b4b9d127d535f883f0ec71b8719785e20cf88941e93ae114`。旧历史文件多出的 156523 个 CR 字节造成过文本换行 hash 差异；逐规范化行比较完全相同后再统一为 LF，未更改任何权重数值。这些数字不是隐藏前提，而是重放时逐行检查的结果。

## 为什么两个元素真是数域单位

[certify_raw_units.gp](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/certify_raw_units.gp) 使用实际 f、h、D、index 除数表和 raw isomorphism。它要求精确审阅的 PARI/GP 2.18.1，设置 `factor_proven=1`，校验 discriminant、[3,0] 签名、index，并要求 `nfcertify(K)==[]`。特别地，必须检查 `iso=-（x+k）/c1`，防止共轭根对象被误替换。

对于支持集合的每一行，检查 `nfeltnorm(a+b*iso)=nn/dn`。用给定数域最大阶的实际素理想分解和 `nfeltval` 检查全部关系所支持的 degree-one 素理想分支。通过分数理想完整 HNF 以及 `nf/ideal` 一致性，核实未列出的 degree-two 分支和其余素理想 valuation 为零，`q.e=q[3]`、`q.f=q[4]` 是该版本接口的实际取下标检查，而非猜测。特殊性素数及其分歧由完整分支循环处理。

两个加权映射都对所有分支求和；每个映射含 119589 个分支键，要求全部加权和为零。因此 \((u_j)=(1)\)，不是单纯从有理 norm ±1 猜测单位：由 \((u_j)=(1)\)，u_j 及其逆都在最大阶中。结论才是普通数域单位群成员。

GP 可能报错仍以退出码 0 结束，所以入口必须拒绝 `***`/错误 stderr，并完整加载权重、检查计数与最终完成标记。不能只看某个打印行或 RC=0。

## 有限域排除 2、3 次幂关系

[residue_saturation.py](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/residue_saturation.py) 从上述同一权重逐位重现原始元素在三个分裂嵌入中的像。它重新检查每个原始行的 `nn`、`dn` 有理 norm 恒等式；用试除证明 q=1000001137 为素数，并用整数模算术检查 h(X)=∏(X-root)（mod q），根为 `[250736061,761205342,988060871]`。Fermat 指数及加减乘都在整数中计算，无浮点或概率素数证书。

它同时逐文件逐数字比较 GP 权重和矩阵导出的最大整数权重，避免“两个文件计数一样所以相同”。它还把 GP 用的权重与支持集合完整连接，而不仅检查 p 次幂关系。

在三个真实嵌入取两个二次特征。得到的 F2 行向量为 (1,1)、(1,0)，行列式为 1。若 `u3^a u4^b=±1`，二次特征先排除 a 或 b 为奇数；对偶指数关系重复这个过程，结合实三次域不出现 v²=-1、v²=1 蕴含 v=±1，证明秩确为 2，从而 I 是有限的。

若 p=2 或 3 且 p 整除 I，则存在非零指数向量（按 ±1 扭结修正），使相应的 `u3^a u4^b` 成为 p 次幂。p=2 时所有三个 nonzero F2 类都逐一给出某个二次特征为 -1；q≡1 mod 4 保证 -1 不改变二次特征。p=3 时四个射影类逐一给出某个三次特征不为 1；-u=(-v)^3 处理扭结。故 p 不能整除 I。

[check_q_receipt.py](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/check_q_receipt.py) 以另一个实现重新计算根、分裂、原始元素像、素数、所有二次/三次特征和全部射影分类，不信任主程序打印的期望答案。这里只排除 p=2,3，不能把 `gcd(I,6)=1` 改写成满单位基。

## 重放状态与命令

**完整无缓存公开入口已实际通过。** 运行中使用 CPython 3.12.14、仓库固定的 Lean 4.36.0 / Lake / Mathlib，以及原生 PARI/GP 2.18.1（实际 banner 为 2.18.1 alpha、mingw x86-64 / GMP 6.1.2、threading engine single）。没有 uv、Conda、M4RI、Python 第三方库、Bash、GRH 或 BNF 输入。

本次从六个原始文件重新解包，并执行统一入口（这里不换行截断参数）：

```text
D:\Spaces\Lean\Elkies28\.venv\Scripts\python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/replay.py --data D:\Spaces\Lean\Elkies28\.scratch\k28-odd-primary-index\unit-full-input-20261211-102429-763 --row3-certificate D:\Spaces\Lean\Elkies28\.scratch\k28-odd-primary-index\unit-full-input-20261211-102429-763\dixon-extra3-windows.cert --gp C:\Users\centa\AppData\Local\Temp\k28-native-pari2-88c4bcad346a\gp64-readline-2-18-1.exe --output D:\Spaces\Lean\Elkies28\.scratch\k28-odd-primary-index\unit-public-full-20261211-102429-763
```

- 驱动外层：UTC `2026-12-11T10:24:30.5434651Z–10:31:11.3018327Z`，exit **0**，约 401 秒。私有收据为 `.scratch/k28-odd-primary-index/unit-public-full-20261211-102429-763.txt`。
- 证据明确写出 `VERIFIED_WEIGHTS_DIR_REUSE=False`。没有读取此前生成的整数权重。
- 重新执行当前 Lean 矩阵导出，并接受已有固定导入缓存；独立源解码器逐行比较全部 149155 行、92638 个保留列以及全部 2848019 个非零项。这里区分了 fresh evaluation 和已有 import cache，不冒充整个仓库的 cold build。
- 从原始证书反向构造两个整数关系，实际检查全部 **92945** 个原始列的整数加权和为零。此阶段为 `10:24:57.595626Z–10:28:22.264732Z`，exit 0，直接子进程峰值 **1305.96484375 MiB**。
- 原生 GP 得到 `ALL_PRIME_BRANCHES_COUNTED 119589 119589` 和 `RAW_ALL_BRANCH_UNIT_CERTIFICATION_COMPLETE 119589 119589`；`10:28:22.276131Z–10:30:07.141051Z`，exit 0，子进程峰值 **1551.4375 MiB**。
- 有限域步骤逐数字对齐全部 GP 权重及主整数权重，检查所有 149155 行 norm 关系，并完成全部三个二次类和四个三次射影类；`10:30:07.142052Z–10:31:11.245327Z`，exit 0，峰值 **40.15625 MiB**。
- 第二个低层实现独立重算特征、射影分类与实三次域判定，得到全部七个 `INDEPENDENT_NONPOWER_CHECK`；exit 0。每个子阶段 stderr 都为空。入口还要求预期的全部最终标记，不允许仅凭 GP 的退出码 0 接收证书。
- 峰值数字均为各直接子进程的 `PeakWorkingSetSize`，不是全宿主机的聚合峰值。重放不设置算术时间截断。

另一次显式 `--verified-weights-dir` 续跑在 `10:18:05.120433Z–10:20:32.983237Z` 完成，exit 0，明白标出 `VERIFIED_WEIGHTS_DIR_REUSE=True`。它保留为缓存边界的交叉检查，不冒充上述无缓存重放。

子进程环境每次都清除 `PYTHONOPTIMIZE`，开头独立检查 `sys.flags.optimize == 0`。另做过实际拒绝测试：在父环境 `PYTHONOPTIMIZE=1` 下，子解释器断言仍有效，合成的额外尾部原始 CSR 记录被拒绝。该测试只检查输入/解释器边界，不是 K28 算术结果。

来源提交固定为 `db61ae9bce9be094c1c7be671620adcb1a8f6583` 之后的本组件；Python 配置提交 `2a1c0d4` 已独立存在。Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 不改变。本目录没有新的 Lean 声明，所以没有可冒充的 theorem 或 axiom 收据；现有矩阵/二主分量结果见 [K28GlobalIndex/RESULT.md](research/elkies28-rank/checks/K28GlobalIndex/RESULT.md)。

独立源码审查位于私有 `.scratch/k28-odd-primary-index/unit-public-review/report.md`。主代理还重新读取并复核了上述真实算术收据；没有把审查者的自述代替实际重放。早期错误的额外 `/dn` 归一化及未完成入口的错误收据均不当作本组件的数学反例或成功证明。失败尝试的日志与输入包都不加入 Git；只提交源文件、重放说明和结果报告。

## 外部输入

输入是原始整数关系数据、原始 CSR、单位消元操作和两份 signed row-order 证书，共六个文件；不包含巨大转换矩阵。候选输入 zip 位于 [k28-unit-saturation-inputs.zip](.scratch/k28-odd-primary-index/k28-unit-saturation-inputs.zip)，大小 117773648 bytes，SHA-256 `1465e0ee324d10ccff761e8af33c49841de10920e68411c3c24a5cbc6b5da648`。它不入 Git，也不包含 cache manifest 或运行日志。

| 文件 | bytes | SHA-256 |
|---|---:|---|
| RelationInput.txt | 12337996 | 2cc1ec511aa82086c32fc68e846ed05f12a965a91cdff16ef122ccb0324a4c1a |
| RelationInteger.csr | 17641518 | c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1 |
| v2minor.ids | 580057 | 455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f |
| inact64.ops | 25338766 | 3e74455a4149990d3ee4c5dcfb6d32f9e6f3d93c42ad251caa8d3cf5f56a8236 |
| dixon-extra4-full.cert | 88552493 | 83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2 |
| dixon-extra3-windows.cert | 88560746 | c6b6277ce839e28983d7ba932acb695d0c3d6d8004cddef5056d400acab4b95c |

哈希用于识别输入；数学有效性来自上面的逐项重建、整数核核验、理想分支核验及独立有限域检查。
