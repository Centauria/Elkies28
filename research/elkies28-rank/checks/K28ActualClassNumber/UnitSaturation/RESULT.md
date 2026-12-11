# 单位子格的 2、3 及选定高素数饱和证书

## 范围

这是实际数域的一个有界外部算术组件，**不是实际 ordinary 类数证明**。令
\(u=\alpha\) 表示项目定义的原始 `K28RawPrincipalRelations.rawAlpha =
-（theta+k）/c1`，不额外除以 `dn`。由两个已核实的整数行关系得到
\(u_3=\prod_i(a_i+b_i\alpha)^{w_{3,i}}\) 和
\(u_4=\prod_i(a_i+b_i\alpha)^{w_{4,i}}\)，终止行本身除外。

本组件验证：\(u_3,u_4\in\mathcal O_K^\times\)，它们在
\(\mathcal O_K^\times/\{\pm1\}\) 中自由秩为 2。令它们生成子格在满单位格中的有限指数为 I。基础证书给出 \(\gcd(I,6)=1\)，附加的高素数证书记录合并给出
\[
  \gcd(I,30030)=1,
  \qquad 30030=2\cdot3\cdot5\cdot7\cdot11\cdot13.
\]
因此排除了 2、3、5、7、11、13 整除 I 的可能。**不声称 I 已知、未测试素数的饱和、满单位基、真实 regulator、classNumber、ordinary generation 或整数核精确性。** 本组件没有 BNF 或 GRH 输入，也不会关闭原任务的红色节点；Lean 中尚未新增该单位命题的形式化定理。

公开入口：[replay.py](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/replay.py)。全部核验步骤见[重放说明](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/README.md)。

## 数据如何从真实矩阵进入证书

- [rebuild_weights.py](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/rebuild_weights.py) 对两份 `K28ROWORDER2` 数据逐行读取、检查行号/终止行/操作形状，以当前实际导出的 `FullData.A` 重新计算 primitive 终止行，并检查实际被排除的原行。它不把文件名或已有报告当作身份证明。
- 按代码页以前的 307 列补零，`*(17 mod 2^k)` 的 64×64 block、128×64 合成交换和 64 位 chunk 索引得到原始 92945 列表示。w=307 不在 `(0)...(64)...(384)` 交错矩阵插补范围中；完整 n=92638=57×1024+334。此映射也被独立源解码器使用，当前实际矩阵逐项对比为 149155×92638、2848019 个非零项。
- 初值取负的证书 denominator，反向操作 `w[src]-=w[dst]*a`。不以证书头的小数 gcd 证明 primitivity，而是对真实 primitive 整行求 gcd。随后逐行验证原始 CSR，并分别检查 u3、u4 的全部 92945 列整数加权和为零。小的已知例子先检查了零列、逆序和系数方向。
- 成形输出是纯文本 GP 权重和逐 token 的 `pilot-support.txt`，不依赖子代理私有 JSON、路径或已有打印摘要。支持行数分别是 78261、78262，并集 78263，非零权重合计 156523；规范化 LF 支持文件 SHA-256 为 `88fc5090a979c6f6b4b9d127d535f883f0ec71b8719785e20cf88941e93ae114`。旧历史文件多出的 156523 个 CR 字节造成过文本换行 hash 差异；逐规范化行比较完全相同后再统一为 LF，未更改任何权重数值。这些数字不是隐藏前提，而是重放时逐行检查的结果。

## 为什么两个元素真是数域单位

[certify_raw_units.gp](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/certify_raw_units.gp) 使用实际 f、h、D、index 除数表和 raw isomorphism。它要求精确审阅的 PARI/GP 2.18.1，设置 `factor_proven=1`，校验 discriminant、[3,0] 签名、index，并要求 `nfcertify(K)==[]`。特别地，必须检查 `iso=-（x+k）/c1`，防止共轭根对象被误替换。

对于支持集合的每一行，检查 `nfeltnorm(a+b*iso)=nn/dn`。用给定数域最大阶的实际素理想分解和 `nfeltval` 检查全部关系所支持的 degree-one 素理想分支。完整 HNF 和下一节的实际 norm 平衡共同核实剩余分支和其余素理想 valuation 为零，`q.e=q[3]`、`q.f=q[4]` 是该版本接口的实际取下标检查，而非猜测。特殊性素数及其分歧由完整分支循环处理。

两个 degree-one 加权映射各有 119589 个键并要求加权和为零，但仅这一点不能排除高剩余次数分量。修订版实际计算原始分子、分母涉及的全部分支，按 `q.f * nfeltval` 累加有理 norm；**52,161 个有理素数位置的加权 norm 余额都必须为零**。完整原始 HNF 又限定了每一行的估值支持。degree-one 映射全零和完整 norm 平衡共同强制其它剩余次数分支为零（degree-three 分支没有 degree-one 分支，由有理 norm 关系直接给出）。于是 \((u_j)=(1)\)，不只是 norm 为 ±1：元素及逆都在最大阶中，才是真正的普通数域单位。

上一段的关键完整性条件是实际执行的算术，不是注释。旧版草稿缺少实际加权 norm 累计，不能仅凭当时退出码接收同样的完整性论证；新入口要求范数平衡和主理想闭环标记。原始独立元素的完整 fractional-ideal HNF 继续认证每行的支持素数和 degree-one 理想等式，`q.e=q[3]`、`q.f=q[4]` 保证实际接口索引。

GP 可能报错仍以退出码 0 结束，所以入口必须拒绝 `***`/错误 stderr，并完整加载权重、检查计数与最终完成标记。不能只看某个打印行或 RC=0。

## 有限域排除 2、3 次幂关系

[residue_saturation.py](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/residue_saturation.py) 从上述同一权重逐位重现原始元素在三个分裂嵌入中的像。它重新检查每个原始行的 `nn`、`dn` 有理 norm 恒等式；用试除证明 q=1000001137 为素数，并用整数模算术检查 h(X)=∏(X-root)（mod q），根为 `[250736061,761205342,988060871]`。Fermat 指数及加减乘都在整数中计算，无浮点或概率素数证书。

它同时逐文件逐数字比较 GP 权重和矩阵导出的最大整数权重，避免“两个文件计数一样所以相同”。它还把 GP 用的权重与支持集合完整连接，而不仅检查 p 次幂关系。

在三个真实嵌入取两个二次特征。得到的 F2 行向量为 (1,1)、(1,0)，行列式为 1。若 `u3^a u4^b=±1`，二次特征先排除 a 或 b 为奇数；对偶指数关系重复这个过程，结合实三次域不出现 v²=-1、v²=1 蕴含 v=±1，证明秩确为 2，从而 I 是有限的。

若 p=2 或 3 且 p 整除 I，则存在非零指数向量（按 ±1 扭结修正），使相应的 `u3^a u4^b` 成为 p 次幂。p=2 时所有三个 nonzero F2 类都逐一给出某个二次特征为 -1；q≡1 mod 4 保证 -1 不改变二次特征。p=3 时四个射影类逐一给出某个三次特征不为 1；-u=(-v)^3 处理扭结。故 p 不能整除 I。

[check_q_receipt.py](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/check_q_receipt.py) 以另一个实现对生产者提供的单位像重新计算根、分裂映射、所有二次/三次特征和全部射影分类，而不把 producer 的认证标志当数学结论。它不再次读取 1.6 GB 权重流或重复全部原始 norm 计算；fresh producer 仍是这些原始数据来源的必要验证部分。这里只排除 p=2,3，不能把 `gcd(I,6)=1` 改写成满单位基。

### 高素数扩展不是丢弃原来的基础结论

在 [residue_saturation.py](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/residue_saturation.py) 的 higher-only 模式下，仍从新整数权重流重新算全部行、模素数分裂、原始元素像和选定的 p 次特征，但只输出这些明确单位乘积的非 p 次幂证据，**不从该文件单独推导自由秩或 I 有限**。基础模数仍然承担秩二及 2、3 饱和证明。

选定 `q=1003242241`，模 q 的三个互异整数根代表为 `[525376456,546688343,934419683]`；q 经试除认证。对 `p=5,7,11,13`，分别核验 `6,8,12,14` 个射影类。每个类由 `(1,b)`（`0≤b<p`）和 `(0,1)` 明确遍历；producer 由原始权重重新计算元素像，[check_higher_q_receipt.py](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/check_higher_q_receipt.py) 再从 receipt 中的元素像独立计算每个特征，检查射影覆盖，并对 `(u3,u4)` 的 norm 检查其三个像的乘积为 ±1（模 q）。

高素数 checker **先重新运行基础 checker**，要求基础 q 恰为 `1000001137` 且 `p=2,3` 检查成功；还要求两次 producer 的规范权重 SHA、支持计数和 real-root 索引记录一致。它是特征和组合逻辑的第二实现，不冒充权重流、整行 norm 或实符号的第二遍完整重算。wider replay 仍真实重跑 GP 单位核验以及两个 q 的 producer，之后才合并成 `gcd(I,30030)=1`；0-space 或只通过部分射影类不能产生完整终止标记。

一些早期 broad-q 尝试因为要求一个模数同时重新排除全部已选素数而退出非零，虽然它们的高素数计算结果仍有数学信息；这些不是本组件的完成收据。新协议显式保留已经通过的基础 q 证明，再为新素数产生自己的完整 receipt，并分别通过独立 checker。没有任何结论依赖于失败 q 的返回值 0。

## 缓存与独立核验的边界

扩展重放专门区分三种工作：原始整数权重生成、GP 对所选乘积的全分支单位认证，以及两个有限域 producer/第二实现的射影特征核验。第二实现读取 producer 产生的单位像后重算根映射、模范数与特征；它不重复读取原始权重流，也不重新计算全部行的有理 norm。因此只有成功完成整个入口才构成完整记录，单独一个 checker receipt 不是对所有原始来源的独立复算。

首次扩展记录使用了前一条**完整无缓存整数重放**所给出的那个明确目录 `.scratch/k28-odd-primary-index/unit-public-full-20261211-102429-763/raw`，并显式传入 `--verified-weights-dir`。该输入缓存由先前真实逐列校验提供，不是任意一个名为 `verified` 的目录都被代码自动认证；即使缓存了其整数矩阵来源，后续 GP 与两个 q producer 仍需全部重新执行。说明中不把该续跑视为对缓存整数列核验的再次执行，任意其它缓存同样必须先有真实整数证书。

已增加严格 higher-only 模式；该模式的 producer 不自证自由秩或其有限指数，组合结论必须先由独立 base-q checker 再次通过。成功标记按实际已验证 radical 输出，而不是固定写 `SIX_COPRIME`。这些澄清不改变非 p 次幂的整数模运算本身，也不把选定素数扩展称为完整单位饱和。

私有源码审查为 `.scratch/k28-odd-primary-index/unit-higher-review/report.md`；主代理在审查完成后实际读取并核对了新的端到端 receipt。原 2、3 组件另有 `.scratch/k28-odd-primary-index/unit-public-review/report.md`。所有日志和权重文件留在私有输出目录，不作为源代码附件提交。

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

### 当前版本的高素数扩展：完整无缓存重放

在上述基础无缓存重放之后，**当前扩展版本**再次从原始六个文件、当前实际 `FullData.A` 和两份 row-order 证书生成全部整数权重，没有使用 `--verified-weights-dir`。真实命令同上，但额外追加：

```text
--higher-q 1003242241 --higher-primes 5,7,11,13
```

- 作业 `pwsh-26ccadb36f1a43a2`，外层 UTC `2026-12-11T11:54:28.6334944Z–12:02:28.3981939Z`，exit **0**；聚合收据为 `.scratch/k28-odd-primary-index/unit-extended-30030-full-20261211-115428-630.txt`。
- 完整重放约 480 秒，明确记录 `VERIFIED_WEIGHTS_DIR_REUSE=False`。当前矩阵导出和独立解码比较全部通过；整数关系阶段 `11:55:10.772Z–11:58:49.304Z`，exit 0，直接子进程峰值 **1306.2734375 MiB**。
- GP 重新执行全部原始单位分支核验，`11:58:49.313Z–12:00:27.691Z`，exit 0，stderr 为空，峰值 **1551.30859375 MiB**。
- 基础 q producer `12:00:27.692Z–12:01:27.874Z`，exit 0，峰值 **42.01171875 MiB**；独立基础 checker exit 0，峰值 **12.578125 MiB**。
- 高 q producer `12:01:27.924Z–12:02:28.288Z`，exit 0，峰值 **42.16796875 MiB**。它重新读取从原始输入构造的权重及 GP 对应文件，不是从先前有限域收据复制答案。
- 最终高素数 checker 重新通过基础 checker，并独立重算选定全部 40 个高素数射影类和 Q 映射，于 `12:02:28.385Z` exit 0，峰值 **13.6640625 MiB**；原始明细见 `.scratch/k28-odd-primary-index/unit-extended-30030-full-20261211-115428-630/09-higher-independent-check.txt`。
- 入口最后输出 `RAW_UNITS_AND_SELECTED_COPRIME_UNIT_INDEX_REPLAY_OK gcd(I,30030)=1`，随后仍是 `NOT_YET other-primary saturation exact unit index regulator classNumber ordinary generation`，并写 `COMPLETE=True`。全部直接子进程退出码均为 0。这里仍区分已有 Lean import cache 与本次 fresh 的整数、GP、有限域运算；峰值不是宿主整体峰值。

因此，当前 `RESULT.md` 顶部的 30030 结论确有无缓存重放收据，而先前的显式缓存扩展续跑和更早的 gcd(I,6) 记录保留用于核对缓存边界，不相互替代。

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

## 主代理发现并修复的剩余次数分支缺口

后续主代理源码审查发现，此前 GP 的注释提到了 `f>=2` 的加权 norm 关系，但代码实际只累计 degree-one map。单独的旧 `RC=0` 因而不能当作这一步完整性的证明；旧的 f=1 加权算术本身没有被反例推翻。旧收据和失败的中间修复均保留为历史，不将猜测的 norm balance 写成既有定理。

新版 [certify_raw_units.gp](research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/certify_raw_units.gp) 实际加入 N3/N4 累计、原始分数分子/分母的完整支持、所有实际素理想分支的 `q.f * nfeltval` 加权与最终结果检查。入口同时要求明确的 norm balance 和 `(u)=O_K` 终止标记，防止缺一项就误认完整。两个单位主理想的论证见上文；该修复没有改变单位候选整数权重，也没有产生满单位格基、regulator 或实际类数。

主代理先从这份公开源生成独立 GP 副本，读取之前经完整逐列核验的命名权重，重新执行 field/prime/weighted-branch/norm-balance 检查。私有收据 `.scratch/k28-unit-integral-review/replay-20261211-163528-556/raw.stdout.txt`：UTC `2026-12-11T16:35:28.673705Z–16:37:35.306756Z`，RC 0、stderr 空、direct-child peak 2016.984375 MiB；含 `WEIGHTED_RATIONAL_PRIME_NORM_BALANCES_ZERO 52161 52161` 和主理想闭环标记。这里明确区分所用整数权重先前已经核验与本次重新执行的 GP 检查。

随后从 **当前公开的完整入口** 重新执行无缓存全重放，不仅依赖前一步生成的副本：作业 `pwsh-dcda89b415ba4c20`，外层 UTC `2026-12-11T16:46:33.5065368Z–16:55:22.6359701Z`，exit 0，聚合收据 `.scratch/k28-odd-primary-index/unit-norm-final-20261211-164633-504.txt`。它明确输出 `VERIFIED_WEIGHTS_DIR_REUSE=False`。阶段如下：

| 阶段（UTC） | 退出码 | direct-child peak MiB |
|---|---:|---:|
| 实际 Lean 导出，16:46:33.665–16:47:15.044 | 0 | 11.9921875 |
| 两个独立源解码器比较，至 16:47:18.932 | 0 | 113.83984375 / 13.6953125 |
| 六项原始输入重新构造整数权重，16:47:18.932–16:51:10.106 | 0 | 1306.71875 |
| 强化 GP 原始单位与全部 norm balance，16:51:10.112–16:53:13.118 | 0，stderr 空 | 2016.88671875 |
| 基础 q producer，16:53:13.119–16:54:17.471 | 0 | 42.30078125 |
| 基础 checker，16:54:17.471–16:54:17.527 | 0 | 12.90234375 |
| 高 q=1003242241 producer，16:54:17.527–16:55:22.510 | 0 | 42.25390625 |
| 独立 base/higher checker，至 16:55:22.621 | 0 | 13.8671875 |

新原始 GP 明细 `.scratch/k28-odd-primary-index/unit-norm-final-20261211-164633-504/05-raw-units.txt` 有 `119589 119589` 个 degree-one 分支键、`52161 52161` 个有理素数位置的已验证 norm balance，及 `VERIFIED_PRINCIPAL_IDEALS_ARE_O_K_NO_OMITTED_F_TWO_COMPONENT`。入口最后为 `RAW_UNITS_AND_SELECTED_COPRIME_UNIT_INDEX_REPLAY_OK gcd(I,30030)=1`、`COMPLETE=True`。本次没有发现 fundamental unit、精确 I、regulator、actual classNumber、全 odd-primary Lean 定理或 ordinary generation。不要从该局部结论改写任何红色节点。
