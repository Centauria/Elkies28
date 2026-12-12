# 可重放运行说明：两单位子格的有界素数饱和

这是 **外部算术组件**，不是普通类数定理。它认证项目真正使用的两个 raw 整数关系乘积是数域单位。默认的基础重放证明它们在去掉正负号后的满单位格中的指数 \(I\) 满足 \(\gcd(I,6)=1\)；下列参数额外验证高素数 \(5,7,11,13\)，合并后得到 \(\gcd(I,30030)=1\)。不声称满单位基、未测试素数的饱和、真实 regulator、classNumber、ordinary generation 或整数核等式。

## 依赖与输入

- Python 3.12，只用标准库。重放不需要运行 `uv`，不安装 Python 包。
- 仓库固定的 Lean 4.36.0 / Lake 和 Mathlib；矩阵导出使用当前定义。
- 用户提供的原生 **PARI/GP 2.18.1** 可执行文件。这里需要的是实际 C 数论库，不是 PyPI 包，更不是稍后会审查的 BNF/class-number 输出。
- 分开的输入包 `k28-unit-saturation-inputs.zip`。输入共六个文件：`RelationInput.txt`、`RelationInteger.csr`、`v2minor.ids`、`inact64.ops`、`dixon-extra3-windows.cert`、`dixon-extra4-full.cert`。

输入和输出均是显式目录。重放不会覆盖已有证书输出；Log、cache、输入包和产生的整数权重视为私有运行数据，不加入 Git。

## 单一入口

先在新的 `INPUTS` 目录解包，再在仓库根目录运行：

```text
python -m zipfile -e k28-unit-saturation-inputs.zip INPUTS
python -B research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation/replay.py --data INPUTS --row3-certificate INPUTS/dixon-extra3-windows.cert --gp NATIVE_GP_2.18.1 --output NEW_PRIVATE_OUTPUT
```

要同时验证新增的高素数扩展，在同一条命令末尾追加：

```text
--higher-q 1003242241 --higher-primes 5,7,11,13
```

入口已完成的基础 `q=1000001137` 核验提供自由秩和 \(2,3\) 饱和证据；第二个模数只增加所给高素数核验，并不粗暴丢弃原先的基础结果。两个生产者都从同一原始表和同一整数权重流计算。最后的 receipt-checker 先重新调用基础 checker，再独立复算所有的 \(p+1\) 个射影类与其特征，不重算主生产者已经完整读取的 1.6 GB 权重流。

`NEW_PRIVATE_OUTPUT` 必须不存在。入口顺序为：验证解释器断言未被优化移除，重新执行 Lean 矩阵导出，独立解码当前源码并逐非零项比较，从两份 signed row-order 证书重构整数权重、逐项验证全部原始列方程、运行全部素理想分支的单位核验、运行有限域特征核验，以及第二个实现的特征复核。

默认**不读取缓存的整数权重**。所有算术子步骤都会单独记录真实命令、退出码、UTC 时间、stdout/stderr；失败或仅有部分输出不能让最终成功标记出现。

若需要展示已另一次完整整数核验后的中间阶段，可以显式加 `--verified-weights-dir VERIFIED_RAW_DIR`，指向此前 `rebuild_weights.py` 的输出。**这是调用者提供的缓存前提：该目录必须已通过当时完整矩阵与所有整数列检查，本入口不会读取旧 receipt 来认证这一前提。**本次运行只是比较原始 numerator 表，重新执行真实 GP 单位核验和有限域生产者，并检查每个 GP 权重数字与所选整数权重一致；它仍重新导出和逐项比较当前矩阵，但没有重跑缓存的整数列核验。记录会明确写出 `VERIFIED_WEIGHTS_DIR_REUSE=True` 与 `CACHE_MATRIX_CERTIFICATION_NOT_REPLAYED=True`。因此缓存模式不能代替下列默认从零重放；历史 30030 扩展记录使用的正是前一条完整无缓存整数核验得到的命名目录。

## 为什么不是一次模素数抽查

`certify_raw_units.gp` 检查真实字段模型、精确版本、PROVEN factorization 和 `nfcertify(K)==[]`。它检查所用的原始元素正是 `a+b*iso`，其中 `iso=-(x+k)/c1`，**没有再除以 `dn`**；`nn/dn` 是该原始元素的有理 norm 核验值。

对支持集合中的每一个关系，它检查 norm 和完整的 fractional-ideal HNF，并检查原始分子与分母涉及的全部 prime ideals、degree-one/degree-two 分支。实际接口取下标由 `q.e=q[3]`、`q.f=q[4]` 检查。两个整数加权映射覆盖全部已记录的 degree-one 分支，各含 119589 个键。另有**实际执行的** 52,161 个有理素数位置加权 norm balance：按每个真实分支累加 `Σ_i w_i * q.f * nfeltval(r_i,q)`，包括 `f≥2` 的分母分支，而不只是注释中声称这样做。每个原始元素的完整 HNF 同时限定其估值的素数支持；这些分支键和素数位置不存在某个 BNF 或 GRH 类群生成性前提。

在 degree-one 加权映射全为零后，加权有理 norm 平衡强制其它剩余次数分支也归零（三次域中没有 degree-two 分支时，degree-three 分支由有理 norm 关系单独决定）。因此两个主理想确实为 `(1)`，所以其元素及逆元均在最大阶中；这不仅是有理 norm 为 ±1。缺失这段 norm 平衡的旧实现不能单独作出相同的完整性推断，修订后的源文件与后续收据必须包含它。

有限域生产者重算素数 q=1000001137 的试除证明、三个分裂根、raw isomorphism、每一行的有理 norm 恒等式和整数权重，并用二、三次特征排除所有必要射影类。`check_q_receipt.py` 对生产者提供的单位像重算根、特征和射影覆盖，并用实三次域的精确整数符号检验完成自由秩论证；它不独立重读大权重文件，也不仅凭 producer 的 `certified=True` 标记下结论。GP 的全部分支检查和生产者对原始表的计算仍不可缺少。

更多数学范围、输入身份和真实收据见 [RESULT.md](<RESULT.md>)。不更新原项目的红色节点，因为这里没有实际普通类数、全局 index 的 Lean 数值导入或只保留 `hrows/hpi` 的核连接器。
