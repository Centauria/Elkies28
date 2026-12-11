# 可重放运行说明：两单位子格的 2、3 饱和

这是 **外部算术组件**，不是普通类数定理。它认证项目真正使用的两个 raw 整数关系乘积是数域单位，并证明它们在去掉正负号后的满单位格中的指数 \(I\) 满足 \(\gcd(I,6)=1\)。不声称满单位基、5 及以上素处的饱和、真实 regulator、ordinary generation 或整数核等式。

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

`NEW_PRIVATE_OUTPUT` 必须不存在。入口顺序为：验证解释器断言未被优化移除，重新执行 Lean 矩阵导出，独立解码当前源码并逐非零项比较，从两份 signed row-order 证书重构整数权重、逐项验证全部原始列方程、运行全部素理想分支的单位核验、运行有限域特征核验，以及第二个独立实现的特征复核。

默认**不读取缓存的整数权重**。所有算术子步骤都会单独记录真实命令、退出码、UTC 时间、stdout/stderr；失败或仅有部分输出不能让最终成功标记出现。

若需要展示已另一次完整整数核验后的中间阶段，可以显式加 `--verified-weights-dir VERIFIED_RAW_DIR`，指向此前 `rebuild_weights.py` 的输出。它必须已经通过当时完整矩阵与所有整数列检查；本次运行会比较原始 numerator 表并重新验证每个 GP 权重数字与这些权重一致。运行记录会清楚写出 `VERIFIED_WEIGHTS_DIR_REUSE=True`。这不是默认从零重放，不能省略这一缓存边界。

## 为什么不是一次模素数抽查

`certify_raw_units.gp` 检查真实字段模型、精确版本、PROVEN factorization 和 `nfcertify(K)==[]`。它检查所用的原始元素正是 `a+b*iso`，其中 `iso=-(x+k)/c1`，**没有再除以 `dn`**；`nn/dn` 是该原始元素的有理 norm 核验值。

对支持集合中的每一个关系，它检查 norm 和完整的 fractional-ideal HNF。实际 prime ideals 的每个 degree-one/degree-two 分支都由真实索引 `q.e=q[3]`、`q.f=q[4]` 检查。两个整数加权指数映射的所有键均必须为零。这里的 119589 个分支键不是从某个 BNF 或 GRH 条件借来的类群生成性假设。

有限域步骤独立重算素数 q=1000001137 的试除证明、三个分裂根、raw isomorphism、每一行的有理 norm 恒等式和整数权重，并用二、三次特征排除所有必要射影类。`check_q_receipt.py` 重算根、特征、扭结与实三次域的根号检验，不能依赖主程序的期望输出。

更多数学范围、输入身份和真实收据见 [RESULT.md](<RESULT.md>)。不更新原项目的红色节点，因为这里没有实际普通类数、全局 index 的 Lean 数值导入或只保留 `hrows/hpi` 的核连接器。
