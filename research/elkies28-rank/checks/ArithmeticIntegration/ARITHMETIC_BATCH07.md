# Batch 07：离散级数 Flensted–Jensen 与 Fock 兼容修复

## 范围

来源 `smxe74uq9/m3`（Direction 3）。本批只包括：
- `Lib.DiscreteSeries.FlenstedJensen.RightDerivatives`
- `Lib.DiscreteSeries.Theta.FockDualPair`

以及直接 consumer 的实际根模块：
- `Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`
- `Lib.Weil.Fock.PolynomialVectors`
- `Lib.Weil.Fock.OscillatorPair`

文件名不冒充 namespace。`namespace New.rightDerivMatrix`、`New.oscRows` 等与报告中的
命名空间 alias 已逐项核对。

输出源 SHA-256：
- `e6e1f7d3abc0bc8672dd69ea912f3c96b0c482c26868f47169fb7c7396e397f7`
- `469755bc0818b93707e082767a65f858f0a4c85f53867666fffe93866434a2ab`。

## 证明内容

- 把 original 的标量 simp recursion 拆为乘法/实数标量的明确正规化；
- 用 vector-field bracket 的已有导数定理直接求出 `mulRightDeriv_comm`；
- 用 `module` 完成 `rightDerivMatrix_map_bracket` 所需的线性恒等式；
- 用逐点 extensionality 和显式符号/求和化简处理 `glOp_neg`、oscillator rows 与交换关系；
- 将 `Fischer.isLaplaceHarmonic_of_isKHighest` 的超时 `grind` 改为显式的两个条件分支，
  分别使用已有归纳假设和 `omega`。

未新增 axiom、assumption 或任何 elaboration option；没有用资源增加来替代证明修复。

## Coordinator 独立验证

将完整 member 复制到 `.scratch/elkies28-smxe74uq9-m3-review/member`；所有 Lean
调用固定为 4.36，`./replay.sh fresh` 与 `./replay.sh cached` 均 RC0。

fresh 期间实际搭建并重建两个 patched module 和三个 fresh consumer；cached 阶段只重用
对应的 private patched `.olean`，重新 elaborates audits/consumers。
实际用时 RightDerivatives 12.84 秒，FockDualPair 12.20 秒。

13 个 `@` public signatures 均被真正解析：
- `rightDerivMatrix` 及其 apply 版本；
- `rightDeriv` 及其 restrictU 版本；
- `DiscreteSeries.bumpDeriv` 与 `rightDeriv_smear`；
- `Fock.glOp_neg`；
- 五个 oscillator row 声明；
- `Fischer.isLaplaceHarmonic_of_isKHighest`。

部分输出位于 `New.oscRows`、`New.swap_oscRows_E` 等 namespace alias，对应源与公理报告中的
`New.FockDualPair` 命名，不是另一对象或省略声明。

九个公理报告：
`rightDerivMatrix`, `rightDeriv`, `DiscreteSeries.bumpDeriv`, `rightDeriv_smear`,
`Fock.glOp_neg`, `oscRowsUnit_commutator`, `oscRows`, `swap_oscRows_E`,
`isLaplaceHarmonic_of_isKHighest`。

`Classical.choice.{u}`、`Quot.sound.{u}` 是同一 universe 标记的基础公理；规范后只含
`propext`、`Classical.choice`、`Quot.sound`。

## 分支中与真实 consumer 的最终构建

```bash
lake build Lib.DiscreteSeries.FlenstedJensen.RightDerivatives \
  Lib.DiscreteSeries.Theta.FockDualPair \
  Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors \
  Lib.Weil.Fock.PolynomialVectors Lib.Weil.Fock.OscillatorPair
```

得到 `ADOPTED_DISCRETE_ACTUAL_CONSUMERS_RC=0`。
三条 consumer 源与成员使用的 validation source 分别逐字节匹配分支的目标模块。

较长的 `Lib.Shimura.Uniformisation.HolomorphicFamilies` 的矩阵顺序和 Riemann form 错误
在另一轮处理，不属于本批未闭合的声明。
不提交新的 `.log` 文件；可复核依据是源码、明确命令、独立回归输出及公理，而非路径绑定的日志。
