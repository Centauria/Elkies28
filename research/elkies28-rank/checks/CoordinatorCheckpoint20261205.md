# 2026-12-05 协调者检查点：Elkies28

**状态：NOT YET。原题 `Module.finrank ℤ elkies28.Point = 28` 仍未证明，也未被否证。**
本检查点只区分已经独立核实的有界结果、已结束的队列任务和明确未完成的前提；不把队列的
`solved`、单个模块编译成功、条件适配器或外部数值检查写成原题完成。

## 1. 原始签名 CSR 矩阵：独立的 1351 模块 fresh 重放已完成

已有协调者后台任务 `jmxa51rf5` 于 2026-12-05 12:38 UTC 正常结束：

- `.scratch/review-elkies28-final/own-replay/logs/results.jsonl` 含 **1351/1351** 条
  `fresh_compile = true` 记录，**退出码全部为 0**，没有复用旧 `.olean` 充当 fresh 编译。
- `.scratch/review-elkies28-final/own-replay/SUCCESS.json` 已生成。
- `1351-DirectExportAudit.stdout.log` 中真正导出的是
  `Elkies28.FinalProof.rank_ge_92618 : 92618 ≤ (FullData.A.map ⇑(Int.castRingHom (ZMod 2))).rank`。
- 本次交接重新解析了该日志的 **19 条 `#print axioms` 报告**；全部只含
  `{propext, Classical.choice, Quot.sound}`。这些检查没有给出 `sorryAx`、`External.*` 或其他公理。
- 独立外部队列检查已核对全部 149155 行原始有符号 CSR 与实际 Lean payload，2848019 个有符号项、
  307 个奇偶性空列、92638 个保留列以及保留列逆映射。Krylov/Padé/Bézout 外部回读也通过；
  它们与实际 Lean 重放是不同层次的证据，不能互相冒充。

**边界：这是矩阵秩下界，不是曲线点的秩下界/上界，更不是原题的 `finrank = 28`；仅凭该
Lean 定理也没有得到矩阵秩恰为 92618。**

主要回执：

- `.scratch/review-elkies28-final/own-replay/SUCCESS.json`
- `.scratch/review-elkies28-final/own-replay/logs/results.jsonl`
- `.scratch/review-elkies28-final/own-replay/logs/1351-DirectExportAudit.stdout.log`
- `.scratch/review-elkies28-final/own-raw-projection-check.log`
- `.scratch/review-elkies28-final/own-krylov-external-check.log`

## 2. 除适配/迁移方向外，本轮独立验收的五个有界方向

这些验收都要求复制源码、私有输出、Lean 4.36.0、固定 14 项 `LEAN_PATH`、展开签名和公理检查。
它们不是成员自己的报告代替验收，也没有修改标准源码树或任何现有依赖。

### `smxa76qlw / m1 / d5`：全平面 Artin–Hecke 乘积与半平面桥（接受，仅限该范围）

`QuadraticLandauBridge.lean` 的四个一般定理已独立 fresh 编译。包括全平面去极点乘积恒等式，
以及在显式 `hH : 1/2 < ρ.re → P H ρ ≠ 0` 下，每个非主因子的右半平面非零和临界线结论。
四条新定理和另行打印的 `New.IsPolar.landau` 均为标准三公理。

**尚未完成：** 实际 K28 的 `U/ψ` 与 BDF 类特征标字典、纯二次二因子恒等式、`hH` 的来源、
任何类群生成或秩上界。此结果不是无条件 ERH。

### `smxa76qlw / m4 / d7`：CM/完全实完成因子兼容层（接受，仅限该范围）

`CompatibilityLayer.lean` 的独立复制源码重放退出 0，29 条公理报告全部标准。证明了
`zetaGammaFactor = GammaR^r1 * oldCompletionFactor`、ℚ 在 `s=2` 的不同归一化反例，以及仅要求
Re>1 且以已有 witness 为参数的旧/新接口公式。

**尚未完成：** 完全实二次分裂所需的分歧/root-number 支持和正确归一化 witness 的存在性；
没有把 CM-only 定理直接用于完全实基域。

### `smxa76qlw / m3 / d2`：一般局部化、模二核和 BDF 适配器（接受，仅限该范围）

独立 fresh 编译了 12 个 TauCeti 依赖模块以及 8 个项目模块，最终 `Certificate.lean` 也通过。
`ClassCountIndexReduction` 明确作为已有 Lean 4.36 缓存使用，不伪称在这轮重编译。
证明了推广的 `hkill`、真实 `S₀⊆S` 类群扩张的满射性和 `S∖S₀` 核生成公式、模二诱导映射的精确核、
以及在显式 `hcover/hrel` 下的分歧形式。另证明了保留 `hBDF` 和 `hcover` 两个不同前提的适配器。

**尚未完成：** K28 的真实素理想覆盖和三个主理想等式、dim W=2 的特征标/Frobenius 传递、
BDF 解析生成与有限覆盖。外部区间求和不是 Lean 类群生成证明。

### `smxa76qlw / m6 / d6`：K28 多项式阶的判别式—指数证书（接受，仅限该范围）

fresh 编译了六个依赖/新模块，包括实际 `theta : 𝓞 K28Cubic.K` 和实际加法指数 `thetaIndex`。
展开签名核实了

```
c1^2 * Dfield = NumberField.discr K28Cubic.K * (thetaIndex : ℤ)^2
```

以及指数/conductor exponent 的素因子只能位于 `[2,5,7,11,13,17,19]` 的排除性结论。

**尚未完成：** 没有断言 `thetaIndex = c1`，没有断言 `Dfield` 就是最大阶判别式，也没有证明七个
候选素数都确实整除指数；仍没有实际理想关系。

### `smxa74e0q / m4 / d8`：显式非最大阶见证（接受，仅限该范围）

`K28OrderNotMaximal.lean` fresh 重编译通过。对同一组 K28 系数（已与实际源中的数值核对），
证明了 `β=(α²+α)/2` 是整元但 `β∉ℤ[α]`，因而多项式阶严格小于整闭包，并证明了相应的
2-非饱和及 `ℤ[α] < ℤ[α,β] ≤ 𝓞K`。这并非把模多项式根当作最大阶理想来用。

**尚未完成：** 精确指数、最大阶积分基/判别式、其余素数的 p-maximality、理想或类关系。
成员注释里“whole failure concentrated at 2”没有被当作验收结论；接受的只是这个显式 2-adic 见证。

### 联合重放回执

`.scratch/review-current-submissions/run.sh` 最终退出 0，见：

- `.scratch/review-current-submissions/SUCCESS.txt`
- `.scratch/review-current-submissions/status.tsv`
- `.scratch/review-current-submissions/axioms.json`
- `.scratch/review-current-submissions/inputs.sha256`

联合报告解析 **106 条公理报告，0 条非标准**；28 个源文件哈希检查全部通过。
早先在协调者重放脚本自身发现的 dotted module 路径和遗漏缓存路径错误保留了失败日志，未掩盖；
最终成功日志对应的是正确的私有源码路径和已注明的既有缓存。

`smxa74e0q` 已因这个有界方向验收而结束；这里的 `solved` 只指该有界任务。
`smxa76qlw` 另有 m2 直接秩构造和 m8 二次分解草稿都未提交成功解法，不接受为主目标结果：
m2 的独立族/子模基仍只给出下界而不给出全群上界；m8 的报告明确说没有成功 fresh 编译。

## 3. 67 模块 Lean 4.36 重放与条件原题适配器：已完成并验收（仅限该范围）

最初协调者命令在 `plan36.sh` 外多包了一层 `flock 9`，与脚本内部锁冲突，第一项根本没有开始。
已只停止本会话的这个空等后台任务，并按原脚本直接调用；没有修改成员脚本或标准源码。

原样源码的真实结果是前 6 项成功，第 7 项失败：

```
01 BKLocalConstants   0
02 PrattCertificates  0
03 LowerBoundLocal    0
04 DescentToSelmer    0
05 NormalDescent      0
06 K28Cubic           0
07 NormalFieldModels  1
```

错误为 `research/elkies28-rank/formal/NormalFieldModels.lean:57:2`:
`Case tag succ.succ.succ.succ not found.` 其后 m5 在私有副本中继续迁移和重放；
`BadPrimesE28`、`PrimeAboveFibres`、`ConductorDiscr` 的后续失败也都保留在
`.ultramath/smxa76qlw/m5/replay-r*.console`。这些不能把“已有 private `.olean`”单独当成成功：
最终验收逐门槛核对了状态表、源码哈希、全部实际退出码和公理报告，没有只看 resume 的 skip 行。

### 独立 67+Audit 重放

`smxa76qlw / m5 / d3` 最终交付四个仅改证明体的私有迁移修订：
`NormalFieldModels`、`PrimeAboveFibres`、`ConductorDiscr`、`ExponentDiscriminant`。
协调者把这四个文件再逐字节复制到独立工作区，使用原来未修改的构建顺序从头 fresh 编译，
`.scratch/review-real-sign-fixed-v2/olean/status.tsv` 中 **67 个项目模块及另加的 Audit 全部退出 0**。
最终 `Audit.log` 同时打印并检查：

- `rank_elkies28_eq_28_of_localized_class13`；
- `thirteen_le_localized_class` 和 `localized_class_not_le_twelve`；
- `OMA.solution` 和 `rank_elkies28_le_28_of_localized_class13`。

这五条公理报告全部只含 `{propext, Classical.choice, Quot.sound}`。前一次协调者脚本另加严格
auto-implicit 开关而造成 `grind` 改变的尝试保留在 v1；未把它当成源码结论，v2 使用原构建命令。

### 独立原上游类型/条件适配器重放

协调者另外复制未修改的 434 行 FormalConjectures 模块（commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`）、只丢弃元数据的属性 shim、改导入后的
`LowerBoundLocal.lean`，以及 `UpstreamTargetAdapter.lean`。独立退出码为：

```
UpstreamWithoutShim               1  （预期的缺库探针）
MetadataShim                      0
UpstreamWithMetadataShim          0
LowerBoundLocal_upstreamTarget    0
UpstreamTargetAdapter             0
```

删除重复曲线声明之后的所有源码逐字节不变；属性处理器没有增加 simp/instance/证明规则。
新定理的结论直接来自 `type_of% @EllipticCurveRank.WeierstrassCurve.rank_elkies28`，展开为
`g_S ≤ 13 → finrank ℤ elkies28.Point = 28`。新条件定理与 `OMA.solution` 都只有标准三公理。
七条公理报告中唯一含 `sorryAx` 的是单独打印的上游原 `rank_elkies28`；它不是新证明的依赖。

该有界方向已接受，`smxa76qlw` 也随之结束；这只是“67 模块迁移 + 条件类型适配器”的完成，
不是其数学前提或无条件秩的证明。

回执：

- `.scratch/review-real-sign-fixed-v2/SUCCESS.txt`
- `.scratch/review-real-sign-fixed-v2/olean/status.tsv`
- `.scratch/review-real-sign-fixed-v2/logs/Audit.log`
- `.scratch/review-upstream-adapter-v1/SUCCESS.txt`
- `.scratch/review-upstream-adapter-v1/status.tsv`
- `.scratch/review-upstream-adapter-v1/logs/UpstreamTargetAdapter.log`
- `.ultramath/smxa76qlw/m5/REPORT_FINAL.md`

## 4. 原目标仍缺的内容

1. 真正的 `classTorsionRank2 (T.integer FactorField) ≤ 13`（不是换成较弱接口或直接假定它）。
2. BDF 类生成及其与保留 92638 列的关系；非主二次类特征标与实际 K28 的 `U`、`H`、`ψ`、模数、
   Frobenius/分裂含义的精确字典，以及各自所需的非零/ERH 前提。关系矩阵本身不证明生成。
3. 完全实二次因子的实例化、正确 gamma 归一化及 witness，而非把全复域定理换名复用。
4. 实际局部化素理想覆盖、三个主理想等式和 dim W=2 的独立线性泛函。
5. 最大阶的积分基/判别式与实际理想关系；`Dfield` 的 PARI 等式仍是外部数学证据而非 Lean 定理。

曲线重复声明已在私有环境中消除并完成同环境类型连接，但这只把第 1 项作为显式前提保留下来。

当前 `python3 .skill/siege-workflow/scripts/ledger.py gate research/elkies28-rank` 的输出仍是：
`NOT YET: the goal #1 is open`。

## 5. 树和后台纪律

本轮没有修改标准 Lean 源、工具链、依赖锁、git index 或现有 FormalConjectures checkout，也没有 push。
检查时 `git status --short --branch` 仍只有先前遗留的四个未跟踪文件
`9`、`Elkies28FinalResults.zip`、`Elkies28LinearCertMaterials.tar.gz`、`Elkies28LocalizedResults.zip`。
本文件是新增的协调记录，未被说成代码集成或提交。两个队列均在各自有界方向验收后结束；
没有被误判为整个原题已经解决。

## 6. 直接算术攻关更新（2026-12-05 下午）

以下新增内容均经过协调者独立复制源码重编译，不把 board 的 lemma/Report 标记或缓存 `.olean`
本身作为结果。当前两个直接算术队列 `smxagvji0` 和 `smxaiaqvi` 都已在各自有界方向完成后结束；
后者的七个有界方向全部已接受。原目标仍是 `NOT YET`，以下没有一项被记作 hg 或 rank=28。

### 实际理想、根与类群关系

- `smxagvji0/m1`：$p=41$ 的真实最大阶三素理想、穷尽性与 $(41)=\mathfrak p_0\mathfrak p_9\mathfrak p_{32}$，
  以及真实 `ClassGroup.mk0` 关系。独立回执 `.scratch/review-smxagvji0-m1/SUCCESS.txt`，15 条标准公理。
- `smxaiaqvi/m1`：非标量 raw row 16 的缩放整元只属于 `prime9`，精确范数与不被 `prime9²` 整除，
  故 $\mathfrak p_9$ 的阶为 $1$。反复指出错误后，成员撤回了“重放不可能”的旧叙述；协调者独立重跑
  `ReconstructMatrix.py` 仍为 PASS。非scalar分支直接用 $-a/b$ 求根；scalar 三分支根系数全为 1，位置置换
  不改变 scalar 关系。将来 `Fin 92638` 实例化时仍需逐个验证语义，不得从 scalar 的置换不变性猜位置。
  最终回执 `.scratch/review-smxaiaqvi-m1-corrected/SUCCESS.txt`，9 条标准公理。
- `smxaiaqvi/m6`：$p=59$ 的原始根 `22,42,58` 与平移根 `49,26,43` 的精确模型变换、真根证明、
  完整三素理想分解与有序 `Fin 3` 类关系。独立核对原始行 `[59,0,205379,1]` 与 `22:1 23:1 24:1`。
  回执 `.scratch/review-smxaiaqvi-m6/SUCCESS.txt`，22 条标准公理。
- `smxagvji0/m8`：$(2,\theta)$ 的真实范数为 2，是最大阶中真正 dyadic prime；它在 $(\theta)$ 中恰为一次，
  并给出逆类关系。回执 `.scratch/review-smxagvji0-m8/SUCCESS.txt`，7 条标准公理。

### 最大阶已经不是未决前置

`smxaiaqvi/m5` 把显式候选格证明为整个整数环：相对指数为 1，$D_{\rm field}=\operatorname{disc}(K28)$，
并有真正的 $\mathbb Z$-整基 $(1,\theta,\eta)$ 及其判别式。虽然历史 PARI 证书不再是这一等式的 Lean 证明依据，
原行列运输仍须逐项构造。七个独立模块全部通过，46 条公理报告全部标准。
回执 `.scratch/review-smxaiaqvi-m5/SUCCESS.txt`。

### 局部分解、覆盖与二秩

- 独立回收 `smxagvji0/m4` 遗留源码并通过：三个大素数对应的 $(p)=\mathfrak r^2\mathfrak u$、穷尽纤维、
  原类关系和扩局部化的 $2r+u=0$。私有 `BigPrimeKummer` 两处 multiplicity 迁移修复已明确记录。
- 独立回收 `smxagvji0/m7` 遗留源码并通过：7、11、13 上真实残余二度分解、消去与 normalized-factor
  运输。运输文件需要明确 RingHom coercion 与满射重写的单一形式；见
  `.scratch/review-smxagvji0-leftovers/REPAIR_NOTE.md`。这些包合计 34 条标准公理报告。
- `smxagvji0/m2`：对任意 $T$，K28 小素理想类被同阈值的素数范数素理想类覆盖（$Nv=q^2$ 有真实余因子
  $w$ 使 $Nw=q$ 且 $[v][w]=1$；$Nv=q^3$ 有 $v=(q)$）。已在 $T=200440$ 实例化。其余工作是把这些类对应
  到保留列、解析生成及局部化，不是完整 hBDF。回执 `.scratch/review-smxagvji0-m2/SUCCESS.txt`。
- `smxaiaqvi/m4`：在实际 normalized-factor 的 `smallPlaces` 上证明三个二元素纤维给出全部六个位置，
  推出实际 `hcover`、`2r+u=0` 和模二局部化核恰为三个分歧类的 span。11 个模块、8 条标准公理，
  回执 `.scratch/review-smxaiaqvi-m4/SUCCESS.txt`。
- `smxaiaqvi/m8`：三个二度素理想的删除保持真实类群及类群二秩不变；其核是由已知逆类产生的底群。
  这仍不是数值 $g_{S_0}=15$。五个模块、8 条标准公理，回执 `.scratch/review-smxaiaqvi-m8/SUCCESS.txt`。

### 类域、BDF 与解析非零

- `smxagvji0/m5` 的反向二次类域字典独立重建六个模块通过：从非主二次类特征 $\kappa$ 构造二次域及
  模数 $\top$ 的 ray 特征标，证明全处非分歧、完全实性、原始素理想值与纯二次 Artin 分解。18 条标准公理。
  回执 `.scratch/review-smxagvji0-m5/SUCCESS.txt`。
- `smxaiaqvi/m7`：把精确二次扩张的全平面分解实例化，并证明 $\operatorname{Re}s>31/32$ 的真实非零区域。
  它**没有**给出所需的 $\operatorname{Re}s>1/2$ 前提。回执 `.scratch/review-smxaiaqvi-m7/SUCCESS.txt`。
- `smxaiaqvi/m2`：BDF 二选一：小素理想生成模二类群，或存在非主二次阻碍特征标且在所有真实小素理想
  上平凡；后者配出实际 ray 字典、完全实二次扩张、全平面分解和 $31/32$ 非零。该二选一并未排除阻碍分支。
  回执 `.scratch/review-smxaiaqvi-m2/SUCCESS.txt`。
- 其余导数赋值资料 `smxagvji0/m3` 证明三处大分歧素理想中 $\nu_{\mathfrak r}(\mathrm{deriv})=1$、
  $\nu_{\mathfrak u}(\mathrm{deriv})=0$。它们不是 $\dim W=2$ 的独立性证明，旧的 D3 方向无最终提交。

### 此后真正的剩余工作

1. 完整的实际 `Fin 92638` 理想/主关系族与原始行运输，普通类群的生成及精确呈现。三个具体 $p$
   的例子不是完整 149155 行或全局生成。
2. 排除 BDF 阻碍分支，包括其解析反证；当前已有字典和二选一，但全局生成仍未证明。
3. 在真实小素理想坐标中证明 $g_{S_0}=15$（不是只编译 17×20 数值矩阵或仅知道 rank-preserving deletion），
   并证明三个大分歧类的 $\dim W=2$。这些之后才可推出 $g_S=13$。
4. 只有补足 hg 后，已经独立的字面条件适配器才能给出无条件 `finrank_Z elkies28.Point = 28`。

## 7. 已实际纳入有效目录的组件与分批本地提交

这是一个**收录进展更新，而不是原题完成声明**。此前 `.scratch`/`.ultramath` 中有效 Lean 成果已复制到 `research/elkies28-rank/checks/` 的真实项目区域，保留原成员记录及旧回执，并在各自目录进行了 fresh 重放；没有继续使用 Windows `.olean` 作为证明输入。

分批提交顺序：

| local commit | dossier | 核心新鲜编译内容 |
|---|---|---|
| `f05ad72` | `K28MaximalOrder/` | 13 个 Lean 模块、91 条标准公理：指数证书、最大阶、正确判别式和整基。 |
| `b554b59` | `RawMatrixCertificate/` | 外部 SOURCE_COMPLETE 的 1351 个有效 Lean 源文件 (475,755,197 bytes)，以及本机 Linux fresh 编译回执。原结论只到矩阵秩 ≥92618。 |
| `0e53ac5` | `BDFLocalization/` | 27 个模块（12 个 TauCeti 依赖来自固定源树），98 条标准公理：一般核公式、BDF 适配、实际小素覆盖。 |
| `d543035` | `LargeRamified/` | 11 个模块：三个大分歧分解、六位置穷尽、实际 hcover/hrel、精确模二核；8 条标准公理。 |
| `42c7e92` | `SmallLocalization/` | 9 个模块：残余二度分解、normalized-factor 运输、类群/二秩保持；8 条标准公理。 |
| `8e8b395` | `QuadraticBDF/` | 12 个模块（包含 fresh AnalyticInterface）：实际反向二次类域、nonzero(31/32)、归一化与二选一。没有全局 BDF 生成或 1/2 非零。 |
| `648126d` | `K28RelationProducers/` | 9 个模块：p=41、59、非标量行16及 dyadic(2,theta) 的真实主/类关系；53 条标准公理报告。 |

`VerificationBaseline/` 汇集另外两类证据：外部的原始 Windows 产出摘要，与 Linux 上的独立 fresh 校验。
这些都有原始来源与本机操作的分别，不把 650 MiB 的本机构建目录或几百 MB 的外部矩阵数据当作证明件复制到提交中。
所列 Lean 文件在有效目录内而非只存在于 ignore 区；重复旧报告路径保留用于溯源，不代表未迁移的新缓存成为隐藏算术前设。

依然 NOT YET：普通类群精确保呈、实际小素编号下的 g_S0=15、dim W=2、BDF 束缚分支排除，以及最终的 hg≤13。这些批次也没有在 rank=28 的官方目标验证上提交。
